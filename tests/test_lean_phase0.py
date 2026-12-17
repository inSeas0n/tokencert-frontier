"""Phase-0 Pure-Init Lean 4.37.0 proof tower, axiom audit, and 10 negative control tests."""

from __future__ import annotations

import os
import re
import subprocess
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
LEAN_DIR = REPO_ROOT / "lean"
NEG_DIR = LEAN_DIR / "neg"


def _lean_env() -> dict[str, str]:
    env = dict(os.environ)
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    env["HIPPO_TELEMETRY"] = "0"
    env["CONNECTOME_DISABLE_LEDGER"] = "1"
    env["PYTHONUTF8"] = "1"
    return env


def test_lean_toolchain_and_zero_banned_tactics() -> None:
    toolchain = (LEAN_DIR / "lean-toolchain").read_text(encoding="utf-8").strip()
    assert toolchain == "leanprover/lean4:v4.37.0"

    lakefile = (LEAN_DIR / "lakefile.toml").read_text(encoding="utf-8")
    assert "mathlib" not in lakefile.lower()
    assert "warningAsError=true" in lakefile
    assert "warn.sorry=true" in lakefile

    banned = [
        r"\bsorry\b",
        r"\badmit\b",
        r"\bnative_decide\b",
        r"\bbv_decide\b",
        r"\bgrind\b",
        r"\baxiom\s+",
    ]
    lean_files = [*sorted((LEAN_DIR / "TokenCert").glob("*.lean")), LEAN_DIR / "TokenCert.lean"]
    assert len(lean_files) == 6
    for path in lean_files:
        text = path.read_text(encoding="utf-8")
        # Strip Lean block comments `/- ... -/` and line comments `-- ...` before scanning code
        code_clean = re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)
        code_clean = re.sub(r"--.*", "", code_clean)
        for pat in banned:
            assert re.search(pat, code_clean) is None, (
                f"Banned token {pat!r} found in {path.name}"
            )


def test_lean_build_and_verify_axioms_zero_choice() -> None:
    # Sequential execution: build first, then verify axioms against fresh .olean files
    build_res = subprocess.run(
        ["lake", "-d", str(LEAN_DIR), "build", "TokenCert"],
        capture_output=True,
        text=True,
        env=_lean_env(),
        check=False,
    )
    assert build_res.returncode == 0, f"lake build failed:\n{build_res.stdout}\n{build_res.stderr}"

    ax_res = subprocess.run(
        [
            "lake",
            "-d",
            str(LEAN_DIR),
            "env",
            "lean",
            "-D",
            "warningAsError=true",
            "-D",
            "warn.sorry=true",
            str(LEAN_DIR / "VerifyAxioms.lean"),
        ],
        capture_output=True,
        text=True,
        env=_lean_env(),
        check=False,
    )
    assert ax_res.returncode == 0, f"VerifyAxioms failed:\n{ax_res.stdout}\n{ax_res.stderr}"

    out = ax_res.stdout + "\n" + ax_res.stderr
    for forbidden in (
        "sorryAx",
        "Lean.ofReduceBool",
        "Lean.trustCompiler",
        "Classical.choice",
    ):
        assert forbidden not in out, f"Forbidden axiom {forbidden!r} leaked in VerifyAxioms:\n{out}"

    audited_lines = [ln for ln in out.splitlines() if "depends on axioms:" in ln or "does not depend on any axioms" in ln]
    assert len(audited_lines) >= 60, f"Expected >= 60 audited theorems, got {len(audited_lines)}"


def test_lean_10_negative_controls_fail_on_kernel_elaboration() -> None:
    neg_files = sorted(NEG_DIR.glob("neg_*.lean"))
    assert len(neg_files) == 10, f"Expected 10 negative controls, found {len(neg_files)}"

    for nf in neg_files:
        res = subprocess.run(
            [
                "lake",
                "-d",
                str(LEAN_DIR),
                "env",
                "lean",
                "-D",
                "warningAsError=true",
                "-D",
                "warn.sorry=true",
                str(nf),
            ],
            capture_output=True,
            text=True,
            env=_lean_env(),
            check=False,
        )
        combined = res.stdout + "\n" + res.stderr
        assert res.returncode == 1, f"{nf.name} unexpectedly exited with rc={res.returncode}"
        assert "unknown module" not in combined.lower(), f"{nf.name} failed on missing import:\n{combined}"
        assert "unknown identifier" not in combined.lower(), f"{nf.name} failed on unknown identifier:\n{combined}"
        assert (
            "rfl" in combined
            or "definitionally equal" in combined
            or "type mismatch" in combined
            or "failed to synthesize" in combined
        ), f"{nf.name} did not fail with kernel elaboration/type error:\n{combined}"
