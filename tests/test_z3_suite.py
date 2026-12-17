"""Z3 symbolic verification suite tests (TC1a-TC5 + BUG1-BUG5 + automated synthesis)."""

from __future__ import annotations

import importlib.util
import sys
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[1]


def _load_z3_module() -> Any:
    mod_path = REPO_ROOT / "proofs" / "symbolic" / "verify_tokencert_z3.py"
    spec = importlib.util.spec_from_file_location("verify_tokencert_z3", mod_path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules["verify_tokencert_z3"] = mod
    spec.loader.exec_module(mod)
    return mod


def test_z3_suite_all_checks_pass() -> None:
    mod = _load_z3_module()
    summary = mod.run_all_z3_checks()
    assert summary["passed"] == summary["total"]
    assert summary["total"] >= 18
    for rec in summary["receipts"]:
        assert rec["passed"] is True, f"Z3 check failed: {rec}"


def test_z3_dag_synthesis_and_unsat_cycle_core() -> None:
    mod = _load_z3_module()
    ok_dag, ranks, core = mod.synthesize_product_dag_rank_z3(
        4, [(0, 1), (0, 2), (1, 3), (2, 3)], max_radius=5
    )
    assert ok_dag is True
    assert ranks is not None and len(ranks) == 4
    assert core == []
    assert ranks[0] < ranks[1] < ranks[3] and ranks[0] < ranks[2] < ranks[3]

    ok_cyc, cyc_ranks, cyc_core = mod.synthesize_product_dag_rank_z3(
        3, [(0, 1), (1, 2), (2, 0)], max_radius=5
    )
    assert ok_cyc is False
    assert cyc_ranks is None
    assert len(cyc_core) == 3
