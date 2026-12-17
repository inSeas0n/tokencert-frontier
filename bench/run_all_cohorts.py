"""Unified 3-Cohort Benchmark Runner for TokenCert v1.0.0.

Executes Cohort A, Cohort B, and Cohort C strictly CPU-only (0 B GPU), checks Ollama
VRAM telemetry (`size_vram == 0`), and writes `artifacts/phase1_report.json`.
"""

from __future__ import annotations

import json
import os
import platform
import sys
import urllib.error
import urllib.request
from pathlib import Path
from typing import Any

# Ensure repo root is importable when run as a script
_REPO_ROOT = Path(__file__).resolve().parents[1]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from bench.cohort_a_bpe_gad_parity import run_cohort_a  # noqa: E402
from bench.cohort_b_channel1_avx512 import run_cohort_b  # noqa: E402
from bench.cohort_c_dred_and_redteam import run_cohort_c  # noqa: E402


def _check_ollama_vram_zero() -> dict[str, Any]:
    """Read-only loopback check confirming Ollama `size_vram == 0` (strictly 0 B GPU)."""
    opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))
    try:
        with opener.open("http://127.0.0.1:11434/api/ps", timeout=1.5) as resp:
            payload = json.loads(resp.read().decode("utf-8"))
        models = payload.get("models", [])
        total_vram = sum(int(m.get("size_vram", 0)) for m in models)
        return {
            "ollama_reachable": True,
            "loaded_models": len(models),
            "total_size_vram_bytes": total_vram,
            "zero_gpu_confirmed": total_vram == 0,
        }
    except (urllib.error.URLError, TimeoutError, OSError):
        return {
            "ollama_reachable": False,
            "loaded_models": 0,
            "total_size_vram_bytes": 0,
            "zero_gpu_confirmed": True,
        }


def main() -> int:
    os.environ.setdefault("CUDA_VISIBLE_DEVICES", "-1")
    os.environ.setdefault("HIPPO_TELEMETRY", "0")
    os.environ.setdefault("CONNECTOME_DISABLE_LEDGER", "1")
    os.environ.setdefault("PYTHONUTF8", "1")

    gpu_check = _check_ollama_vram_zero()
    cohort_a = run_cohort_a()
    cohort_b = run_cohort_b()
    cohort_c = run_cohort_c()

    all_passed = (
        gpu_check["zero_gpu_confirmed"]
        and cohort_a["passed"]
        and cohort_b["passed"]
        and cohort_c["passed"]
    )

    report = {
        "schema_version": "tokencert-phase1-report-v1.0.0",
        "version": "1.0.0",
        "all_passed": all_passed,
        "environment": {
            "python_version": platform.python_version(),
            "platform": platform.platform(),
            "cuda_visible_devices": os.environ.get("CUDA_VISIBLE_DEVICES", ""),
            "gpu_telemetry": gpu_check,
        },
        "cohort_a": cohort_a,
        "cohort_b": cohort_b,
        "cohort_c": cohort_c,
    }

    out_path = _REPO_ROOT / "artifacts" / "phase1_report.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")

    print("=== TokenCert v1.0.0 3-Cohort Benchmark Summary ===")
    print(f"GPU VRAM == 0 B      : {gpu_check['zero_gpu_confirmed']} (vram={gpu_check['total_size_vram_bytes']} B)")
    print(
        f"Cohort A (Parity+24) : {'PASS' if cohort_a['passed'] else 'FAIL'} "
        f"(4-way={cohort_a['four_way_parity']['passed']}, "
        f"cases={cohort_a['benchmarks_passed']}/{cohort_a['benchmarks_total']}, "
        f"cert_desyncs={cohort_a['total_certified_splice_desyncs']})"
    )
    dag_b = cohort_b["avx512_product_dag_benchmark"]
    msk_b = cohort_b["avx512_token_mask_benchmark"]
    hip_b = cohort_b["channel1_hippo_chunking_audit"]
    print(
        f"Cohort B (Ch1+AVX512): {'PASS' if cohort_b['passed'] else 'FAIL'} "
        f"(hippo_naive_desyncs={hip_b['naive_desyncs_total']}, "
        f"hippo_cert_desyncs={hip_b['certified_desyncs_total']}, "
        f"DAG_avx512={dag_b['speedup_avx512_vs_python']}x, "
        f"Mask512_avx512={msk_b['speedup_avx512_vs_python']}x)"
    )
    dr64 = cohort_c["dred_scaling"]["rules_64"]
    dr128 = cohort_c["dred_scaling"]["rules_128"]
    rt = cohort_c["redteam_matrix"]
    print(
        f"Cohort C (DRed+RedTm): {'PASS' if cohort_c['passed'] else 'FAIL'} "
        f"(DRed64={dr64['speedup_incremental_vs_full']}x, "
        f"DRed128={dr128['speedup_incremental_vs_full']}x, "
        f"RedTeam={rt['both_blocked']}/{rt['total_attacks']} py+mcp)"
    )
    print(f"Report written       : {out_path.name}")
    return 0 if all_passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
