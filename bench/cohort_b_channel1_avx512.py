"""Cohort B — Channel-1 Read-Only Hippo Chunking/JSON-Schema Audit & AVX-512F Benchmarks.

Strictly read-only (0 writes outside tokencert-frontier, 0 hardcoded machine-local paths,
0 B GPU). Measures:
  1. Channel-1 Modeled Hippo Markdown/Code RAG Chunking Audit:
     Compares naive fixed-character chunking (recording exact BPE splice desyncs on
     `cl100k` / `GPT-2` self-pair indentation & code boundaries) vs. TokenCert Certified
     Cut-Point Chunking (`0` splice desyncs).
  2. Connectome / MCP JSON-Schema Constrained-Decoding Token-Mask Audit (128K vocab):
     Verifies valid schema masks (`+FC`/`+VC`) and catches dead-end / excluded-ground-truth
     states fail-closed.
  3. Quiescent Ryzen 7 9800X3D C++20 / AVX-512F Microbenchmarks vs. Pure-Python:
     - Kernel 1: Product-DAG strict topological edge-rank check (`N_edges = 65,539`, masked tail)
     - Kernel 2: 512-bit 131,072-token (`2048 x uint64`) constrained-decoding mask filter & popcount
     Interleaved warmup + median sweeps with 100% bit-for-bit AVX-512F == Scalar == Python parity.
"""

from __future__ import annotations

import ctypes
import json
import random
import statistics
import time
from typing import Any

from tokencert.bpe_engine import bpe_encode_text, find_cut_points, is_certified_cut, text_to_syms
from tokencert.checker import check_product_dag_rank
from tokencert.ir import ProductAutomaton, ProductEdge, RatPair
from tokencert.native_bridge import get_native_core
from tokencert.shim import (
    certify_constrained_mask,
    cl100k_selfpair_prefix_dict,
    finite_dag_code_dict,
    gpt2_selfpair_prefix_dict,
)

# Representative read-only Hippo Markdown/Code RAG corpus modeled strictly in-memory
_HIPPO_CORPUS_DOCS: list[tuple[str, str]] = [
    (
        "hippo_markdown_indented_spec",
        "# Theorem TC1a\n    in the indentation block\n        there is an even/odd ripple\n\n## Summary\n    return true\n",
    ),
    (
        "hippo_python_async_chunk",
        "def verify_cut(left: str, right: str) -> bool:\n    if len(left) == 0:\n        return True\n    return check_boundary(left, right)\n",
    ),
    (
        "hippo_json_tool_schema",
        '{"tool":"tokencert_check_cert","status":"CERTIFIED","r_l":2,"window":4,"valid":true}\n{"tool":"tokencert_safe_splice","valid":false}\n',
    ),
    (
        "hippo_lean_theorem_block",
        "theorem checkTokenCert_sound (c : TokenCert) :\n    checkTokenCert c = true ->\n      bpeEncode c.dict (c.spliceLeft ++ c.spliceRight) =\n        bpeEncode c.dict c.spliceLeft ++ bpeEncode c.dict c.spliceRight := by\n  exact h\n",
    ),
    (
        "hippo_code_space_runs",
        "        in   the    space    runs      the      merge      boundary     flips\n    on     every      odd      prefix    shift\n",
    ),
    (
        "hippo_rag_multidoc_stream",
        "## Doc 1\nThe quick in-context retriever splits on fixed windows.\n## Doc 2\nCertified cuts align strictly with BPE barriers.\n",
    ),
]


def _audit_hippo_chunking() -> dict[str, Any]:
    """Audit naive fixed-window chunking vs. TokenCert certified cut chunking (0 host writes)."""
    dicts = [
        ("cl100k_prefix", cl100k_selfpair_prefix_dict()),
        ("gpt2_prefix", gpt2_selfpair_prefix_dict()),
        ("finite_dag_code", finite_dag_code_dict()),
    ]
    naive_window = 17  # Typical unaligned character chunk stride
    naive_cuts_total = 0
    naive_desyncs_total = 0
    cert_cuts_total = 0
    cert_desyncs_total = 0
    per_dict_summary: list[dict[str, Any]] = []

    for d_name, bpe_dict in dicts:
        d_naive_cuts = 0
        d_naive_desyncs = 0
        d_cert_cuts = 0
        d_cert_desyncs = 0
        for _doc_id, text in _HIPPO_CORPUS_DOCS:
            syms = text_to_syms(text)
            n = len(syms)
            # 1. Naive fixed-stride chunk boundaries
            for pos in range(naive_window, n, naive_window):
                d_naive_cuts += 1
                lx, ry = text[:pos], text[pos:]
                if bpe_encode_text(bpe_dict, lx) + bpe_encode_text(bpe_dict, ry) != bpe_encode_text(
                    bpe_dict, text
                ):
                    d_naive_desyncs += 1
            # 2. TokenCert certified cut boundaries (select nearest certified cut >= stride)
            safe_cuts = find_cut_points(bpe_dict, syms)
            last = 0
            for cpos in safe_cuts:
                if cpos - last >= naive_window:
                    d_cert_cuts += 1
                    assert is_certified_cut(bpe_dict, syms[:cpos], syms[cpos:])
                    lx, ry = text[:cpos], text[cpos:]
                    if bpe_encode_text(bpe_dict, lx) + bpe_encode_text(
                        bpe_dict, ry
                    ) != bpe_encode_text(bpe_dict, text):
                        d_cert_desyncs += 1
                    last = cpos

        naive_cuts_total += d_naive_cuts
        naive_desyncs_total += d_naive_desyncs
        cert_cuts_total += d_cert_cuts
        cert_desyncs_total += d_cert_desyncs
        per_dict_summary.append(
            {
                "dictionary": d_name,
                "naive_cuts": d_naive_cuts,
                "naive_desyncs": d_naive_desyncs,
                "naive_desync_rate": round(d_naive_desyncs / max(1, d_naive_cuts), 4),
                "certified_cuts": d_cert_cuts,
                "certified_desyncs": d_cert_desyncs,
            }
        )

    return {
        "read_only": True,
        "docs_audited": len(_HIPPO_CORPUS_DOCS),
        "naive_cuts_total": naive_cuts_total,
        "naive_desyncs_total": naive_desyncs_total,
        "certified_cuts_total": cert_cuts_total,
        "certified_desyncs_total": cert_desyncs_total,
        "per_dictionary": per_dict_summary,
    }


def _audit_json_schema_masks() -> dict[str, Any]:
    """Audit 128K-vocab (2048 x uint64) JSON-schema constrained-decoding masks via AVX-512F."""
    num_words = 2048  # 131,072-token vocabulary (cl100k / o200k / Llama-3 scale)
    rng = random.Random(202607)
    active = [rng.getrandbits(64) for _ in range(num_words)]

    # 1. Valid JSON key-start mask (+FC)
    json_key_mask = [0] * num_words
    for i in range(0, num_words, 16):
        json_key_mask[i] = 0x00FF_00FF_00FF_00FF
    res_valid = certify_constrained_mask(
        json_key_mask, active, ground_truth_in_c=True, p_star=RatPair(1, 16), use_native=True
    )

    # 2. Dead-end JSON schema state (empty intersection -> BUG4a / ATK-07)
    dead_mask = [0] * num_words
    res_dead = certify_constrained_mask(
        dead_mask, active, ground_truth_in_c=True, p_star=RatPair(1, 16), use_native=True
    )

    # 3. Over-constrained schema excluding ground truth (ATK-09)
    res_excl = certify_constrained_mask(
        json_key_mask, active, ground_truth_in_c=False, p_star=RatPair(1, 16), use_native=True
    )

    ok = res_valid.accepted and (not res_dead.accepted) and (not res_excl.accepted)
    return {
        "passed": ok,
        "vocab_bits": num_words * 64,
        "valid_schema_allowed_tokens": res_valid.allowed_popcount,
        "dead_end_rejected": not res_dead.accepted,
        "excluded_gt_rejected": not res_excl.accepted,
        "avx512f_used": res_valid.native_avx512,
    }


def _bench_product_dag_avx512() -> dict[str, Any]:
    """Quiescent interleaved microbenchmark: AVX-512F vs Scalar vs Python DAG edge-rank check."""
    core = get_native_core()
    num_states = 4096
    # Non-multiple of 16 to explicitly exercise masked AVX-512F tail path!
    num_edges = 65539
    rng = random.Random(202608)
    ranks_list = list(range(num_states))
    edges: list[ProductEdge] = []
    for _ in range(num_edges):
        u = rng.randrange(0, num_states - 1)
        v = rng.randrange(u + 1, num_states)
        edges.append(ProductEdge(src=u, dst=v))
    pa = ProductAutomaton(num_states=num_states, edges=tuple(edges))
    max_radius = num_states - 1

    ranks_arr = (ctypes.c_uint32 * num_states)(*ranks_list)
    src_arr = (ctypes.c_uint32 * num_edges)(*(e.src for e in edges))
    dst_arr = (ctypes.c_uint32 * num_edges)(*(e.dst for e in edges))

    # Parity check on valid DAG
    py_ok = check_product_dag_rank(pa, ranks_list, max_radius)
    avx_ok, avx_bad = core.check_product_dag_ranks_buffers(
        num_states, ranks_arr, num_edges, src_arr, dst_arr, max_radius, use_avx512=True
    )
    sca_ok, sca_bad = core.check_product_dag_ranks_buffers(
        num_states, ranks_arr, num_edges, src_arr, dst_arr, max_radius, use_avx512=False
    )

    # Parity check on poisoned LAST tail edge (index 65538 — inside masked tail!)
    bad_src_arr = (ctypes.c_uint32 * num_edges)(*(e.src for e in edges))
    bad_dst_arr = (ctypes.c_uint32 * num_edges)(*(e.dst for e in edges))
    bad_src_arr[num_edges - 1] = 2000
    bad_dst_arr[num_edges - 1] = 1000  # rank[2000] > rank[1000] violation!
    avx_bad_ok, avx_bad_idx = core.check_product_dag_ranks_buffers(
        num_states, ranks_arr, num_edges, bad_src_arr, bad_dst_arr, max_radius, use_avx512=True
    )
    sca_bad_ok, sca_bad_idx = core.check_product_dag_ranks_buffers(
        num_states, ranks_arr, num_edges, bad_src_arr, bad_dst_arr, max_radius, use_avx512=False
    )
    tail_parity = (
        py_ok is True
        and avx_ok is True
        and sca_ok is True
        and avx_bad == -1
        and sca_bad == -1
        and avx_bad_ok is False
        and sca_bad_ok is False
        and avx_bad_idx == num_edges - 1
        and sca_bad_idx == num_edges - 1
    )

    # Warmup
    for _ in range(5):
        core.check_product_dag_ranks_buffers(
            num_states, ranks_arr, num_edges, src_arr, dst_arr, max_radius, use_avx512=True
        )
        core.check_product_dag_ranks_buffers(
            num_states, ranks_arr, num_edges, src_arr, dst_arr, max_radius, use_avx512=False
        )
    check_product_dag_rank(pa, ranks_list, max_radius)

    # Interleaved timed trials (batch inner native calls to stay well above timer resolution)
    inner_native = 20
    t_py_us: list[float] = []
    t_sca_us: list[float] = []
    t_avx_us: list[float] = []
    for _ in range(21):
        t0 = time.perf_counter_ns()
        _ = check_product_dag_rank(pa, ranks_list, max_radius)
        t1 = time.perf_counter_ns()
        t_py_us.append((t1 - t0) / 1e3)

        t0 = time.perf_counter_ns()
        for _ in range(inner_native):
            core.check_product_dag_ranks_buffers(
                num_states, ranks_arr, num_edges, src_arr, dst_arr, max_radius, use_avx512=False
            )
        t1 = time.perf_counter_ns()
        t_sca_us.append((t1 - t0) / (1e3 * inner_native))

        t0 = time.perf_counter_ns()
        for _ in range(inner_native):
            core.check_product_dag_ranks_buffers(
                num_states, ranks_arr, num_edges, src_arr, dst_arr, max_radius, use_avx512=True
            )
        t1 = time.perf_counter_ns()
        t_avx_us.append((t1 - t0) / (1e3 * inner_native))

    med_py = statistics.median(t_py_us)
    med_sca = statistics.median(t_sca_us)
    med_avx = statistics.median(t_avx_us)
    return {
        "passed": tail_parity and med_avx < med_py,
        "num_states": num_states,
        "num_edges": num_edges,
        "tail_parity_exact": tail_parity,
        "python_median_us": round(med_py, 3),
        "cpp_scalar_median_us": round(med_sca, 3),
        "cpp_avx512_median_us": round(med_avx, 3),
        "speedup_avx512_vs_python": round(med_py / max(med_avx, 1e-6), 2),
        "speedup_avx512_vs_scalar": round(med_sca / max(med_avx, 1e-6), 2),
    }


def _bench_token_mask_avx512() -> dict[str, Any]:
    """Quiescent interleaved microbenchmark: AVX-512F vs Scalar vs Python 131K-token mask filter."""
    core = get_native_core()
    # 2051 words = 131,264 bits (128K vocab + 3-word non-multiple-of-8 masked AVX-512 tail!)
    num_words = 2051
    rng = random.Random(202609)
    g_list = [rng.getrandbits(64) for _ in range(num_words)]
    a_list = [rng.getrandbits(64) for _ in range(num_words)]

    g_arr = (ctypes.c_uint64 * num_words)(*g_list)
    a_arr = (ctypes.c_uint64 * num_words)(*a_list)
    out_avx = (ctypes.c_uint64 * num_words)()
    out_sca = (ctypes.c_uint64 * num_words)()

    def py_filter() -> tuple[list[int], int]:
        out = [g & a for g, a in zip(g_list, a_list, strict=True)]
        pop = sum(w.bit_count() for w in out)
        return out, pop

    py_out, py_pop = py_filter()
    avx_pop = core.filter_token_mask_buffers(num_words, g_arr, a_arr, out_avx, use_avx512=True)
    sca_pop = core.filter_token_mask_buffers(num_words, g_arr, a_arr, out_sca, use_avx512=False)
    parity = (
        py_pop == avx_pop == sca_pop
        and all(int(out_avx[i]) == py_out[i] and int(out_sca[i]) == py_out[i] for i in range(num_words))
    )

    # Warmup
    for _ in range(10):
        core.filter_token_mask_buffers(num_words, g_arr, a_arr, out_avx, use_avx512=True)
        core.filter_token_mask_buffers(num_words, g_arr, a_arr, out_sca, use_avx512=False)
        py_filter()

    inner_native = 200
    inner_py = 10
    t_py_us: list[float] = []
    t_sca_us: list[float] = []
    t_avx_us: list[float] = []
    for _ in range(25):
        t0 = time.perf_counter_ns()
        for _ in range(inner_py):
            py_filter()
        t1 = time.perf_counter_ns()
        t_py_us.append((t1 - t0) / (1e3 * inner_py))

        t0 = time.perf_counter_ns()
        for _ in range(inner_native):
            core.filter_token_mask_buffers(num_words, g_arr, a_arr, out_sca, use_avx512=False)
        t1 = time.perf_counter_ns()
        t_sca_us.append((t1 - t0) / (1e3 * inner_native))

        t0 = time.perf_counter_ns()
        for _ in range(inner_native):
            core.filter_token_mask_buffers(num_words, g_arr, a_arr, out_avx, use_avx512=True)
        t1 = time.perf_counter_ns()
        t_avx_us.append((t1 - t0) / (1e3 * inner_native))

    med_py = statistics.median(t_py_us)
    med_sca = statistics.median(t_sca_us)
    med_avx = statistics.median(t_avx_us)
    vocab_bits = num_words * 64
    return {
        "passed": parity and med_avx < med_py,
        "num_words": num_words,
        "vocab_bits": vocab_bits,
        "parity_exact": parity,
        "allowed_popcount": avx_pop,
        "python_median_us": round(med_py, 3),
        "cpp_scalar_median_us": round(med_sca, 3),
        "cpp_avx512_median_us": round(med_avx, 3),
        "speedup_avx512_vs_python": round(med_py / max(med_avx, 1e-6), 2),
        "speedup_avx512_vs_scalar": round(med_sca / max(med_avx, 1e-6), 2),
        "avx512_gtokens_per_sec": round((vocab_bits / (med_avx * 1e-6)) / 1e9, 2),
    }


def run_cohort_b() -> dict[str, Any]:
    """Execute Cohort B read-only Hippo/schema audit and AVX-512F microbenchmarks."""
    hippo_audit = _audit_hippo_chunking()
    schema_audit = _audit_json_schema_masks()
    dag_bench = _bench_product_dag_avx512()
    mask_bench = _bench_token_mask_avx512()
    passed = (
        hippo_audit["certified_desyncs_total"] == 0
        and hippo_audit["naive_desyncs_total"] > 0
        and schema_audit["passed"]
        and dag_bench["passed"]
        and mask_bench["passed"]
    )
    return {
        "cohort": "B",
        "passed": passed,
        "avx512f_active": get_native_core().has_avx512f(),
        "channel1_hippo_chunking_audit": hippo_audit,
        "channel1_json_schema_mask_audit": schema_audit,
        "avx512_product_dag_benchmark": dag_bench,
        "avx512_token_mask_benchmark": mask_bench,
    }


if __name__ == "__main__":
    report = run_cohort_b()
    print(json.dumps(report, indent=2))
    raise SystemExit(0 if report["passed"] else 1)
