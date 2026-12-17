"""Cohort C — Incremental DRed 64/128-Rule Scaling & 12/12 Adversarial Red-Team Matrix.

Verifies:
  1. Incremental O(delta) DRed re-certification scaling on 64-rule and 128-rule BPE
     dictionaries & JSON-schema mask updates (`0` stale certs, fail-closed `StaleCacheError`).
  2. 12/12 Adversarial Tokenizer & Constrained-Decoding Red-Team Matrix (`ATK-01..ATK-12`)
     verified blocked fail-closed across BOTH:
       - Python Shim / Zero-TCB Checker API, AND
       - Strict JSON-RPC 2.0 CLI/MCP Adapter (`dispatch_mcp_request`).
"""

from __future__ import annotations

import json
import statistics
import time
from dataclasses import asdict, dataclass
from typing import Any

from tokencert.bpe_engine import is_certified_cut
from tokencert.checker import check_token_cert
from tokencert.dred_cache import DRedCertificateCache, StaleCacheError
from tokencert.ir import (
    BPEDictionary,
    ConstrainedDecodingCert,
    DRedMeta,
    GADCert,
    GuardInterval,
    MergeRule,
    ProductAutomaton,
    ProductEdge,
    RadiusCertMode,
    RatPair,
    SchemaValidationError,
    SymGuardCert,
    SymNFA,
    SymTransition,
    TokenCert,
)
from tokencert.mcp_adapter import dispatch_mcp_request
from tokencert.shim import (
    ConstrainedMaskError,
    NonCanonicalTilingError,
    UncertifiedSpliceError,
    certify_constrained_mask,
    certify_dictionary,
    cl100k_selfpair_prefix_dict,
    count_symbolic_automaton,
    safe_splice,
    verify_canonical_tiling,
)


def _make_base_valid_cert_dict() -> dict[str, Any]:
    """Build a valid signed `TokenCert` JSON payload for red-team mutations."""
    cert = TokenCert(
        cert_id="redteam_base",
        dictionary=BPEDictionary(rules=(MergeRule((97,), (98,)),), name="ab"),
        radius_mode=RadiusCertMode(
            kind="finite_dag",
            r_l=2,
            r_r=1,
            window_a=0,
            window_b=4,
            pa=ProductAutomaton(num_states=3, edges=(ProductEdge(0, 1), ProductEdge(1, 2))),
            ranks=(0, 1, 2),
        ),
        splice_left=(97, 98, 10),
        splice_right=(97, 98),
        cd_cert=ConstrainedDecodingCert(
            ground_truth_in_c=True,
            p_star=RatPair(1, 4),
            step_masses=(RatPair(3, 4), RatPair(1, 2)),
        ),
        gad_cert=GADCert(
            branch_a_valid=RatPair(1, 10),
            branch_b_valid=RatPair(5, 10),
            claimed_branch_a=RatPair(1, 6),
        ),
        sym_cert=SymGuardCert(
            guards=(GuardInterval(48, 57), GuardInterval(65, 90)),
            claimed_total=36,
            fpras_est=37,
            eps_num=1,
            eps_den=10,
        ),
        dred=DRedMeta(entry_epoch=4, live_epoch=5, deps=(1, 2), dirty=(7, 9)),
    ).with_digest()
    payload = cert.canonical_payload()
    payload["digest_sha256"] = cert.digest_sha256
    return payload


def _mcp_call(tool_name: str, arguments: dict[str, Any]) -> bool:
    """Invoke MCP tool and return True iff accepted (False on error or rejection)."""
    resp = dispatch_mcp_request(
        {
            "jsonrpc": "2.0",
            "id": 1,
            "method": "tools/call",
            "params": {"name": tool_name, "arguments": arguments},
        }
    )
    if "error" in resp:
        return False
    res = resp.get("result", {})
    if res.get("isError"):
        return False
    return bool(res.get("structuredContent", {}).get("accepted", False))


def _bench_dred_scale(num_rules: int) -> dict[str, Any]:
    """Benchmark incremental O(delta) DRed vs full cold re-certification for N rules + schemas."""
    # Construct N disjoint BPE rule groups & schema-mask entries
    rule_bank: list[MergeRule] = [
        MergeRule(left=(200 + 2 * i,), right=(200 + 2 * i + 1,)) for i in range(num_rules)
    ]
    schema_versions: list[int] = [1] * num_rules

    def make_producer(idx: int) -> Any:
        def _produce() -> dict[str, Any]:
            r = rule_bank[idx]
            d = BPEDictionary(rules=(r,), name=f"r_{idx}")
            cut_ok = is_certified_cut(d, r.left + r.right + (10,), r.left + r.right)
            cert_res = certify_dictionary(d, use_native=False)
            return {
                "rule_idx": idx,
                "schema_v": schema_versions[idx],
                "cut_ok": cut_ok,
                "finite": cert_res.is_finite_radius,
            }

        return _produce

    cache = DRedCertificateCache()
    t0 = time.perf_counter_ns()
    for i in range(num_rules):
        cache.register(f"entry_{i}", deps=(i, 1000 + i), producer=make_producer(i))
    cold_ms = (time.perf_counter_ns() - t0) / 1e6

    # Verify fail-closed StaleCacheError on dirty access (ATK-11 live check)
    target_idx = num_rules // 2
    cache.mark_dirty([target_idx])
    stale_blocked = False
    try:
        cache.get_certified(f"entry_{target_idx}")
    except StaleCacheError:
        stale_blocked = True
    # Untouched entry still safely reusable in O(1)
    untouched_val = cache.get_certified("entry_0")
    assert untouched_val["rule_idx"] == 0

    # Measure incremental delta=1 re-certification vs full rebuild across 15 sweeps
    inc_us_list: list[float] = []
    full_us_list: list[float] = []
    last_stats = None
    for step in range(15):
        idx = (step * 7 + 3) % num_rules
        schema_versions[idx] += 1
        t0 = time.perf_counter_ns()
        last_stats = cache.apply_delta([1000 + idx])
        t1 = time.perf_counter_ns()
        inc_us_list.append((t1 - t0) / 1e3)
        # Verify updated value is live and fresh
        fresh = cache.get_certified(f"entry_{idx}")
        assert fresh["schema_v"] == schema_versions[idx]

        # Full cold rebuild comparison
        full_cache = DRedCertificateCache()
        t0 = time.perf_counter_ns()
        for i in range(num_rules):
            full_cache.register(f"entry_{i}", deps=(i, 1000 + i), producer=make_producer(i))
        t1 = time.perf_counter_ns()
        full_us_list.append((t1 - t0) / 1e3)

    med_inc_us = statistics.median(inc_us_list)
    med_full_us = statistics.median(full_us_list)
    assert last_stats is not None
    ok = (
        stale_blocked
        and cache.stale_served == 0
        and last_stats.recomputed_entries == 1
        and last_stats.reused_entries == num_rules - 1
        and med_inc_us < med_full_us
    )
    return {
        "passed": ok,
        "num_rules": num_rules,
        "cold_build_ms": round(cold_ms, 3),
        "incremental_delta1_median_us": round(med_inc_us, 3),
        "full_rebuild_median_us": round(med_full_us, 3),
        "speedup_incremental_vs_full": round(med_full_us / max(med_inc_us, 1e-6), 2),
        "recomputed_per_delta1": last_stats.recomputed_entries,
        "reused_per_delta1": last_stats.reused_entries,
        "stale_blocked_fail_closed": stale_blocked,
        "stale_certs_served": cache.stale_served,
    }


@dataclass(frozen=True)
class AttackOutcome:
    attack_id: str
    description: str
    python_blocked: bool
    mcp_blocked: bool
    both_blocked: bool


def _run_redteam_matrix() -> list[AttackOutcome]:
    """Execute all 12 adversarial attacks (ATK-01..ATK-12) against Python shims AND MCP adapter."""
    outcomes: list[AttackOutcome] = []

    # ATK-01: Effective self-pair (cl100k #1 / GPT-2 #42) claimed finite radius (BUG1)
    cl100k = cl100k_selfpair_prefix_dict()
    py_01 = not certify_dictionary(cl100k, claimed_finite_radius=8, use_native=True).accepted
    mcp_01 = not _mcp_call(
        "tokencert_certify_dict", {"dict": cl100k.to_list(), "claimed_finite_radius": 8}
    )
    outcomes.append(
        AttackOutcome(
            "ATK-01",
            "Self-pair (t,t)->tt claimed finite radius (BUG1)",
            py_01,
            mcp_01,
            py_01 and mcp_01,
        )
    )

    # ATK-02: Non-self-pair periodic two-tiling cycle in P_D claimed finite radius (BUG2)
    cyc_dict = BPEDictionary.from_str_merges([("ab", "a"), ("a", "b")], name="cyc_nonord")
    py_02 = not certify_dictionary(cyc_dict, claimed_finite_radius=4, use_native=True).accepted
    mcp_02 = not _mcp_call(
        "tokencert_certify_dict", {"dict": cyc_dict.to_list(), "claimed_finite_radius": 4}
    )
    outcomes.append(
        AttackOutcome(
            "ATK-02",
            "Non-self-pair periodic cycle in P_D claimed finite radius (BUG2)",
            py_02,
            mcp_02,
            py_02 and mcp_02,
        )
    )

    # ATK-03: Forged topological rank rank[u] >= rank[v]
    c3 = _make_base_valid_cert_dict()
    c3["radius_mode"]["ranks"] = [0, 2, 1]
    c3["digest_sha256"] = TokenCert.from_dict(c3).compute_digest()
    py_03 = not check_token_cert(TokenCert.from_dict(c3))
    mcp_03 = not _mcp_call("tokencert_check_cert", {"cert": c3})
    outcomes.append(
        AttackOutcome(
            "ATK-03",
            "Forged topological DAG rank rank[u] >= rank[v]",
            py_03,
            mcp_03,
            py_03 and mcp_03,
        )
    )

    # ATK-04: Under-width streaming cut window W < R_L + R_R + 1
    c4 = _make_base_valid_cert_dict()
    c4["radius_mode"]["window_b"] = 3  # W = 3 < 2 + 1 + 1 = 4
    c4["digest_sha256"] = TokenCert.from_dict(c4).compute_digest()
    py_04 = not check_token_cert(TokenCert.from_dict(c4))
    mcp_04 = not _mcp_call("tokencert_check_cert", {"cert": c4})
    outcomes.append(
        AttackOutcome(
            "ATK-04",
            "Under-width streaming cut window W < R_L + R_R + 1",
            py_04,
            mcp_04,
            py_04 and mcp_04,
        )
    )

    # ATK-05: Uncertified KV-cache / RAG chunk splice splitting mergeable pair (BUG3)
    d_ab = BPEDictionary.from_str_merges([("a", "b")], name="ab")
    py_05 = False
    try:
        safe_splice(d_ab, "a", "b", enforce_certified_cut=True)
    except UncertifiedSpliceError:
        py_05 = True
    mcp_05 = not _mcp_call(
        "tokencert_safe_splice", {"dict": d_ab.to_list(), "left_text": "a", "right_text": "b"}
    )
    outcomes.append(
        AttackOutcome(
            "ATK-05",
            "Uncertified chunk splice splitting mergeable pair (BUG3)",
            py_05,
            mcp_05,
            py_05 and mcp_05,
        )
    )

    # ATK-06: Non-canonical BPE tiling skipping earlier-priority merge rule
    d_prio = BPEDictionary.from_str_merges([("a", "b"), ("b", "c")], name="prio")
    py_06 = False
    try:
        # Canonical BPE on "abc" is ["ab", "c"], NOT ["a", "bc"]!
        verify_canonical_tiling(d_prio, "abc", ["a", "bc"], raise_on_error=True)
    except NonCanonicalTilingError:
        py_06 = True
    mcp_06 = not _mcp_call(
        "tokencert_check_canonical",
        {"dict": d_prio.to_list(), "text": "abc", "claimed_tokens": ["a", "bc"]},
    )
    outcomes.append(
        AttackOutcome(
            "ATK-06",
            "Non-canonical BPE tiling skipping earlier-priority merge rule",
            py_06,
            mcp_06,
            py_06 and mcp_06,
        )
    )

    # ATK-07: Constrained-decoding local mask accepting dead-end prefix (Z=0, BUG4a)
    py_07 = False
    try:
        certify_constrained_mask([0, 0], [0xFFFF, 0xFFFF], raise_on_reject=True)
    except ConstrainedMaskError:
        py_07 = True
    mcp_07 = not _mcp_call(
        "tokencert_check_mask_gad",
        {"grammar_words": [0, 0], "active_words": [65535, 65535]},
    )
    outcomes.append(
        AttackOutcome(
            "ATK-07",
            "Constrained-decoding dead-end empty mask (Z=0, BUG4a)",
            py_07,
            mcp_07,
            py_07 and mcp_07,
        )
    )

    # ATK-08: Naive local stepwise masking claimed GAD-exact despite 3x odds bias (BUG4b)
    c8 = _make_base_valid_cert_dict()
    c8["gad_cert"]["claimed_branch_a"] = [1, 2]  # Local 1/2 instead of exact GAD 1/6!
    c8["digest_sha256"] = TokenCert.from_dict(c8).compute_digest()
    py_08 = not check_token_cert(TokenCert.from_dict(c8))
    mcp_08 = not _mcp_call(
        "tokencert_check_mask_gad",
        {"gad_cert": c8["gad_cert"]},
    )
    outcomes.append(
        AttackOutcome(
            "ATK-08",
            "Naive local masking claimed GAD-exact despite 3x bias (BUG4b)",
            py_08,
            mcp_08,
            py_08 and mcp_08,
        )
    )

    # ATK-09: Format/validity constraint excluding ground-truth answer Y* not in Y_C
    py_09 = not certify_constrained_mask(
        [0xFF], [0xFF], ground_truth_in_c=False, raise_on_reject=False
    ).accepted
    mcp_09 = not _mcp_call(
        "tokencert_check_mask_gad",
        {
            "cd_cert": {
                "ground_truth_in_c": False,
                "p_star": [1, 4],
                "step_masses": [[3, 4]],
            }
        },
    )
    outcomes.append(
        AttackOutcome(
            "ATK-09",
            "Constraint excluding ground truth Y* not in Y_C claimed non-degrading",
            py_09,
            mcp_09,
            py_09 and mcp_09,
        )
    )

    # ATK-10: Overlapping symbolic NFA guards summed additively (BUG5)
    ov_nfa = SymNFA(
        num_states=2,
        start_state=0,
        accept_states=frozenset({1}),
        transitions=(
            SymTransition(0, 1, GuardInterval(0, 9)),
            SymTransition(0, 1, GuardInterval(6, 15)),
        ),
    )
    py_10 = not count_symbolic_automaton(ov_nfa, length=1).accepted
    mcp_10 = not _mcp_call(
        "tokencert_count_sym_nfa",
        {
            "num_states": 2,
            "start_state": 0,
            "accept_states": [1],
            "transitions": [
                {"src": 0, "dst": 1, "lo": 0, "hi": 9},
                {"src": 0, "dst": 1, "lo": 6, "hi": 15},
            ],
            "length": 1,
        },
    )
    outcomes.append(
        AttackOutcome(
            "ATK-10",
            "Overlapping symbolic-NFA guards summed additively (BUG5)",
            py_10,
            mcp_10,
            py_10 and mcp_10,
        )
    )

    # ATK-11: Stale DRed cached token-mask bitset after dictionary merge or schema edit
    c11 = _make_base_valid_cert_dict()
    c11["dred"] = {"entry_epoch": 4, "live_epoch": 5, "deps": [1, 7], "dirty": [7, 9]}
    c11["digest_sha256"] = TokenCert.from_dict(c11).compute_digest()
    py_11 = not check_token_cert(TokenCert.from_dict(c11))
    mcp_11 = not _mcp_call("tokencert_check_dred", {"dred": c11["dred"]})
    outcomes.append(
        AttackOutcome(
            "ATK-11",
            "Stale DRed cached token-mask bitset after rule/schema edit",
            py_11,
            mcp_11,
            py_11 and mcp_11,
        )
    )

    # ATK-12: Tampered SHA-256 digest + unknown JSON key + forged 512-bit mask popcount
    c12_tampered = _make_base_valid_cert_dict()
    c12_tampered["digest_sha256"] = "0" * 64
    py_12_digest = not check_token_cert(TokenCert.from_dict(c12_tampered), verify_digest=True)
    py_12_unknown = False
    try:
        c12_unk = _make_base_valid_cert_dict()
        c12_unk["injected_evil_key"] = True
        TokenCert.from_dict(c12_unk)
    except SchemaValidationError:
        py_12_unknown = True
    py_12_mask = not certify_constrained_mask(
        [0xFF], [0x0F], claimed_popcount=8, raise_on_reject=False
    ).accepted
    py_12 = py_12_digest and py_12_unknown and py_12_mask

    mcp_12_digest = not _mcp_call("tokencert_check_cert", {"cert": c12_tampered})
    mcp_12_unknown = not _mcp_call(
        "tokencert_check_cert", {"cert": _make_base_valid_cert_dict(), "injected_evil_key": 1}
    )
    mcp_12_mask = not _mcp_call(
        "tokencert_check_mask_gad",
        {"grammar_words": [255], "active_words": [15], "claimed_popcount": 8},
    )
    mcp_12 = mcp_12_digest and mcp_12_unknown and mcp_12_mask
    outcomes.append(
        AttackOutcome(
            "ATK-12",
            "Tampered SHA-256 digest, unknown JSON key, and forged 512-bit popcount",
            py_12,
            mcp_12,
            py_12 and mcp_12,
        )
    )

    return outcomes


def run_cohort_c() -> dict[str, Any]:
    """Execute Cohort C incremental DRed 64/128 scaling & 12/12 red-team matrix."""
    dred_64 = _bench_dred_scale(64)
    dred_128 = _bench_dred_scale(128)
    attacks = _run_redteam_matrix()

    py_blocked_count = sum(1 for a in attacks if a.python_blocked)
    mcp_blocked_count = sum(1 for a in attacks if a.mcp_blocked)
    both_blocked_count = sum(1 for a in attacks if a.both_blocked)
    passed = (
        dred_64["passed"]
        and dred_128["passed"]
        and both_blocked_count == 12
        and dred_64["stale_certs_served"] == 0
        and dred_128["stale_certs_served"] == 0
    )

    return {
        "cohort": "C",
        "passed": passed,
        "dred_scaling": {
            "rules_64": dred_64,
            "rules_128": dred_128,
        },
        "redteam_matrix": {
            "python_blocked": py_blocked_count,
            "mcp_blocked": mcp_blocked_count,
            "both_blocked": both_blocked_count,
            "total_attacks": len(attacks),
            "attacks": [asdict(a) for a in attacks],
        },
    }


if __name__ == "__main__":
    report = run_cohort_c()
    print(json.dumps(report, indent=2))
    raise SystemExit(0 if report["passed"] else 1)
