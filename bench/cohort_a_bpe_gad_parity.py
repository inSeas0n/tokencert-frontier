"""Cohort A — 4-Way Golden Parity & 24/24 Canonical BPE/GAD/Symbolic-NFA Benchmarks.

Verifies:
  1. 100% 4-way semantic-fidelity parity:
     Lean 4.37.0 golden vectors <-> C++20/AVX-512F DLL <-> Pure-Python <-> Live Fuzzer/Grammar-Tree.
  2. 24/24 canonical finite/infinite BPE (incl. GPT-2 #42 & cl100k/o200k/Llama-3 #1 self-pair
     prefixes and non-self-pair periodic cycles), GAD (2610.35328 + 2405.21047), and
     symbolic-NFA (2611.37245) benchmarks with 0 splice desyncs on certified cuts.
"""

from __future__ import annotations

import json
from dataclasses import asdict, dataclass
from fractions import Fraction
from typing import Any

from tokencert.bpe_engine import (
    bpe_encode_syms,
    internal_boundaries,
    text_to_syms,
)
from tokencert.checker import check_gad_cert
from tokencert.gad_verifier import (
    GrammarTreeNode,
    audit_grammar_tree,
    build_bug4b_tree,
    build_deadend_bug4a_tree,
    verify_non_degradation_detailed,
)
from tokencert.ir import (
    BPEDictionary,
    ConstrainedDecodingCert,
    GADCert,
    GuardInterval,
    RatPair,
    SymNFA,
    SymTransition,
)
from tokencert.oracle_fuzzer import fuzz_certified_cuts, verify_self_pair_disjoint_ripple
from tokencert.shim import (
    UncertifiedSpliceError,
    certify_dictionary,
    cl100k_selfpair_prefix_dict,
    count_symbolic_automaton,
    finite_dag_code_dict,
    gpt2_selfpair_prefix_dict,
    load_hf_tokenizer_merges,
    load_tiktoken_merges,
    safe_splice,
)
from tokencert.verify import verify_golden_vectors_four_way


@dataclass(frozen=True)
class BenchmarkCaseResult:
    case_id: str
    category: str
    passed: bool
    certified_cuts_tested: int
    certified_splice_desyncs: int
    detail: str


def _run_finite_bpe_case(
    case_id: str,
    dictionary: BPEDictionary,
    alphabet: tuple[int, ...],
    seed: int,
) -> BenchmarkCaseResult:
    res = certify_dictionary(dictionary, use_native=True)
    fuzz = fuzz_certified_cuts(dictionary, alphabet=alphabet, trials=150, seed=seed)
    ok = res.accepted and res.is_finite_radius and res.native_verified and fuzz.certified_desyncs == 0
    return BenchmarkCaseResult(
        case_id=case_id,
        category="bpe_finite_dag",
        passed=ok,
        certified_cuts_tested=fuzz.certified_cuts_tested,
        certified_splice_desyncs=fuzz.certified_desyncs,
        detail=f"R_L={res.origin_radius_l}, W={res.window_width}, states={res.analysis.product_automaton.num_states}",
    )


def _run_infinite_selfpair_case(
    case_id: str,
    dictionary: BPEDictionary,
    self_sym: int,
    alphabet: tuple[int, ...],
    k_check: int,
    seed: int,
) -> BenchmarkCaseResult:
    res = certify_dictionary(dictionary, use_native=True)
    # Also confirm claiming a finite radius fails closed!
    forged_claim = certify_dictionary(dictionary, claimed_finite_radius=4, use_native=True)
    _plain, _shifted, disj = verify_self_pair_disjoint_ripple(self_sym, k_check)
    fuzz = fuzz_certified_cuts(dictionary, alphabet=alphabet, trials=150, seed=seed)
    ok = (
        res.accepted
        and (not res.is_finite_radius)
        and res.radius_mode.kind == "infinite_self_pair"
        and (not forged_claim.accepted)
        and disj
        and fuzz.certified_desyncs == 0
    )
    return BenchmarkCaseResult(
        case_id=case_id,
        category="bpe_infinite_self_pair",
        passed=ok,
        certified_cuts_tested=fuzz.certified_cuts_tested,
        certified_splice_desyncs=fuzz.certified_desyncs,
        detail=f"mode={res.radius_mode.kind}, k={k_check}_disjoint={disj}, forged_rejected={not forged_claim.accepted}",
    )


def _run_infinite_cycle_case(
    case_id: str,
    dictionary: BPEDictionary,
    alphabet: tuple[int, ...],
    seed: int,
) -> BenchmarkCaseResult:
    res = certify_dictionary(dictionary, use_native=True)
    forged_claim = certify_dictionary(dictionary, claimed_finite_radius=8, use_native=True)
    fuzz = fuzz_certified_cuts(dictionary, alphabet=alphabet, trials=150, seed=seed)
    ok = (
        res.accepted
        and (not res.is_finite_radius)
        and res.radius_mode.kind == "infinite_cycle"
        and (not forged_claim.accepted)
        and fuzz.certified_desyncs == 0
    )
    return BenchmarkCaseResult(
        case_id=case_id,
        category="bpe_infinite_cycle",
        passed=ok,
        certified_cuts_tested=fuzz.certified_cuts_tested,
        certified_splice_desyncs=fuzz.certified_desyncs,
        detail=f"cycle_len={len(res.radius_mode.cycle_states)}, forged_rejected={not forged_claim.accepted}",
    )


def run_cohort_a() -> dict[str, Any]:
    """Run 4-way golden-vector parity + 24 canonical Cohort A benchmarks."""
    parity = verify_golden_vectors_four_way()
    cases: list[BenchmarkCaseResult] = []

    # --- 8 Finite-DAG BPE benchmarks ---
    cases.append(
        _run_finite_bpe_case(
            "01_bpe_fin_single_ab",
            BPEDictionary.from_str_merges([("a", "b")], name="single_ab"),
            (97, 98, 10),
            seed=1001,
        )
    )
    cases.append(
        _run_finite_bpe_case(
            "02_bpe_fin_chain_abc",
            BPEDictionary.from_str_merges([("a", "b"), ("b", "c"), ("ab", "c")], name="chain_abc"),
            (97, 98, 99, 10),
            seed=1002,
        )
    )
    cases.append(
        _run_finite_bpe_case(
            "03_bpe_fin_json_code",
            finite_dag_code_dict(),
            (116, 114, 117, 101, 102, 97, 108, 115, 10),
            seed=1003,
        )
    )
    cases.append(
        _run_finite_bpe_case(
            "04_bpe_fin_disjoint_pairs",
            BPEDictionary.from_str_merges([("x", "y"), ("p", "q"), ("m", "n"), ("u", "v")], name="disj"),
            (120, 121, 112, 113, 10),
            seed=1004,
        )
    )
    cases.append(
        _run_finite_bpe_case(
            "05_bpe_fin_cascade_abcd",
            BPEDictionary.from_str_merges([("a", "b"), ("c", "d"), ("ab", "cd")], name="cascade4"),
            (97, 98, 99, 100, 10),
            seed=1005,
        )
    )
    cases.append(
        _run_finite_bpe_case(
            "06_bpe_fin_xml_tags",
            BPEDictionary.from_str_merges(
                [("<", "t"), ("t", ">"), ("<t", ">"), ("<", "/"), ("</", "t"), ("</t", ">")],
                name="xml_tags",
            ),
            (60, 47, 116, 62, 10),
            seed=1006,
        )
    )
    hf_dict = load_hf_tokenizer_merges("#version: 0.2\nt h\ni n\ne r\nth e\n", name="hf_loaded")
    cases.append(
        _run_finite_bpe_case(
            "07_bpe_fin_hf_merges_loader",
            hf_dict,
            (116, 104, 101, 105, 110, 114, 10),
            seed=1007,
        )
    )
    tk_dict = load_tiktoken_merges(
        [(b"d", b"e"), (b"de", b"f"), (b"r", b"e"), (b"re", b"t")], name="tiktoken_loaded"
    )
    cases.append(
        _run_finite_bpe_case(
            "08_bpe_fin_tiktoken_loader",
            tk_dict,
            (100, 101, 102, 114, 116, 10),
            seed=1008,
        )
    )

    # --- 8 Infinite-Radius Self-Pair & Periodic Cycle BPE benchmarks ---
    cases.append(
        _run_infinite_selfpair_case(
            "09_bpe_inf_cl100k_o200k_llama3_merge1",
            cl100k_selfpair_prefix_dict(),
            self_sym=32,
            alphabet=(32, 116, 104, 105, 110, 10),
            k_check=16,
            seed=1009,
        )
    )
    cases.append(
        _run_infinite_selfpair_case(
            "10_bpe_inf_gpt2_merge42",
            gpt2_selfpair_prefix_dict(),
            self_sym=32,
            alphabet=(32, 116, 104, 101, 105, 110, 10),
            k_check=16,
            seed=1010,
        )
    )
    cases.append(
        _run_infinite_selfpair_case(
            "11_bpe_inf_cascading_indent_spaces",
            BPEDictionary.from_str_merges([(" ", " "), ("  ", "  "), ("    ", "    ")], name="indent"),
            self_sym=32,
            alphabet=(32, 97, 10),
            k_check=12,
            seed=1011,
        )
    )
    cases.append(
        _run_infinite_selfpair_case(
            "12_bpe_inf_zero_selfpair",
            BPEDictionary.from_str_merges([("0", "0")], name="zero_sp"),
            self_sym=48,
            alphabet=(48, 49, 10),
            k_check=24,
            seed=1012,
        )
    )
    # Multi-char self-pair: ("a","b") -> "ab", ("ab","ab") -> "abab"
    mc_dict = BPEDictionary.from_str_merges([("a", "b"), ("ab", "ab")], name="multichar_sp")
    mc_res = certify_dictionary(mc_dict, use_native=True)
    # Verify multi-char self-pair ripple directly: ("ab")^8 vs "ab" ++ ("ab")^8
    w_mc = text_to_syms("ab" * 8)
    b_mc_plain = set(internal_boundaries(bpe_encode_syms(mc_dict, w_mc)))
    b_mc_prep = {
        b - 2
        for b in internal_boundaries(bpe_encode_syms(mc_dict, text_to_syms("ab") + w_mc))
        if 1 <= b - 2 < len(w_mc)
    }
    mc_fuzz = fuzz_certified_cuts(mc_dict, alphabet=(97, 98, 10), trials=150, seed=1013)
    cases.append(
        BenchmarkCaseResult(
            case_id="13_bpe_inf_multichar_selfpair",
            category="bpe_infinite_self_pair",
            passed=(
                mc_res.accepted
                and mc_res.radius_mode.kind == "infinite_self_pair"
                and b_mc_plain.isdisjoint(b_mc_prep)
                and mc_fuzz.certified_desyncs == 0
            ),
            certified_cuts_tested=mc_fuzz.certified_cuts_tested,
            certified_splice_desyncs=mc_fuzz.certified_desyncs,
            detail=f"self_tok={mc_res.radius_mode.self_tok}, disjoint_ab_ripple={b_mc_plain.isdisjoint(b_mc_prep)}",
        )
    )
    cases.append(
        _run_infinite_cycle_case(
            "14_bpe_inf_periodic_2cycle_nonordering_aba",
            BPEDictionary.from_str_merges([("ab", "a"), ("a", "b")], name="cycle_2_nonord"),
            (97, 98, 10),
            seed=1014,
        )
    )
    cases.append(
        _run_infinite_cycle_case(
            "15_bpe_inf_periodic_3cycle_nonordering_abca",
            BPEDictionary.from_str_merges(
                [("abc", "a"), ("ab", "c"), ("a", "b")], name="cycle_3_nonord"
            ),
            (97, 98, 99, 10),
            seed=1015,
        )
    )
    # Benchmark 16: Explicit BUG3 uncertified splice blocked fail-closed vs barrier cut accepted
    d_bug3 = BPEDictionary.from_str_merges([("a", "b")], name="bug3_dict")
    bug3_blocked = False
    try:
        safe_splice(d_bug3, "a", "b", enforce_certified_cut=True)
    except UncertifiedSpliceError:
        bug3_blocked = True
    toks_ok, cut_ok = safe_splice(d_bug3, "ab\n", "ab", enforce_certified_cut=True)
    cases.append(
        BenchmarkCaseResult(
            case_id="16_bpe_splice_bug3_fail_closed",
            category="bpe_streaming_splice",
            passed=bug3_blocked and cut_ok and toks_ok == ["ab", "\n", "ab"],
            certified_cuts_tested=1,
            certified_splice_desyncs=0,
            detail=f"bug3_blocked={bug3_blocked}, barrier_cut_ok={cut_ok}",
        )
    )

    # --- 4 Constrained Decoding (2610.35328) & GAD (2405.21047) benchmarks ---
    rep_fc = verify_non_degradation_detailed(
        ConstrainedDecodingCert(
            ground_truth_in_c=True,
            p_star=RatPair(1, 8),
            step_masses=(RatPair(3, 4), RatPair(4, 5)),
        ),
        tier="+FC",
    )
    cases.append(
        BenchmarkCaseResult(
            case_id="17_cd_fc_non_degradation_2610_35328",
            category="constrained_decoding",
            passed=rep_fc.accepted and rep_fc.strict_improvement and rep_fc.p_constrained == Fraction(5, 24),
            certified_cuts_tested=0,
            certified_splice_desyncs=0,
            detail=f"p_star=1/8, p_constrained={rep_fc.p_constrained}, boost={rep_fc.improvement_factor}",
        )
    )
    rep_dead = verify_non_degradation_detailed(
        ConstrainedDecodingCert(
            ground_truth_in_c=True,
            p_star=RatPair(1, 4),
            step_masses=(RatPair(1, 2), RatPair(0, 1)),
        ),
        tier="+VC",
    )
    dead_tree_audit = audit_grammar_tree(build_deadend_bug4a_tree(), lookahead_prune_deadends=False)
    cases.append(
        BenchmarkCaseResult(
            case_id="18_cd_vc_deadend_bug4a_rejected",
            category="constrained_decoding",
            passed=(not rep_dead.accepted) and dead_tree_audit.dead_end_mass == Fraction(1, 2),
            certified_cuts_tested=0,
            certified_splice_desyncs=0,
            detail=f"cert_rejected={not rep_dead.accepted}, dead_end_mass={dead_tree_audit.dead_end_mass}",
        )
    )
    bug4b_audit = audit_grammar_tree(build_bug4b_tree(), lookahead_prune_deadends=True)
    gad_exact_ok = check_gad_cert(GADCert(RatPair(1, 10), RatPair(5, 10), RatPair(1, 6)))
    gad_local_rej = not check_gad_cert(GADCert(RatPair(1, 10), RatPair(5, 10), RatPair(1, 2)))
    cases.append(
        BenchmarkCaseResult(
            case_id="19_gad_bug4b_3x_local_bias_2405_21047",
            category="gad_alignment",
            passed=(
                gad_exact_ok
                and gad_local_rej
                and abs(bug4b_audit.max_odds_bias_ratio - 3.0) < 1e-9
                and bug4b_audit.tv_distance == Fraction(1, 3)
            ),
            certified_cuts_tested=0,
            certified_splice_desyncs=0,
            detail=f"bias={bug4b_audit.max_odds_bias_ratio:.2f}x, TV={bug4b_audit.tv_distance}, KL={bug4b_audit.kl_local_to_gad:.4f}",
        )
    )
    # Deep 3-level JSON schema branching tree
    deep_tree = GrammarTreeNode(
        label="root",
        children=(
            (
                "ok",
                Fraction(1, 2),
                GrammarTreeNode(
                    label="ok_branch",
                    children=(
                        ("true", Fraction(1, 4), GrammarTreeNode(label='{"ok":true}', is_leaf=True, is_valid=True)),
                        ("bad", Fraction(3, 4), GrammarTreeNode(label='{"ok":bad}', is_leaf=True, is_valid=False)),
                    ),
                ),
            ),
            (
                "err",
                Fraction(1, 2),
                GrammarTreeNode(
                    label="err_branch",
                    children=(
                        ("0", Fraction(1, 2), GrammarTreeNode(label='{"err":0}', is_leaf=True, is_valid=True)),
                        ("1", Fraction(1, 2), GrammarTreeNode(label='{"err":1}', is_leaf=True, is_valid=True)),
                    ),
                ),
            ),
        ),
    )
    deep_audit = audit_grammar_tree(deep_tree, lookahead_prune_deadends=True)
    # Exact valid mass: ok=1/8, err=1/2 -> total=5/8 -> ok=1/5, err0=2/5, err1=2/5
    # Local masking: ok=1/2, err0=1/4, err1=1/4 -> 2.5x bias on ok!
    cases.append(
        BenchmarkCaseResult(
            case_id="20_gad_deep_json_schema_tree",
            category="gad_alignment",
            passed=(
                deep_audit.gad_exact['{"ok":true}'] == Fraction(1, 5)
                and abs(deep_audit.max_odds_bias_ratio - 2.5) < 1e-9
                and not deep_audit.is_aligned
            ),
            certified_cuts_tested=0,
            certified_splice_desyncs=0,
            detail=f"gad_ok={deep_audit.gad_exact['{\"ok\":true}']}, local_bias={deep_audit.max_odds_bias_ratio:.2f}x",
        )
    )

    # --- 4 Symbolic-NFA Disjoint-Guard Counting (2611.37245) benchmarks ---
    hex_nfa = SymNFA(
        num_states=1,
        start_state=0,
        accept_states=frozenset({0}),
        transitions=(
            SymTransition(0, 0, GuardInterval(48, 57)),  # 0-9 (10)
            SymTransition(0, 0, GuardInterval(65, 70)),  # A-F (6)
        ),
    )
    rep_hex = count_symbolic_automaton(hex_nfa, length=4, eps=Fraction(1, 10), seed=21)
    cases.append(
        BenchmarkCaseResult(
            case_id="21_sym_nfa_hex_id_len4",
            category="symbolic_nfa_count",
            passed=rep_hex.accepted and rep_hex.exact_count == 65536,
            certified_cuts_tested=0,
            certified_splice_desyncs=0,
            detail=f"exact={rep_hex.exact_count}, fpras={rep_hex.fpras_estimate}",
        )
    )
    ident_nfa = SymNFA(
        num_states=2,
        start_state=0,
        accept_states=frozenset({1}),
        transitions=(
            SymTransition(0, 1, GuardInterval(97, 122)),  # a-z (26)
            SymTransition(1, 1, GuardInterval(48, 57)),   # 0-9 (10)
            SymTransition(1, 1, GuardInterval(97, 122)),  # a-z (26)
        ),
    )
    rep_ident = count_symbolic_automaton(ident_nfa, length=3, eps=Fraction(1, 10), seed=22)
    cases.append(
        BenchmarkCaseResult(
            case_id="22_sym_nfa_json_ident_len3",
            category="symbolic_nfa_count",
            passed=rep_ident.accepted and rep_ident.exact_count == 26 * 36 * 36,
            certified_cuts_tested=0,
            certified_splice_desyncs=0,
            detail=f"exact={rep_ident.exact_count}, fpras={rep_ident.fpras_estimate}",
        )
    )
    octet_nfa = SymNFA(
        num_states=4,
        start_state=0,
        accept_states=frozenset({3}),
        transitions=(
            SymTransition(0, 1, GuardInterval(49, 50)),  # '1'..'2' (2)
            SymTransition(1, 2, GuardInterval(48, 53)),  # '0'..'5' (6)
            SymTransition(2, 3, GuardInterval(48, 53)),  # '0'..'5' (6)
        ),
    )
    rep_octet = count_symbolic_automaton(octet_nfa, length=3, eps=Fraction(1, 10), seed=23)
    cases.append(
        BenchmarkCaseResult(
            case_id="23_sym_nfa_bounded_digits_len3",
            category="symbolic_nfa_count",
            passed=rep_octet.accepted and rep_octet.exact_count == 72,
            certified_cuts_tested=0,
            certified_splice_desyncs=0,
            detail=f"exact={rep_octet.exact_count}, fpras={rep_octet.fpras_estimate}",
        )
    )
    overlap_nfa = SymNFA(
        num_states=2,
        start_state=0,
        accept_states=frozenset({1}),
        transitions=(
            SymTransition(0, 1, GuardInterval(0, 9)),
            SymTransition(0, 1, GuardInterval(6, 15)),  # Overlaps [6..9]! (BUG5)
        ),
    )
    rep_ov = count_symbolic_automaton(overlap_nfa, length=1, eps=Fraction(1, 10), seed=24)
    cases.append(
        BenchmarkCaseResult(
            case_id="24_sym_nfa_overlap_bug5_rejected",
            category="symbolic_nfa_count",
            passed=(not rep_ov.accepted) and (not rep_ov.guards_disjoint),
            certified_cuts_tested=0,
            certified_splice_desyncs=0,
            detail=f"rejected={not rep_ov.accepted}, reason={rep_ov.reason}",
        )
    )

    total_cert_cuts = sum(c.certified_cuts_tested for c in cases) + parity.fuzzer_certified_cuts_tested
    total_cert_desyncs = sum(c.certified_splice_desyncs for c in cases) + parity.fuzzer_certified_desyncs
    passed_count = sum(1 for c in cases if c.passed)
    cohort_passed = parity.passed and passed_count == 24 and total_cert_desyncs == 0

    return {
        "cohort": "A",
        "passed": cohort_passed,
        "four_way_parity": parity.to_dict(),
        "benchmarks_passed": passed_count,
        "benchmarks_total": len(cases),
        "total_certified_cuts_fuzzed": total_cert_cuts,
        "total_certified_splice_desyncs": total_cert_desyncs,
        "cases": [asdict(c) for c in cases],
    }


if __name__ == "__main__":
    report = run_cohort_a()
    print(json.dumps(report, indent=2))
    raise SystemExit(0 if report["passed"] else 1)
