"""Tests for 2610.35328 Non-Degradation, 2405.21047 GAD, and 2611.37245 Symbolic-NFA Counting."""

from __future__ import annotations

from fractions import Fraction

import pytest

from tokencert.gad_verifier import (
    audit_grammar_tree,
    build_bug4b_tree,
    build_deadend_bug4a_tree,
    verify_non_degradation_detailed,
    verify_two_branch_gad,
)
from tokencert.ir import (
    ConstrainedDecodingCert,
    GuardInterval,
    RatPair,
    SymNFA,
    SymTransition,
)
from tokencert.oracle_fuzzer import sample_grammar_tree_oracle
from tokencert.symbolic_count import (
    OverlappingGuardError,
    disjointify_guards,
    exact_sym_nfa_count,
    fpras_estimate_sym_nfa,
)


def test_non_degradation_2610_35328_and_failures() -> None:
    ok_rep = verify_non_degradation_detailed(
        ConstrainedDecodingCert(
            ground_truth_in_c=True,
            p_star=RatPair(1, 4),
            step_masses=(RatPair(3, 4), RatPair(1, 2)),
        ),
        tier="+RC",
    )
    assert ok_rep.accepted is True
    assert ok_rep.strict_improvement is True
    assert ok_rep.p_constrained == Fraction(2, 3)

    # Dead-end Z=0 rejected (BUG4a / ATK-07)
    dead_rep = verify_non_degradation_detailed(
        ConstrainedDecodingCert(
            ground_truth_in_c=True,
            p_star=RatPair(1, 4),
            step_masses=(RatPair(1, 2), RatPair(0, 1)),
        )
    )
    assert dead_rep.accepted is False
    assert "BUG4a" in dead_rep.reason

    # Excluded ground truth rejected (ATK-09)
    excl_rep = verify_non_degradation_detailed(
        ConstrainedDecodingCert(
            ground_truth_in_c=False,
            p_star=RatPair(1, 4),
            step_masses=(RatPair(3, 4),),
        )
    )
    assert excl_rep.accepted is False
    assert "ATK09" in excl_rep.reason


def test_gad_2405_21047_bug4b_3x_bias_and_monte_carlo_oracle() -> None:
    tree = build_bug4b_tree()
    audit = audit_grammar_tree(tree, lookahead_prune_deadends=True)
    assert audit.gad_exact == {"a1": Fraction(1, 6), "b1": Fraction(5, 6)}
    assert audit.local_masked == {"a1": Fraction(1, 2), "b1": Fraction(1, 2)}
    assert audit.is_aligned is False
    assert abs(audit.max_odds_bias_ratio - 3.0) < 1e-12
    assert audit.tv_distance == Fraction(1, 3)

    ok_exact, exact_q, bias_exact = verify_two_branch_gad(
        RatPair(1, 10), RatPair(5, 10), RatPair(1, 6)
    )
    assert ok_exact is True
    assert exact_q == Fraction(1, 6)
    assert abs(bias_exact - 1.0) < 1e-12

    ok_local, _q, bias_local = verify_two_branch_gad(
        RatPair(1, 10), RatPair(5, 10), RatPair(1, 2)
    )
    assert ok_local is False
    assert abs(bias_local - 3.0) < 1e-12

    dead_audit = audit_grammar_tree(build_deadend_bug4a_tree(), lookahead_prune_deadends=False)
    assert dead_audit.dead_end_mass == Fraction(1, 2)

    mc = sample_grammar_tree_oracle(tree, target_valid_samples=10000, seed=42)
    assert mc.max_gad_sample_error < 0.025
    assert 2.7 <= mc.empirical_local_bias_ratio <= 3.3


def test_symbolic_nfa_disjoint_guard_counting_and_bug5() -> None:
    # Disjoint alphanumeric NFA: [0-9] (10) | [A-Z] (26) -> 36^2 = 1296
    nfa = SymNFA(
        num_states=1,
        start_state=0,
        accept_states=frozenset({0}),
        transitions=(
            SymTransition(0, 0, GuardInterval(48, 57)),
            SymTransition(0, 0, GuardInterval(65, 90)),
        ),
    )
    assert exact_sym_nfa_count(nfa, 2) == 1296
    rep = fpras_estimate_sym_nfa(nfa, 2, eps=Fraction(1, 10), seed=99)
    assert rep.accepted is True
    assert rep.guards_disjoint is True
    assert rep.in_fpras_envelope is True

    # Overlapping guards MUST fail closed (BUG5 / ATK-10)
    ov_nfa = SymNFA(
        num_states=2,
        start_state=0,
        accept_states=frozenset({1}),
        transitions=(
            SymTransition(0, 1, GuardInterval(0, 9)),
            SymTransition(0, 1, GuardInterval(6, 15)),
        ),
    )
    with pytest.raises(OverlappingGuardError):
        exact_sym_nfa_count(ov_nfa, 1)
    rep_ov = fpras_estimate_sym_nfa(ov_nfa, 1)
    assert rep_ov.accepted is False
    assert rep_ov.guards_disjoint is False

    # Canonical disjointification helper merges [0,9] U [6,15] -> [0,15] (card 16)
    merged = disjointify_guards([GuardInterval(0, 9), GuardInterval(6, 15)])
    assert merged == (GuardInterval(0, 15),)
    assert merged[0].card == 16
