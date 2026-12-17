"""Tests for canonical BPE, self-pair infinite ripple, product-automaton cycles, and safe cuts."""

from __future__ import annotations

import pytest

from tokencert.bpe_engine import (
    bpe_encode_text,
    bpe_minrank_syms,
    build_disjoint_product_automaton,
    is_certified_cut,
    satisfies_ordering_condition,
    text_to_syms,
)
from tokencert.checker import check_cut_window
from tokencert.ir import BPEDictionary
from tokencert.oracle_fuzzer import fuzz_certified_cuts, verify_self_pair_disjoint_ripple
from tokencert.shim import (
    NonCanonicalTilingError,
    UncertifiedSpliceError,
    certify_dictionary,
    cl100k_selfpair_prefix_dict,
    find_cut_points,
    finite_dag_code_dict,
    gpt2_selfpair_prefix_dict,
    load_hf_tokenizer_merges,
    load_tiktoken_merges,
    safe_splice,
    verify_canonical_tiling,
)


def test_gpt2_and_cl100k_self_pair_infinite_radius() -> None:
    for d in (cl100k_selfpair_prefix_dict(), gpt2_selfpair_prefix_dict()):
        res = certify_dictionary(d, use_native=True)
        assert res.accepted is True
        assert res.is_finite_radius is False
        assert res.radius_mode.kind == "infinite_self_pair"
        # Forged finite-radius claim must fail closed (ATK-01 / BUG1)
        forged = certify_dictionary(d, claimed_finite_radius=16, use_native=True)
        assert forged.accepted is False

    plain, shifted, disj = verify_self_pair_disjoint_ripple(32, 32)
    assert disj is True
    assert len(plain) == 31
    assert len(shifted) == 32


def test_non_ordering_periodic_cycle_witness_bug2() -> None:
    # Zero self-pair rules, violates ordering condition -> real 2-cycle in P_D
    d2 = BPEDictionary.from_str_merges([("ab", "a"), ("a", "b")], name="nonord_2")
    assert satisfies_ordering_condition(d2) is False
    pa = build_disjoint_product_automaton(d2)
    assert pa.is_finite is False
    assert pa.cycle_witness is not None
    assert pa.cycle_witness.states[0] == pa.cycle_witness.states[-1]

    # Live check: bpe_minrank produces disjoint internal boundaries for K=16
    w = text_to_syms("ba" * 16)
    t1 = bpe_minrank_syms(d2, w)
    t2 = bpe_minrank_syms(d2, text_to_syms("a") + w)
    assert t1[0] == (ord("b"),)
    assert t2[0] == (ord("a"), ord("b"), ord("a"))

    res = certify_dictionary(d2, use_native=True)
    assert res.accepted is True
    assert res.radius_mode.kind == "infinite_cycle"
    assert certify_dictionary(d2, claimed_finite_radius=10, use_native=True).accepted is False


def test_finite_dag_and_cut_window_sharpness() -> None:
    d = finite_dag_code_dict()
    assert satisfies_ordering_condition(d) is True
    res = certify_dictionary(d, use_native=True)
    assert res.accepted is True
    assert res.is_finite_radius is True
    assert res.origin_radius_l is not None
    assert res.origin_radius_r is not None
    w = res.origin_radius_l + res.origin_radius_r + 1
    assert check_cut_window(res.origin_radius_l, res.origin_radius_r, 0, w) is True
    assert check_cut_window(res.origin_radius_l, res.origin_radius_r, 0, w - 1) is False


def test_safe_splice_certified_vs_uncertified_and_canonical_tiling() -> None:
    d = BPEDictionary.from_str_merges([("a", "b"), ("b", "c")], name="prio")
    # Uncertified splice ("a", "b") must fail closed (BUG3 / ATK-05)
    with pytest.raises(UncertifiedSpliceError):
        safe_splice(d, "a", "b", enforce_certified_cut=True)

    # Certified newline barrier cut succeeds with exact full-string parity
    toks, cert_ok = safe_splice(d, "abc\n", "abc", enforce_certified_cut=True)
    assert cert_ok is True
    assert toks == bpe_encode_text(d, "abc\nabc")

    # Canonical tiling check rejects skipped earlier priority rule (ATK-06)
    assert verify_canonical_tiling(d, "abc", ["ab", "c"]) is True
    with pytest.raises(NonCanonicalTilingError):
        verify_canonical_tiling(d, "abc", ["a", "bc"])


def test_hf_and_tiktoken_loaders_and_cut_fuzzer() -> None:
    hf_json = '{"model": {"merges": ["a b", "b c", "ab c"]}}'
    d_hf = load_hf_tokenizer_merges(hf_json, name="hf_json")
    assert len(d_hf.rules) == 3
    cuts = find_cut_points(d_hf, "abc\nabc")
    assert 3 in cuts and 4 in cuts
    assert is_certified_cut(d_hf, text_to_syms("abc\n"), text_to_syms("abc")) is True

    d_tk = load_tiktoken_merges([(b"x", b"y"), (b"xy", b"z")], name="tk")
    fuzz = fuzz_certified_cuts(d_tk, alphabet=(120, 121, 122, 10), trials=200, seed=777)
    assert fuzz.certified_cuts_tested > 0
    assert fuzz.certified_desyncs == 0
