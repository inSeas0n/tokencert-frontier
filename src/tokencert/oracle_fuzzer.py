"""4th Independent Verification Oracle: Live BPE Prepend-Fuzzer & Grammar-Tree Sampler.

Independently tests the empirical operational semantics of:
  1. BPE Left-Ripple stability (`TC1a` / `TC2a`): verifies that self-pair dictionaries
     flip ALL internal boundaries across arbitrarily long strings (`BUG1`), whereas
     finite-DAG dictionaries maintain bounded ripple.
  2. Streaming Cut Splicing (`TC3a` / `BUG3`): random chunk splitting confirms
     **0 desyncs** across all certified cuts (`bpe(x ++ y) == bpe(x) ++ bpe(y)`) while
     finding concrete desync witnesses on uncertified cuts.
  3. Exact Grammar-Tree Rejection Sampler vs. Naive Local Stepwise Masking (`TC4b` / `BUG4b`):
     verifies empirical conditional probabilities match exact GAD suffix-mass ratios and
     reproduces the 3x local-masking odds bias empirically.
"""

from __future__ import annotations

import random
from dataclasses import dataclass
from fractions import Fraction

from tokencert.bpe_engine import (
    bpe_encode_syms,
    internal_boundaries,
    is_certified_cut,
)
from tokencert.gad_verifier import (
    GrammarTreeNode,
    compute_exact_gad_distribution,
    compute_valid_suffix_mass,
)
from tokencert.ir import BPEDictionary


@dataclass(frozen=True)
class SpliceFuzzReport:
    trials: int
    certified_cuts_tested: int
    certified_desyncs: int
    uncertified_cuts_tested: int
    uncertified_desyncs: int
    first_desync_witness: tuple[tuple[int, ...], tuple[int, ...]] | None


def fuzz_certified_cuts(
    dictionary: BPEDictionary,
    alphabet: tuple[int, ...],
    trials: int = 250,
    min_len: int = 2,
    max_len: int = 24,
    seed: int = 202601,
) -> SpliceFuzzReport:
    """Fuzz random `(x, y)` splits to verify 0 desyncs on certified cuts (TC3a)."""
    rng = random.Random(seed)
    cert_tested = 0
    cert_desyncs = 0
    uncert_tested = 0
    uncert_desyncs = 0
    first_witness: tuple[tuple[int, ...], tuple[int, ...]] | None = None

    for _ in range(trials):
        n_left = rng.randint(1, max(1, max_len // 2))
        n_right = rng.randint(1, max(1, max_len - n_left))
        if n_left + n_right < min_len:
            n_right = min_len - n_left
        x = tuple(rng.choice(alphabet) for _ in range(n_left))
        y = tuple(rng.choice(alphabet) for _ in range(n_right))

        certified = is_certified_cut(dictionary, x, y)
        enc_join = bpe_encode_syms(dictionary, x + y)
        enc_split = bpe_encode_syms(dictionary, x) + bpe_encode_syms(dictionary, y)
        equal = enc_join == enc_split

        if certified:
            cert_tested += 1
            if not equal:
                cert_desyncs += 1
        else:
            uncert_tested += 1
            if not equal:
                uncert_desyncs += 1
                if first_witness is None:
                    first_witness = (x, y)

    return SpliceFuzzReport(
        trials=trials,
        certified_cuts_tested=cert_tested,
        certified_desyncs=cert_desyncs,
        uncertified_cuts_tested=uncert_tested,
        uncertified_desyncs=uncert_desyncs,
        first_desync_witness=first_witness,
    )


@dataclass(frozen=True)
class PrependFuzzReport:
    trials: int
    max_observed_ripple: int
    ripple_witness_prefix: tuple[int, ...] | None
    ripple_witness_body: tuple[int, ...] | None


def fuzz_prepend_ripple(
    dictionary: BPEDictionary,
    alphabet: tuple[int, ...],
    trials: int = 200,
    body_len: int = 20,
    seed: int = 202602,
) -> PrependFuzzReport:
    """Fuzz 1-symbol prepends `p ++ w` vs `w` and measure first synchronized boundary offset."""
    rng = random.Random(seed)
    max_ripple = 0
    w_prefix: tuple[int, ...] | None = None
    w_body: tuple[int, ...] | None = None

    for _ in range(trials):
        p = (rng.choice(alphabet),)
        w = tuple(rng.choice(alphabet) for _ in range(body_len))
        b_plain = set(internal_boundaries(bpe_encode_syms(dictionary, w)))
        b_prep_raw = internal_boundaries(bpe_encode_syms(dictionary, p + w))
        b_prep_in_w = {b - 1 for b in b_prep_raw if 1 <= b - 1 < len(w)}
        common = b_plain & b_prep_in_w
        first_sync = min(common) if common else len(w)
        if first_sync > max_ripple:
            max_ripple = first_sync
            w_prefix = p
            w_body = w

    return PrependFuzzReport(
        trials=trials,
        max_observed_ripple=max_ripple,
        ripple_witness_prefix=w_prefix,
        ripple_witness_body=w_body,
    )


def verify_self_pair_disjoint_ripple(
    sym: int,
    k: int,
) -> tuple[list[int], list[int], bool]:
    """Live BPE verification of TC1a (`bpe(sym^{2k})` vs shifted `bpe(sym^{2k+1})`)."""
    d = BPEDictionary.from_list([{"left": [sym], "right": [sym]}], name="self_pair_oracle")
    w = (sym,) * (2 * k)
    plain = internal_boundaries(bpe_encode_syms(d, w))
    shifted = [
        b - 1
        for b in internal_boundaries(bpe_encode_syms(d, (sym, *w)))
        if 1 <= b - 1 < 2 * k
    ]
    return plain, shifted, set(plain).isdisjoint(set(shifted))


@dataclass(frozen=True)
class GrammarSampleReport:
    exact_gad: dict[str, float]
    rejection_sampled: dict[str, float]
    local_masked_sampled: dict[str, float]
    max_gad_sample_error: float
    empirical_local_bias_ratio: float
    valid_rejection_samples: int
    local_samples: int


def _sample_unconstrained(node: GrammarTreeNode, rng: random.Random) -> tuple[str, bool]:
    cur = node
    while not cur.is_leaf:
        u = rng.random()
        acc = 0.0
        chosen = cur.children[-1][2]
        for _tok, prob, child in cur.children:
            acc += float(prob)
            if u <= acc:
                chosen = child
                break
        cur = chosen
    return cur.label, cur.is_valid


def _sample_local_masked(node: GrammarTreeNode, rng: random.Random) -> tuple[str, bool]:
    cur = node
    while not cur.is_leaf:
        allowed: list[tuple[Fraction, GrammarTreeNode]] = []
        for _tok, prob, child in cur.children:
            if (child.is_leaf and child.is_valid) or (
                not child.is_leaf and compute_valid_suffix_mass(child) > 0
            ):
                allowed.append((prob, child))
        if not allowed:
            return cur.label, False
        z = sum((p for p, _ in allowed), Fraction(0, 1))
        u = rng.random()
        acc = 0.0
        chosen = allowed[-1][1]
        for prob, child in allowed:
            acc += float(prob / z)
            if u <= acc:
                chosen = child
                break
        cur = chosen
    return cur.label, cur.is_valid


def sample_grammar_tree_oracle(
    root: GrammarTreeNode,
    target_valid_samples: int = 12000,
    seed: int = 202603,
) -> GrammarSampleReport:
    """Monte-Carlo oracle verifying GAD rejection sampling vs. naive local stepwise masking."""
    rng = random.Random(seed)
    exact_frac = compute_exact_gad_distribution(root)
    exact_gad = {k: float(v) for k, v in exact_frac.items()}

    rej_counts: dict[str, int] = {k: 0 for k in exact_gad}
    valid_got = 0
    max_draws = target_valid_samples * 30
    draws = 0
    while valid_got < target_valid_samples and draws < max_draws:
        draws += 1
        lbl, ok = _sample_unconstrained(root, rng)
        if ok:
            rej_counts[lbl] = rej_counts.get(lbl, 0) + 1
            valid_got += 1

    loc_counts: dict[str, int] = {k: 0 for k in exact_gad}
    for _ in range(target_valid_samples):
        lbl, ok = _sample_local_masked(root, rng)
        if ok:
            loc_counts[lbl] = loc_counts.get(lbl, 0) + 1

    rej_dist = {k: (rej_counts[k] / valid_got if valid_got > 0 else 0.0) for k in exact_gad}
    loc_dist = {k: (loc_counts[k] / target_valid_samples) for k in exact_gad}

    max_err = max((abs(rej_dist[k] - exact_gad[k]) for k in exact_gad), default=0.0)
    max_bias = 1.0
    for k, p_ex in exact_gad.items():
        p_loc = loc_dist[k]
        if p_ex > 0 and p_loc > 0:
            max_bias = max(max_bias, p_loc / p_ex, p_ex / p_loc)

    return GrammarSampleReport(
        exact_gad=exact_gad,
        rejection_sampled=rej_dist,
        local_masked_sampled=loc_dist,
        max_gad_sample_error=max_err,
        empirical_local_bias_ratio=max_bias,
        valid_rejection_samples=valid_got,
        local_samples=target_valid_samples,
    )
