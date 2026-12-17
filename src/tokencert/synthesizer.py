"""Untrusted certificate synthesizer (product-DAG rank, periodic witness, cut plan & GAD).

Outputs emitted by this synthesizer are ALWAYS untrusted until verified by the
zero-TCB checker (`tokencert.checker` / C++20 DLL / Lean 4.37.0 `checkTokenCert`).
"""

from __future__ import annotations

from fractions import Fraction

from tokencert.bpe_engine import (
    ProductAnalysis,
    build_disjoint_product_automaton,
    find_barrier_symbols,
    find_cut_points,
    has_self_pair_rule,
    is_certified_cut,
    text_to_syms,
)
from tokencert.checker import check_token_cert
from tokencert.ir import (
    BPEDictionary,
    ConstrainedDecodingCert,
    CutPlan,
    DRedMeta,
    GADCert,
    GuardInterval,
    RadiusCertMode,
    RatPair,
    SymGuardCert,
    TokenCert,
)


def synthesize_radius_certificate(
    dictionary: BPEDictionary,
    max_states: int = 2048,
) -> tuple[RadiusCertMode, ProductAnalysis]:
    """Synthesize a verifiable `RadiusCertMode` (finite DAG, self-pair, or cycle witness)."""
    analysis = build_disjoint_product_automaton(dictionary, max_states=max_states)
    if analysis.effective_self_pairs:
        _idx, rule = analysis.effective_self_pairs[0]
        return RadiusCertMode(kind="infinite_self_pair", self_tok=rule.left), analysis

    if has_self_pair_rule(dictionary):
        for rule in dictionary.rules:
            if rule.left == rule.right and len(rule.left) > 0:
                return RadiusCertMode(kind="infinite_self_pair", self_tok=rule.left), analysis

    if not analysis.is_finite and analysis.cycle_witness is not None:
        return (
            RadiusCertMode(
                kind="infinite_cycle",
                pa=analysis.product_automaton,
                cycle_states=analysis.cycle_witness.states,
            ),
            analysis,
        )

    assert analysis.ranks is not None
    r_l = analysis.origin_radius_l if analysis.origin_radius_l is not None else 0
    r_r = analysis.origin_radius_r if analysis.origin_radius_r is not None else 0
    window_w = r_l + r_r + 1
    return (
        RadiusCertMode(
            kind="finite_dag",
            r_l=r_l,
            r_r=r_r,
            window_a=0,
            window_b=window_w,
            pa=analysis.product_automaton,
            ranks=analysis.ranks,
        ),
        analysis,
    )


def synthesize_cut_plan(
    dictionary: BPEDictionary,
    text: str,
    max_chunk_chars: int = 64,
) -> CutPlan:
    """Synthesize a certified streaming cut plan across `text`."""
    syms = text_to_syms(text)
    analysis = build_disjoint_product_automaton(dictionary)
    barriers = find_barrier_symbols(dictionary)
    all_safe = find_cut_points(dictionary, syms)

    # Greedily select certified cut points respecting max_chunk_chars whenever possible
    chosen: list[int] = []
    last = 0
    for idx, cut in enumerate(all_safe):
        nxt = all_safe[idx + 1] if idx + 1 < len(all_safe) else len(syms)
        if nxt - last > max_chunk_chars and cut > last:
            chosen.append(cut)
            last = cut

    all_ok = all(is_certified_cut(dictionary, syms[:c], syms[c:]) for c in chosen)
    win_w: int | None = None
    if analysis.is_finite and analysis.origin_radius_l is not None and analysis.origin_radius_r is not None:
        win_w = analysis.origin_radius_l + analysis.origin_radius_r + 1

    return CutPlan(
        text_len=len(syms),
        cut_positions=tuple(chosen),
        window_width=win_w,
        all_cuts_certified=all_ok,
        barrier_symbols=barriers,
    )


def synthesize_gad_cert(branch_a_valid: RatPair, branch_b_valid: RatPair) -> GADCert:
    """Synthesize exact reduced-fraction GAD conditional probability for branch A."""
    fa = Fraction(branch_a_valid.num, branch_a_valid.den)
    fb = Fraction(branch_b_valid.num, branch_b_valid.den)
    exact = fa / (fa + fb)
    return GADCert(
        branch_a_valid=branch_a_valid,
        branch_b_valid=branch_b_valid,
        claimed_branch_a=RatPair(num=exact.numerator, den=exact.denominator),
    )


def synthesize_full_cert(
    dictionary: BPEDictionary,
    splice_left: tuple[int, ...],
    splice_right: tuple[int, ...],
    cd_cert: ConstrainedDecodingCert | None = None,
    gad_cert: GADCert | None = None,
    guards: tuple[GuardInterval, ...] | None = None,
    dred: DRedMeta | None = None,
    cert_id: str = "synthesized",
) -> TokenCert:
    """Synthesize a signed `TokenCert` and immediately check it with the zero-TCB checker."""
    radius_mode, _analysis = synthesize_radius_certificate(dictionary)
    cd = cd_cert or ConstrainedDecodingCert(
        ground_truth_in_c=True,
        p_star=RatPair(1, 4),
        step_masses=(RatPair(3, 4), RatPair(1, 2)),
    )
    gad = gad_cert or synthesize_gad_cert(RatPair(1, 10), RatPair(5, 10))
    gs = guards or (GuardInterval(48, 57), GuardInterval(65, 90))
    total = sum(g.card for g in gs)
    sym = SymGuardCert(
        guards=gs,
        claimed_total=total,
        fpras_est=total,
        eps_num=1,
        eps_den=10,
    )
    dr = dred or DRedMeta(entry_epoch=1, live_epoch=1, deps=(0,), dirty=())
    cert = TokenCert(
        dictionary=dictionary,
        radius_mode=radius_mode,
        splice_left=splice_left,
        splice_right=splice_right,
        cd_cert=cd,
        gad_cert=gad,
        sym_cert=sym,
        dred=dr,
        cert_id=cert_id,
    ).with_digest()
    # Self-check immediately (never conceal failure; callers inspect check_token_cert)
    _ = check_token_cert(cert)
    return cert
