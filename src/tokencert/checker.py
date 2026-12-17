"""Zero-TCB pure-Python certificate checker mirroring Lean 4.37.0 `TokenCert.checkTokenCert`.

Every predicate here mirrors the exact boolean logic of the Pure-Init Lean 4.37.0
constructive checker (`0 Classical.choice`) bit-for-bit, with zero external TCB.
"""

from __future__ import annotations

from dataclasses import dataclass

from tokencert.bpe_engine import has_self_pair_rule, is_certified_cut
from tokencert.ir import (
    BPEDictionary,
    ConstrainedDecodingCert,
    DRedMeta,
    GADCert,
    ProductAutomaton,
    RadiusCertMode,
    RatPair,
    SymGuardCert,
    TokenCert,
)


def check_product_dag_rank(
    pa: ProductAutomaton,
    ranks: tuple[int, ...] | list[int],
    radius: int,
) -> bool:
    """Mirror of Lean 4.37.0 `TokenCert.checkProductDAGRank`."""
    if len(ranks) != pa.num_states:
        return False
    for e in pa.edges:
        if not (0 <= e.src < pa.num_states and 0 <= e.dst < pa.num_states):
            return False
        ru = ranks[e.src]
        rv = ranks[e.dst]
        if not (ru < rv <= radius):
            return False
    return True


def check_cycle_witness(pa: ProductAutomaton, cycle_states: tuple[int, ...] | list[int]) -> bool:
    """Mirror of Lean 4.37.0 `TokenCert.checkCycleWitness`."""
    if len(cycle_states) < 2:
        return False
    if cycle_states[0] != cycle_states[-1]:
        return False
    edge_set = {(e.src, e.dst) for e in pa.edges}
    for s in cycle_states:
        if not (0 <= s < pa.num_states):
            return False
    return all(
        (cycle_states[i], cycle_states[i + 1]) in edge_set for i in range(len(cycle_states) - 1)
    )


def check_cut_window(r_l: int, r_r: int, window_a: int, window_b: int) -> bool:
    """Mirror of Lean 4.37.0 `TokenCert.checkCutWindow` (TC2b: W >= R_L + R_R + 1)."""
    return window_a <= window_b and (r_l + r_r + 1) <= (window_b - window_a)


def check_radius_mode(dictionary: BPEDictionary, rm: RadiusCertMode) -> bool:
    """Mirror of Lean 4.37.0 `TokenCert.checkRadiusMode`."""
    if rm.kind == "finite_dag":
        if rm.pa is None:
            return False
        return (
            (not has_self_pair_rule(dictionary))
            and check_product_dag_rank(rm.pa, rm.ranks, rm.r_l)
            and check_cut_window(rm.r_l, rm.r_r, rm.window_a, rm.window_b)
        )
    if rm.kind == "infinite_self_pair":
        if len(rm.self_tok) == 0:
            return False
        return any(r.left == rm.self_tok and r.right == rm.self_tok for r in dictionary.rules)
    if rm.kind == "infinite_cycle":
        if rm.pa is None:
            return False
        return check_cycle_witness(rm.pa, rm.cycle_states)
    return False


def check_non_degradation(c: ConstrainedDecodingCert) -> bool:
    """Mirror of Lean 4.37.0 `TokenCert.checkNonDegradation` (arXiv:2610.35328 TC4a)."""
    if not c.ground_truth_in_c:
        return False
    if not (0 < c.p_star.num <= c.p_star.den):
        return False
    return all(0 < z.num <= z.den for z in c.step_masses)


def _rat_pos(q: RatPair) -> bool:
    return q.num > 0 and q.den > 0


def check_gad_cert(g: GADCert) -> bool:
    """Mirror of Lean 4.37.0 `TokenCert.checkGADCert` (arXiv:2405.21047 TC4b)."""
    if not (_rat_pos(g.branch_a_valid) and _rat_pos(g.branch_b_valid) and _rat_pos(g.claimed_branch_a)):
        return False
    # Exact cross-multiplied equality: claimed_a == a / (a + b)
    a = g.branch_a_valid
    b = g.branch_b_valid
    sum_num = a.num * b.den + b.num * a.den
    sum_den = a.den * b.den
    gad_num = a.num * sum_den
    gad_den = a.den * sum_num
    return g.claimed_branch_a.num * gad_den == gad_num * g.claimed_branch_a.den


def check_sym_guard_cert(sc: SymGuardCert) -> bool:
    """Mirror of Lean 4.37.0 `TokenCert.checkSymGuardCert` (arXiv:2611.37245 TC5)."""
    for g in sc.guards:
        if not g.is_valid:
            return False
    n = len(sc.guards)
    for i in range(n):
        for j in range(i + 1, n):
            if not sc.guards[i].disjoint(sc.guards[j]):
                return False
    total = sum(g.card for g in sc.guards)
    if sc.claimed_total != total:
        return False
    if not (0 < sc.eps_num < sc.eps_den):
        return False
    lo_ok = (sc.eps_den - sc.eps_num) * sc.claimed_total <= sc.eps_den * sc.fpras_est
    hi_ok = sc.eps_den * sc.fpras_est <= (sc.eps_den + sc.eps_num) * sc.claimed_total
    return lo_ok and hi_ok


def check_dred_reuse(dred: DRedMeta) -> bool:
    """Mirror of Lean 4.37.0 `TokenCert.checkDRedReuse`."""
    if dred.entry_epoch == dred.live_epoch:
        return True
    dirty_set = set(dred.dirty)
    return all(dep not in dirty_set for dep in dred.deps)


@dataclass(frozen=True)
class CertCheckReport:
    accepted: bool
    status: str  # "CERTIFIED" | "REJECTED" | "COUNTEREXAMPLE_FOUND"
    radius_ok: bool
    cut_ok: bool
    non_degradation_ok: bool
    gad_ok: bool
    sym_guard_ok: bool
    dred_ok: bool
    digest_ok: bool
    reasons: tuple[str, ...]


def check_token_cert(cert: TokenCert, verify_digest: bool = True) -> bool:
    """Boolean mirror of Lean 4.37.0 `TokenCert.checkTokenCert`."""
    return check_token_cert_detailed(cert, verify_digest=verify_digest).accepted


def check_token_cert_detailed(cert: TokenCert, verify_digest: bool = True) -> CertCheckReport:
    """Detailed fail-closed verification of every component of a `TokenCert`."""
    reasons: list[str] = []

    radius_ok = check_radius_mode(cert.dictionary, cert.radius_mode)
    if not radius_ok:
        reasons.append(f"radius_mode_rejected:{cert.radius_mode.kind}")

    cut_ok = is_certified_cut(cert.dictionary, cert.splice_left, cert.splice_right)
    if not cut_ok:
        reasons.append("uncertified_splice_boundary")

    nd_ok = check_non_degradation(cert.cd_cert)
    if not nd_ok:
        reasons.append("constrained_decoding_non_degradation_failed")

    gad_ok = check_gad_cert(cert.gad_cert)
    if not gad_ok:
        reasons.append("gad_conditional_alignment_failed")

    sym_ok = check_sym_guard_cert(cert.sym_cert)
    if not sym_ok:
        reasons.append("symbolic_guard_disjoint_or_fpras_failed")

    dred_ok = check_dred_reuse(cert.dred)
    if not dred_ok:
        reasons.append("stale_dred_cache_entry")

    digest_ok = True
    if verify_digest and cert.digest_sha256 is not None:
        digest_ok = cert.digest_sha256 == cert.compute_digest()
        if not digest_ok:
            reasons.append("sha256_digest_mismatch")

    accepted = radius_ok and cut_ok and nd_ok and gad_ok and sym_ok and dred_ok and digest_ok
    if accepted:
        status = "CERTIFIED"
    elif (not radius_ok) or (not cut_ok) or (not gad_ok):
        status = "COUNTEREXAMPLE_FOUND"
    else:
        status = "REJECTED"

    return CertCheckReport(
        accepted=accepted,
        status=status,
        radius_ok=radius_ok,
        cut_ok=cut_ok,
        non_degradation_ok=nd_ok,
        gad_ok=gad_ok,
        sym_guard_ok=sym_ok,
        dred_ok=dred_ok,
        digest_ok=digest_ok,
        reasons=tuple(reasons),
    )
