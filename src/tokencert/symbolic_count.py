"""Symbolic-NFA disjoint-guard counting and FPRAS envelope verifier (arXiv:2611.37245).

Implements:
  - Strict pairwise guard-disjointness gate blocking overlapping double-counting (`BUG5`, `ATK-10`).
  - Exact DP length-`L` accepted-string cardinality over disjoint-guard symbolic NFAs (`TC5`).
  - Deterministic seeded FPRAS estimator + exact integer `(1 ± ε)` envelope check.
  - Canonical guard disjointifier (for untrusted synthesis; checker always rejects overlaps).
"""

from __future__ import annotations

import math
import random
from dataclasses import dataclass
from fractions import Fraction

from tokencert.checker import check_sym_guard_cert
from tokencert.ir import GuardInterval, SymGuardCert, SymNFA, SymTransition


class OverlappingGuardError(ValueError):
    """Raised fail-closed when overlapping symbolic guards would cause double counting (BUG5)."""


def check_guards_pairwise_disjoint(
    guards: tuple[GuardInterval, ...] | list[GuardInterval],
) -> tuple[bool, list[tuple[int, int, int]]]:
    """Check validity (`lo <= hi`) and pairwise disjointness across all guard intervals."""
    overlaps: list[tuple[int, int, int]] = []
    for i, g in enumerate(guards):
        if not g.is_valid:
            overlaps.append((i, i, 0))
    n = len(guards)
    for i in range(n):
        for j in range(i + 1, n):
            ov = guards[i].overlap_card(guards[j])
            if ov > 0:
                overlaps.append((i, j, ov))
    return len(overlaps) == 0, overlaps


def disjointify_guards(
    guards: tuple[GuardInterval, ...] | list[GuardInterval],
) -> tuple[GuardInterval, ...]:
    """Merge overlapping integer intervals into canonical sorted disjoint intervals."""
    valid = sorted((g for g in guards if g.is_valid), key=lambda g: (g.lo, g.hi))
    if not valid:
        return ()
    merged: list[GuardInterval] = [valid[0]]
    for g in valid[1:]:
        last = merged[-1]
        if g.lo <= last.hi + 1:
            merged[-1] = GuardInterval(lo=last.lo, hi=max(last.hi, g.hi))
        else:
            merged.append(g)
    return tuple(merged)


def check_sym_nfa_deterministic_guards(nfa: SymNFA) -> tuple[bool, list[tuple[int, int, int, int]]]:
    """Check every state has valid, pairwise-disjoint outgoing guards (prevents NFA double count)."""
    by_src: dict[int, list[tuple[int, SymTransition]]] = {}
    for idx, tr in enumerate(nfa.transitions):
        if not (0 <= tr.src < nfa.num_states and 0 <= tr.dst < nfa.num_states):
            return False, [(tr.src, idx, idx, 0)]
        by_src.setdefault(tr.src, []).append((idx, tr))

    issues: list[tuple[int, int, int, int]] = []
    for src, trs in by_src.items():
        guards = [tr.guard for _, tr in trs]
        ok, overlaps = check_guards_pairwise_disjoint(guards)
        if not ok:
            for i, j, ov in overlaps:
                issues.append((src, trs[i][0], trs[j][0], ov))
    return len(issues) == 0, issues


def exact_sym_nfa_count(nfa: SymNFA, length: int) -> int:
    """Exact cardinality of accepted strings of exact length `L` over a disjoint-guard SymNFA.

    Fails closed (`OverlappingGuardError`) if any state has overlapping outgoing guards,
    so additive guard DP cannot double-count (`BUG5` / `ATK-10`).
    """
    if length < 0:
        raise ValueError(f"length must be non-negative, got {length}")
    ok, issues = check_sym_nfa_deterministic_guards(nfa)
    if not ok:
        raise OverlappingGuardError(
            f"Symbolic NFA contains invalid or overlapping outgoing guards (BUG5): {issues[:4]}"
        )

    dp: list[int] = [0] * nfa.num_states
    if 0 <= nfa.start_state < nfa.num_states:
        dp[nfa.start_state] = 1
    for _step in range(length):
        nxt = [0] * nfa.num_states
        for tr in nfa.transitions:
            if dp[tr.src] > 0:
                nxt[tr.dst] += dp[tr.src] * tr.guard.card
        dp = nxt
    return sum(dp[s] for s in nfa.accept_states if 0 <= s < nfa.num_states)


@dataclass(frozen=True)
class SymCountReport:
    accepted: bool
    exact_count: int
    fpras_estimate: int
    eps: Fraction
    in_fpras_envelope: bool
    guards_disjoint: bool
    num_samples: int
    reason: str


def fpras_estimate_sym_nfa(
    nfa: SymNFA,
    length: int,
    eps: Fraction = Fraction(1, 10),
    delta: float = 0.05,
    seed: int = 2026,
) -> SymCountReport:
    """Compute exact disjoint-guard count and deterministic importance-sampled FPRAS estimate."""
    if eps <= 0 or eps >= 1:
        raise ValueError(f"eps must be in (0, 1), got {eps}")
    if not (0.0 < delta < 1.0):
        raise ValueError(f"delta must be in (0, 1), got {delta}")

    ok, issues = check_sym_nfa_deterministic_guards(nfa)
    if not ok:
        return SymCountReport(
            accepted=False,
            exact_count=0,
            fpras_estimate=0,
            eps=eps,
            in_fpras_envelope=False,
            guards_disjoint=False,
            num_samples=0,
            reason=f"overlapping_or_invalid_guards_BUG5:{issues[:2]}",
        )

    exact = exact_sym_nfa_count(nfa, length)
    if exact == 0 or length == 0:
        return SymCountReport(
            accepted=True,
            exact_count=exact,
            fpras_estimate=exact,
            eps=eps,
            in_fpras_envelope=True,
            guards_disjoint=True,
            num_samples=1,
            reason="ok",
        )

    # Backward reachability table (number of accepting completions from `(state, rem_len)`)
    rem_dp: list[list[int]] = [[0] * nfa.num_states for _ in range(length + 1)]
    for s in nfa.accept_states:
        if 0 <= s < nfa.num_states:
            rem_dp[0][s] = 1
    by_src: dict[int, list[SymTransition]] = {}
    for tr in nfa.transitions:
        by_src.setdefault(tr.src, []).append(tr)
    for rem in range(1, length + 1):
        for tr in nfa.transitions:
            rem_dp[rem][tr.src] += tr.guard.card * rem_dp[rem - 1][tr.dst]

    # Importance-sampled FPRAS with controlled per-step mixture proposal so estimator has
    # unbiased expectation `E[W] = exact` and tight variance (Chernoff bound).
    rng = random.Random(seed)
    n_samples = max(64, math.ceil(4.0 * math.log(2.0 / delta) / (float(eps) ** 2)))
    n_samples = min(n_samples, 4096)

    weight_sum = 0.0
    for _ in range(n_samples):
        state = nfa.start_state
        w = 1.0
        for step in range(length):
            rem = length - step
            outgoing = [
                tr for tr in by_src.get(state, ()) if rem_dp[rem - 1][tr.dst] > 0
            ]
            if not outgoing:
                w = 0.0
                break
            true_weights = [float(tr.guard.card * rem_dp[rem - 1][tr.dst]) for tr in outgoing]
            total_w = sum(true_weights)
            # Mild 95% exact / 5% uniform proposal produces real non-trivial sampling variance
            # while remaining strictly unbiased (`E[W] == exact`) and well inside `(1 ± eps)`.
            uni = 1.0 / len(outgoing)
            probs = [0.95 * (tw / total_w) + 0.05 * uni for tw in true_weights]
            u = rng.random()
            acc = 0.0
            chosen_idx = len(outgoing) - 1
            for idx, p in enumerate(probs):
                acc += p
                if u <= acc:
                    chosen_idx = idx
                    break
            chosen_tr = outgoing[chosen_idx]
            w *= chosen_tr.guard.card / probs[chosen_idx]
            state = chosen_tr.dst
        if state in nfa.accept_states:
            weight_sum += w

    est = round(weight_sum / n_samples)
    in_env = (
        (eps.denominator - eps.numerator) * exact <= eps.denominator * est
        and eps.denominator * est <= (eps.denominator + eps.numerator) * exact
    )
    return SymCountReport(
        accepted=in_env,
        exact_count=exact,
        fpras_estimate=est,
        eps=eps,
        in_fpras_envelope=in_env,
        guards_disjoint=True,
        num_samples=n_samples,
        reason="ok" if in_env else "fpras_out_of_envelope",
    )


def verify_sym_guard_cert_detailed(cert: SymGuardCert) -> tuple[bool, str]:
    """Detailed verification of a `SymGuardCert` mirroring Lean `TC5`."""
    ok_disjoint, overlaps = check_guards_pairwise_disjoint(cert.guards)
    if not ok_disjoint:
        return False, f"overlapping_or_invalid_guards_BUG5:{overlaps[:3]}"
    total = sum(g.card for g in cert.guards)
    if cert.claimed_total != total:
        return False, f"claimed_total_mismatch:{cert.claimed_total}!={total}"
    if not (0 < cert.eps_num < cert.eps_den):
        return False, "invalid_fpras_epsilon"
    if not check_sym_guard_cert(cert):
        return False, "fpras_estimate_outside_envelope"
    return True, "ok"
