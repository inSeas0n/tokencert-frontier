"""Exact rational constrained-decoding (2610.35328) and GAD (2405.21047) verifier.

Provides:
  1. Exact rational Non-Degradation verification (`TC4a`, arXiv:2610.35328) across
     +FC (Format), +VC (Validity), and +RC (Reasoning) tiers, rejecting dead-end
     masks (`Z_t = 0`, `BUG4a`) and excluded ground truth (`Y* not in Y_C`, `ATK-09`).
  2. Exact bottom-up Grammar-Aligned Decoding (`TC4b`, arXiv:2405.21047) suffix-mass
     computation vs. naive local stepwise masking, quantifying exact odds distortion,
     TV distance, and KL divergence (detecting the 3x `BUG4b` bias witness).
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction

from tokencert.checker import check_gad_cert, check_non_degradation
from tokencert.ir import ConstrainedDecodingCert, GADCert, RatPair


@dataclass(frozen=True)
class NonDegradationReport:
    accepted: bool
    tier: str  # "+FC" | "+VC" | "+RC"
    ground_truth_in_c: bool
    p_unconstrained: Fraction | None
    prod_z: Fraction | None
    p_constrained: Fraction | None
    improvement_factor: Fraction | None
    strict_improvement: bool
    reason: str


def verify_non_degradation_detailed(
    cert: ConstrainedDecodingCert,
    tier: str = "+VC",
) -> NonDegradationReport:
    """Verify arXiv:2610.35328 Non-Degradation Theorem using exact rational arithmetic."""
    if not cert.ground_truth_in_c:
        return NonDegradationReport(
            accepted=False,
            tier=tier,
            ground_truth_in_c=False,
            p_unconstrained=None,
            prod_z=None,
            p_constrained=None,
            improvement_factor=None,
            strict_improvement=False,
            reason="excluded_ground_truth_ATK09",
        )
    if cert.p_star.den <= 0 or cert.p_star.num <= 0 or cert.p_star.num > cert.p_star.den:
        return NonDegradationReport(
            accepted=False,
            tier=tier,
            ground_truth_in_c=True,
            p_unconstrained=None,
            prod_z=None,
            p_constrained=None,
            improvement_factor=None,
            strict_improvement=False,
            reason="invalid_p_star_probability",
        )

    prod_z = Fraction(1, 1)
    for idx, z in enumerate(cert.step_masses):
        if z.den <= 0 or z.num <= 0:
            return NonDegradationReport(
                accepted=False,
                tier=tier,
                ground_truth_in_c=True,
                p_unconstrained=Fraction(cert.p_star.num, cert.p_star.den),
                prod_z=Fraction(0, 1),
                p_constrained=None,
                improvement_factor=None,
                strict_improvement=False,
                reason=f"dead_end_zero_mass_step_{idx}_BUG4a",
            )
        if z.num > z.den:
            return NonDegradationReport(
                accepted=False,
                tier=tier,
                ground_truth_in_c=True,
                p_unconstrained=Fraction(cert.p_star.num, cert.p_star.den),
                prod_z=None,
                p_constrained=None,
                improvement_factor=None,
                strict_improvement=False,
                reason=f"step_mass_exceeds_one_step_{idx}",
            )
        prod_z *= Fraction(z.num, z.den)

    p_star = Fraction(cert.p_star.num, cert.p_star.den)
    p_constrained = p_star / prod_z
    improvement = Fraction(1, 1) / prod_z
    accepted = check_non_degradation(cert) and p_constrained >= p_star
    return NonDegradationReport(
        accepted=accepted,
        tier=tier,
        ground_truth_in_c=True,
        p_unconstrained=p_star,
        prod_z=prod_z,
        p_constrained=p_constrained,
        improvement_factor=improvement,
        strict_improvement=prod_z < 1,
        reason="ok" if accepted else "non_degradation_failed",
    )


@dataclass(frozen=True)
class GrammarTreeNode:
    """Finite probabilistic prefix tree for exact GAD vs. local-masking verification."""

    label: str
    is_leaf: bool = False
    is_valid: bool = False
    children: tuple[tuple[str, Fraction, GrammarTreeNode], ...] = ()


def build_bug4b_tree() -> GrammarTreeNode:
    """Canonical arXiv:2405.21047 `BUG4b` tree exhibiting 3x naive local-masking odds bias.

    Root:
      - `'a'` (prob 1/2):
          - `'1'` (prob 1/5) -> valid leaf `"a1"` (joint valid mass 1/10)
          - `'0'` (prob 4/5) -> invalid leaf `"a0"`
      - `'b'` (prob 1/2):
          - `'1'` (prob 1) -> valid leaf `"b1"` (joint valid mass 5/10)

    Exact GAD conditional distribution: `P("a1" | C) = 1/6`, `P("b1" | C) = 5/6`.
    Naive local stepwise masking: `P_local("a1") = 1/2`, `P_local("b1") = 1/2` (3x bias on `"a1"`).
    """
    node_a = GrammarTreeNode(
        label="a",
        children=(
            ("1", Fraction(1, 5), GrammarTreeNode(label="a1", is_leaf=True, is_valid=True)),
            ("0", Fraction(4, 5), GrammarTreeNode(label="a0", is_leaf=True, is_valid=False)),
        ),
    )
    node_b = GrammarTreeNode(
        label="b",
        children=(
            ("1", Fraction(1, 1), GrammarTreeNode(label="b1", is_leaf=True, is_valid=True)),
        ),
    )
    return GrammarTreeNode(
        label="",
        children=(
            ("a", Fraction(1, 2), node_a),
            ("b", Fraction(1, 2), node_b),
        ),
    )


def build_deadend_bug4a_tree() -> GrammarTreeNode:
    """Tree containing a locally unmasked prefix `'d'` whose entire subtree is invalid (`Z=0`)."""
    dead_branch = GrammarTreeNode(
        label="d",
        children=(
            ("x", Fraction(1, 2), GrammarTreeNode(label="dx", is_leaf=True, is_valid=False)),
            ("y", Fraction(1, 2), GrammarTreeNode(label="dy", is_leaf=True, is_valid=False)),
        ),
    )
    good_branch = GrammarTreeNode(
        label="g",
        children=(
            ("1", Fraction(1, 1), GrammarTreeNode(label="g1", is_leaf=True, is_valid=True)),
        ),
    )
    return GrammarTreeNode(
        label="",
        children=(
            ("d", Fraction(1, 2), dead_branch),
            ("g", Fraction(1, 2), good_branch),
        ),
    )


def compute_valid_suffix_mass(node: GrammarTreeNode) -> Fraction:
    """Exact bottom-up valid completion mass under `node` (arXiv:2405.21047)."""
    if node.is_leaf:
        return Fraction(1, 1) if node.is_valid else Fraction(0, 1)
    total = Fraction(0, 1)
    for _tok, prob, child in node.children:
        total += prob * compute_valid_suffix_mass(child)
    return total


def compute_exact_gad_distribution(root: GrammarTreeNode) -> dict[str, Fraction]:
    """Compute exact global conditional distribution `P(y | y in C)` over valid leaves."""
    total_valid = compute_valid_suffix_mass(root)
    if total_valid <= 0:
        return {}
    leaves: dict[str, Fraction] = {}

    def walk(node: GrammarTreeNode, joint_p: Fraction) -> None:
        if node.is_leaf:
            if node.is_valid:
                leaves[node.label] = leaves.get(node.label, Fraction(0, 1)) + joint_p / total_valid
            return
        for _tok, prob, child in node.children:
            walk(child, joint_p * prob)

    walk(root, Fraction(1, 1))
    return leaves


def compute_local_masked_distribution(
    root: GrammarTreeNode,
    lookahead_prune_deadends: bool = True,
) -> tuple[dict[str, Fraction], Fraction]:
    """Compute naive local stepwise masked distribution & dead-end failure mass.

    At each internal node:
      - Keeps every child that is either valid (if leaf) or has a non-empty valid subtree
        (if `lookahead_prune_deadends=True`, modeling 1-token validity masking) OR all
        non-leaf children (modeling myopic local prefix masking that can enter dead-ends).
      - Renormalizes ONLY by the immediate local token probabilities (ignoring downstream
        valid suffix mass!), which reproduces `BUG4b` (3x bias on `build_bug4b_tree()`).
    """
    leaves: dict[str, Fraction] = {}
    dead_mass = Fraction(0, 1)

    def walk(node: GrammarTreeNode, reach_p: Fraction) -> None:
        nonlocal dead_mass
        if node.is_leaf:
            if node.is_valid:
                leaves[node.label] = leaves.get(node.label, Fraction(0, 1)) + reach_p
            else:
                dead_mass += reach_p
            return

        allowed: list[tuple[Fraction, GrammarTreeNode]] = []
        for _tok, prob, child in node.children:
            if child.is_leaf:
                if child.is_valid:
                    allowed.append((prob, child))
            elif lookahead_prune_deadends:
                if compute_valid_suffix_mass(child) > 0:
                    allowed.append((prob, child))
            else:
                allowed.append((prob, child))

        z_local = sum((p for p, _ in allowed), Fraction(0, 1))
        if z_local <= 0:
            dead_mass += reach_p
            return
        for prob, child in allowed:
            walk(child, reach_p * (prob / z_local))

    walk(root, Fraction(1, 1))
    return leaves, dead_mass


@dataclass(frozen=True)
class GADTreeAudit:
    gad_exact: dict[str, Fraction]
    local_masked: dict[str, Fraction]
    dead_end_mass: Fraction
    is_aligned: bool
    max_odds_bias_ratio: float
    tv_distance: Fraction
    kl_local_to_gad: float


def audit_grammar_tree(
    root: GrammarTreeNode,
    lookahead_prune_deadends: bool = True,
) -> GADTreeAudit:
    """Compare exact GAD conditional distribution against naive local stepwise masking."""
    gad = compute_exact_gad_distribution(root)
    local, dead_mass = compute_local_masked_distribution(
        root, lookahead_prune_deadends=lookahead_prune_deadends
    )
    all_keys = sorted(set(gad.keys()) | set(local.keys()))

    max_ratio = 1.0
    tv = Fraction(0, 1)
    kl = 0.0
    for k in all_keys:
        p_g = gad.get(k, Fraction(0, 1))
        p_l = local.get(k, Fraction(0, 1))
        tv += abs(p_g - p_l)
        if p_g > 0 and p_l > 0:
            r = float(p_l / p_g)
            inv_r = float(p_g / p_l)
            max_ratio = max(max_ratio, r, inv_r)
            kl += float(p_l) * math.log(r)
        elif p_l > 0 and p_g == 0:
            max_ratio = float("inf")
            kl = float("inf")
    tv = tv / 2

    is_aligned = (dead_mass == 0) and (gad == local)
    return GADTreeAudit(
        gad_exact=gad,
        local_masked=local,
        dead_end_mass=dead_mass,
        is_aligned=is_aligned,
        max_odds_bias_ratio=max_ratio,
        tv_distance=tv,
        kl_local_to_gad=kl,
    )


def verify_two_branch_gad(
    branch_a_valid: RatPair,
    branch_b_valid: RatPair,
    claimed_branch_a: RatPair,
) -> tuple[bool, Fraction, float]:
    """Verify two-branch GAD alignment certificate and compute exact odds bias ratio."""
    cert = GADCert(
        branch_a_valid=branch_a_valid,
        branch_b_valid=branch_b_valid,
        claimed_branch_a=claimed_branch_a,
    )
    ok = check_gad_cert(cert)
    if (
        branch_a_valid.den <= 0
        or branch_b_valid.den <= 0
        or claimed_branch_a.den <= 0
        or branch_a_valid.num <= 0
        or branch_b_valid.num <= 0
        or claimed_branch_a.num <= 0
    ):
        return False, Fraction(0, 1), float("inf")
    fa = Fraction(branch_a_valid.num, branch_a_valid.den)
    fb = Fraction(branch_b_valid.num, branch_b_valid.den)
    exact = fa / (fa + fb)
    claimed = Fraction(claimed_branch_a.num, claimed_branch_a.den)
    bias = max(float(claimed / exact), float(exact / claimed))
    return ok, exact, bias
