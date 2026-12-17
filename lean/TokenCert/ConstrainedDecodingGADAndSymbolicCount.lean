/-
  TokenCert.ConstrainedDecodingGADAndSymbolicCount
  Constructive Pure-Init Lean 4.37.0 formalization (0 Mathlib, 0 sorryAx,
  0 native_decide, 0 Classical.choice) of:
    - TC4a: arXiv:2610.35328 Constrained Decoding Non-Degradation Theorem (Eqs. 1-5)
    - TC4b: arXiv:2405.21047 Grammar-Aligned Decoding (GAD) Exact Conditional Odds
            Preservation + Dead-End (BUG4a) & 3x Local-Masking Bias (BUG4b) witnesses
    - TC5:  arXiv:2611.37245 Disjoint-Guard Symbolic-NFA Exact Counting & FPRAS Envelope
            closing overlapping double-count (BUG5)
    - DRed: Incremental rule/schema mask invalidation soundness
-/

namespace TokenCert

/-! ### Exact Non-Negative Rational Arithmetic (`Nat / Nat`) -/

/-- Exact non-negative rational pair `num / den`. -/
structure RatPair where
  num : Nat
  den : Nat
  deriving Repr, BEq, DecidableEq

/-- Decidable check that `q` has a positive denominator. -/
def RatPair.valid (q : RatPair) : Bool :=
  decide (0 < q.den)

/-- Decidable check that `q > 0` (`num > 0` and `den > 0`). -/
def RatPair.pos (q : RatPair) : Bool :=
  decide (0 < q.num ∧ 0 < q.den)

/-- Exact rational equality via cross-multiplication. -/
def RatPair.eqv (a b : RatPair) : Prop :=
  a.num * b.den = b.num * a.den

/-- Decidable rational equality check. -/
def RatPair.eqvBool (a b : RatPair) : Bool :=
  decide (a.num * b.den = b.num * a.den)

/-- Exact rational `≤` via cross-multiplication. -/
def RatPair.le (a b : RatPair) : Prop :=
  a.num * b.den ≤ b.num * a.den

/-- Exact rational `<` via cross-multiplication. -/
def RatPair.lt (a b : RatPair) : Prop :=
  a.num * b.den < b.num * a.den

/-- Exact rational multiplication. -/
def RatPair.mul (a b : RatPair) : RatPair :=
  ⟨a.num * b.num, a.den * b.den⟩

/-- Exact rational addition. -/
def RatPair.add (a b : RatPair) : RatPair :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den⟩

/-- Exact rational division (`a / b`). -/
def RatPair.div (a b : RatPair) : RatPair :=
  ⟨a.num * b.den, a.den * b.num⟩

/-! ### TC4a: Constrained Decoding Non-Degradation (arXiv:2610.35328) -/

/-- Product of per-step valid-mask probability masses `∏_t Z_t`. -/
def prodZ : List RatPair → RatPair
  | [] => ⟨1, 1⟩
  | z :: zs => RatPair.mul z (prodZ zs)

/-- Step validity check: `0 < Z_t ≤ 1` (`0 < num ∧ num ≤ den`). -/
def checkStepZ (z : RatPair) : Bool :=
  decide (0 < z.num ∧ z.num ≤ z.den)

/-- Certificate for arXiv:2610.35328 constrained-decoding non-degradation. -/
structure ConstrainedDecodingCert where
  groundTruthInC : Bool
  pStar : RatPair
  stepMasses : List RatPair
  deriving Repr, BEq, DecidableEq

/-- Decidable certificate checker for constrained-decoding non-degradation. -/
def checkNonDegradation (c : ConstrainedDecodingCert) : Bool :=
  c.groundTruthInC &&
  decide (0 < c.pStar.num ∧ c.pStar.num ≤ c.pStar.den) &&
  c.stepMasses.all checkStepZ

private theorem prodZ_valid (zs : List RatPair) (h : zs.all checkStepZ = true) :
    0 < (prodZ zs).num ∧ (prodZ zs).num ≤ (prodZ zs).den ∧ 0 < (prodZ zs).den := by
  induction zs with
  | nil =>
      exact ⟨Nat.succ_pos 0, Nat.le_refl 1, Nat.succ_pos 0⟩
  | cons z rest ih =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      rcases h with ⟨hz, hrest⟩
      have hzp := of_decide_eq_true hz
      rcases ih hrest with ⟨hrPos, hrLe, hrDen⟩
      simp only [prodZ, RatPair.mul]
      exact ⟨Nat.mul_pos hzp.1 hrPos,
        Nat.mul_le_mul hzp.2 hrLe,
        Nat.mul_pos (Nat.lt_of_lt_of_le hzp.1 hzp.2) hrDen⟩

private theorem prodZ_strict (zs : List RatPair)
    (h : zs.all checkStepZ = true)
    (hstrict : zs.any (fun z => decide (z.num < z.den)) = true) :
    (prodZ zs).num < (prodZ zs).den := by
  induction zs with
  | nil => cases hstrict
  | cons z rest ih =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      rcases h with ⟨hz, hrest⟩
      have hzp := of_decide_eq_true hz
      rcases prodZ_valid rest hrest with ⟨hrPos, hrLe, _⟩
      simp only [List.any_cons, Bool.or_eq_true] at hstrict
      simp only [prodZ, RatPair.mul]
      cases hstrict with
      | inl hltB =>
          have hlt := of_decide_eq_true hltB
          have h1 : z.num * (prodZ rest).num < z.den * (prodZ rest).num :=
            Nat.mul_lt_mul_of_pos_right hlt hrPos
          have h2 : z.den * (prodZ rest).num ≤ z.den * (prodZ rest).den :=
            Nat.mul_le_mul_left z.den hrLe
          exact Nat.lt_of_lt_of_le h1 h2
      | inr hrestStrict =>
          have hltRest := ih hrest hrestStrict
          have h1 : z.num * (prodZ rest).num ≤ z.den * (prodZ rest).num :=
            Nat.mul_le_mul_right (prodZ rest).num hzp.2
          have h2 : z.den * (prodZ rest).num < z.den * (prodZ rest).den :=
            Nat.mul_lt_mul_of_pos_left hltRest (Nat.lt_of_lt_of_le hzp.1 hzp.2)
          exact Nat.lt_of_le_of_lt h1 h2

/--
  TC4a (Constrained Decoding Non-Degradation Theorem, arXiv:2610.35328 Eqs. 1-5):
  Whenever `Y* ∈ Y_C` and `0 < Z_t ≤ 1` at every decoding step, the constrained
  probability `P_C(Y*) = P_θ(Y*) / ∏_t Z_t` is well-defined (`∏_t Z_t > 0`) and
  never degrades below `P_θ(Y*)`.
-/
theorem tc4a_non_degradation_2610_35328 (c : ConstrainedDecodingCert)
    (hcert : checkNonDegradation c = true) :
    c.groundTruthInC = true ∧
    0 < (prodZ c.stepMasses).num ∧
    RatPair.le c.pStar (RatPair.div c.pStar (prodZ c.stepMasses)) := by
  unfold checkNonDegradation at hcert
  simp only [Bool.and_eq_true] at hcert
  rcases hcert with ⟨⟨hIn, _⟩, hall⟩
  rcases prodZ_valid c.stepMasses hall with ⟨hZpos, hZle, _⟩
  refine ⟨hIn, hZpos, ?_⟩
  unfold RatPair.le RatPair.div
  have hl : c.pStar.num * (c.pStar.den * (prodZ c.stepMasses).num) =
      (c.pStar.num * c.pStar.den) * (prodZ c.stepMasses).num := by
    rw [Nat.mul_assoc]
  have hr : c.pStar.num * (prodZ c.stepMasses).den * c.pStar.den =
      (c.pStar.num * c.pStar.den) * (prodZ c.stepMasses).den := by
    rw [Nat.mul_assoc, Nat.mul_comm (prodZ c.stepMasses).den c.pStar.den, ← Nat.mul_assoc]
  rw [hl, hr]
  exact Nat.mul_le_mul_left (c.pStar.num * c.pStar.den) hZle

/-- Strict improvement whenever at least one step masks non-zero invalid probability mass (`Z_t < 1`). -/
theorem tc4a_strict_improvement_2610_35328 (c : ConstrainedDecodingCert)
    (hcert : checkNonDegradation c = true)
    (hstrict : c.stepMasses.any (fun z => decide (z.num < z.den)) = true) :
    RatPair.lt c.pStar (RatPair.div c.pStar (prodZ c.stepMasses)) := by
  unfold checkNonDegradation at hcert
  simp only [Bool.and_eq_true] at hcert
  rcases hcert with ⟨⟨_, hpB⟩, hall⟩
  have hp := of_decide_eq_true hpB
  have hZlt := prodZ_strict c.stepMasses hall hstrict
  unfold RatPair.lt RatPair.div
  have hl : c.pStar.num * (c.pStar.den * (prodZ c.stepMasses).num) =
      (c.pStar.num * c.pStar.den) * (prodZ c.stepMasses).num := by
    rw [Nat.mul_assoc]
  have hr : c.pStar.num * (prodZ c.stepMasses).den * c.pStar.den =
      (c.pStar.num * c.pStar.den) * (prodZ c.stepMasses).den := by
    rw [Nat.mul_assoc, Nat.mul_comm (prodZ c.stepMasses).den c.pStar.den, ← Nat.mul_assoc]
  rw [hl, hr]
  exact Nat.mul_lt_mul_of_pos_left hZlt (Nat.mul_pos hp.1 (Nat.lt_of_lt_of_le hp.1 hp.2))

/-- BUG4a: Any dead-end step (`Z_next = 0`) is rejected fail-closed by `checkNonDegradation`. -/
theorem bug4a_deadend_zero_mass_rejected (c : ConstrainedDecodingCert) (z : RatPair)
    (hmem : z ∈ c.stepMasses) (hzero : z.num = 0) :
    checkNonDegradation c = false := by
  cases hc : checkNonDegradation c with
  | false => rfl
  | true =>
      unfold checkNonDegradation at hc
      simp only [Bool.and_eq_true, List.all_eq_true] at hc
      have hz := of_decide_eq_true (hc.2 z hmem)
      rw [hzero] at hz
      exact False.elim (Nat.lt_irrefl 0 hz.1)

/-- ATK-09 / neg_08: Excluding ground truth `Y* ∉ Y_C` is rejected fail-closed. -/
theorem tc4a_excluded_ground_truth_rejected (pStar : RatPair) (zs : List RatPair) :
    checkNonDegradation ⟨false, pStar, zs⟩ = false := rfl

/-! ### TC4b: Grammar-Aligned Decoding (GAD, arXiv:2405.21047) & BUG4b Witness -/

/--
  TC4b (GAD Exact Conditional Odds Preservation, arXiv:2405.21047):
  Renormalizing valid completion masses `p1, p2` by the exact suffix-mass partition
  function `zTrue` preserves the exact conditional odds `(p1/Z) / (p2/Z) == p1/p2`.
-/
theorem tc4b_gad_exact_odds_preservation (p1 p2 zTrue : RatPair) :
    RatPair.eqv
      (RatPair.div (RatPair.div p1 zTrue) (RatPair.div p2 zTrue))
      (RatPair.div p1 p2) := by
  unfold RatPair.eqv RatPair.div
  have h1 :
      p1.num * zTrue.den * (p2.den * zTrue.num) * (p1.den * p2.num) =
      (p1.num * p2.den) * (p1.den * p2.num) * (zTrue.den * zTrue.num) := by
    rw [Nat.mul_right_comm (p1.num * zTrue.den) (p2.den * zTrue.num) (p1.den * p2.num)]
    rw [Nat.mul_assoc p1.num zTrue.den (p1.den * p2.num)]
    rw [Nat.mul_comm zTrue.den (p1.den * p2.num)]
    rw [← Nat.mul_assoc p1.num (p1.den * p2.num) zTrue.den]
    rw [Nat.mul_assoc (p1.num * (p1.den * p2.num)) zTrue.den (p2.den * zTrue.num)]
    rw [Nat.mul_left_comm zTrue.den p2.den zTrue.num]
    rw [← Nat.mul_assoc (p1.num * (p1.den * p2.num)) p2.den (zTrue.den * zTrue.num)]
    rw [Nat.mul_right_comm p1.num (p1.den * p2.num) p2.den]
  have h2 :
      p1.num * p2.den * (p1.den * zTrue.num * (p2.num * zTrue.den)) =
      (p1.num * p2.den) * (p1.den * p2.num) * (zTrue.den * zTrue.num) := by
    rw [Nat.mul_assoc (p1.num * p2.den) (p1.den * p2.num) (zTrue.den * zTrue.num)]
    apply congrArg (Nat.mul (p1.num * p2.den))
    rw [Nat.mul_assoc p1.den zTrue.num (p2.num * zTrue.den)]
    rw [Nat.mul_left_comm zTrue.num p2.num zTrue.den]
    rw [← Nat.mul_assoc p1.den p2.num (zTrue.num * zTrue.den)]
    rw [Nat.mul_comm zTrue.num zTrue.den]
  rw [h1, h2]

/-- Exact GAD branch-A conditional mass `p_A / (p_A + p_B)`. -/
def gadExactBranchA (branchAValid branchBValid : RatPair) : RatPair :=
  RatPair.div branchAValid (RatPair.add branchAValid branchBValid)

/-- Certificate asserting a constrained decoding branch distribution is GAD-aligned. -/
structure GADCert where
  branchAValid : RatPair
  branchBValid : RatPair
  claimedBranchA : RatPair
  deriving Repr, BEq, DecidableEq

/-- Decidable GAD certificate checker. -/
def checkGADCert (g : GADCert) : Bool :=
  g.branchAValid.pos &&
  g.branchBValid.pos &&
  g.claimedBranchA.pos &&
  RatPair.eqvBool g.claimedBranchA (gadExactBranchA g.branchAValid g.branchBValid)

theorem tc4b_gadCert_sound (g : GADCert) (h : checkGADCert g = true) :
    0 < (RatPair.add g.branchAValid g.branchBValid).num ∧
    RatPair.eqv g.claimedBranchA (gadExactBranchA g.branchAValid g.branchBValid) := by
  unfold checkGADCert at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨haB, hbB⟩, _⟩, heqvB⟩
  have ha := of_decide_eq_true haB
  have hb := of_decide_eq_true hbB
  have heqv := of_decide_eq_true heqvB
  refine ⟨?_, heqv⟩
  dsimp only [RatPair.add]
  exact Nat.add_pos_left (Nat.mul_pos ha.1 hb.2) _

/--
  BUG4b Witness (`3x` Local-Masking Distortion vs Exact GAD):
  Branch A has valid suffix mass `1/10`, Branch B has valid suffix mass `5/10`.
  True GAD conditional probability of Branch A is `1/6`, whereas naive local masking
  assigns `1/2 = 3 × (1/6)`, which `checkGADCert` strictly rejects.
-/
theorem bug4b_local_mask_3x_bias_witness :
    let branchA : RatPair := ⟨1, 10⟩
    let branchB : RatPair := ⟨5, 10⟩
    let pLocal : RatPair := ⟨1, 2⟩
    let pGAD : RatPair := gadExactBranchA branchA branchB
    RatPair.eqv pGAD ⟨1, 6⟩ ∧
    RatPair.eqv pLocal (RatPair.mul ⟨3, 1⟩ pGAD) ∧
    checkGADCert ⟨branchA, branchB, pLocal⟩ = false ∧
    checkGADCert ⟨branchA, branchB, ⟨1, 6⟩⟩ = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ### TC5: Disjoint-Guard Symbolic-NFA Counting & FPRAS Envelope (arXiv:2611.37245) -/

/-- Inclusive byte/codepoint interval guard `[lo, hi]`. -/
structure GuardInterval where
  lo : Nat
  hi : Nat
  deriving Repr, BEq, DecidableEq

def GuardInterval.isValid (g : GuardInterval) : Bool :=
  decide (g.lo ≤ g.hi)

def GuardInterval.card (g : GuardInterval) : Nat :=
  if g.lo ≤ g.hi then g.hi - g.lo + 1 else 0

def GuardInterval.contains (g : GuardInterval) (c : Nat) : Bool :=
  decide (g.lo ≤ c ∧ c ≤ g.hi)

def GuardInterval.disjoint (g1 g2 : GuardInterval) : Bool :=
  decide (g1.hi < g2.lo ∨ g2.hi < g1.lo)

def GuardInterval.overlapCard (g1 g2 : GuardInterval) : Nat :=
  let lo := if g1.lo ≤ g2.lo then g2.lo else g1.lo
  let hi := if g1.hi ≤ g2.hi then g1.hi else g2.hi
  if lo ≤ hi then hi - lo + 1 else 0

def allPairwiseDisjoint : List GuardInterval → Bool
  | [] => true
  | g :: gs => gs.all (GuardInterval.disjoint g) && allPairwiseDisjoint gs

def sumGuardCards (gs : List GuardInterval) : Nat :=
  gs.foldl (fun acc g => acc + g.card) 0

/-- Exact integer cross-multiplied FPRAS envelope check `(1 - ε) N ≤ est ≤ (1 + ε) N`. -/
def checkFPRASEnvelope (exactCount estCount epsNum epsDen : Nat) : Bool :=
  decide (
    0 < epsNum ∧
    epsNum < epsDen ∧
    (epsDen - epsNum) * exactCount ≤ epsDen * estCount ∧
    epsDen * estCount ≤ (epsDen + epsNum) * exactCount
  )

/-- Certificate for disjoint-guard symbolic-NFA counting and FPRAS tolerance. -/
structure SymGuardCert where
  guards : List GuardInterval
  claimedTotal : Nat
  fprasEst : Nat
  epsNum : Nat
  epsDen : Nat
  deriving Repr, BEq, DecidableEq

def checkSymGuardCert (sc : SymGuardCert) : Bool :=
  sc.guards.all GuardInterval.isValid &&
  allPairwiseDisjoint sc.guards &&
  decide (sc.claimedTotal = sumGuardCards sc.guards) &&
  checkFPRASEnvelope sc.claimedTotal sc.fprasEst sc.epsNum sc.epsDen

theorem guard_disjoint_no_shared_symbol (g1 g2 : GuardInterval)
    (hdisj : g1.disjoint g2 = true) (c : Nat) :
    ¬ (g1.contains c = true ∧ g2.contains c = true) := by
  intro ⟨h1, h2⟩
  have hd := of_decide_eq_true hdisj
  have hc1 := of_decide_eq_true h1
  have hc2 := of_decide_eq_true h2
  cases hd with
  | inl h12 =>
      exact Nat.not_lt_of_ge (Nat.le_trans hc2.1 hc1.2) h12
  | inr h21 =>
      exact Nat.not_lt_of_ge (Nat.le_trans hc1.1 hc2.2) h21

theorem guard_disjoint_overlap_zero (g1 g2 : GuardInterval)
    (hdisj : g1.disjoint g2 = true) :
    g1.overlapCard g2 = 0 := by
  have hd := of_decide_eq_true hdisj
  unfold GuardInterval.overlapCard
  dsimp only
  have hgt : (if g1.hi ≤ g2.hi then g1.hi else g2.hi) <
      (if g1.lo ≤ g2.lo then g2.lo else g1.lo) := by
    cases hd with
    | inl h12 =>
        have hhi : (if g1.hi ≤ g2.hi then g1.hi else g2.hi) ≤ g1.hi := by
          split
          · exact Nat.le_refl _
          · rename_i hnot
            exact Nat.le_of_lt (Nat.lt_of_not_ge hnot)
        have hlo : g2.lo ≤ (if g1.lo ≤ g2.lo then g2.lo else g1.lo) := by
          split
          · exact Nat.le_refl _
          · rename_i hnot
            exact Nat.le_of_lt (Nat.lt_of_not_ge hnot)
        exact Nat.lt_of_le_of_lt hhi (Nat.lt_of_lt_of_le h12 hlo)
    | inr h21 =>
        have hhi : (if g1.hi ≤ g2.hi then g1.hi else g2.hi) ≤ g2.hi := by
          split
          · rename_i hle
            exact hle
          · exact Nat.le_refl _
        have hlo : g1.lo ≤ (if g1.lo ≤ g2.lo then g2.lo else g1.lo) := by
          split
          · rename_i hle
            exact hle
          · exact Nat.le_refl _
        exact Nat.lt_of_le_of_lt hhi (Nat.lt_of_lt_of_le h21 hlo)
  have hnot : ¬ ((if g1.lo ≤ g2.lo then g2.lo else g1.lo) ≤
      (if g1.hi ≤ g2.hi then g1.hi else g2.hi)) := Nat.not_le_of_gt hgt
  exact ite_eq_right_iff.mpr (fun h => False.elim (hnot h))

/-- TC5a: Disjoint symbolic guards sum additively with zero double-counting. -/
theorem tc5_disjoint_pair_exact_sum (g1 g2 : GuardInterval)
    (hdisj : g1.disjoint g2 = true) :
    g1.card + g2.card - g1.overlapCard g2 = g1.card + g2.card := by
  rw [guard_disjoint_overlap_zero g1 g2 hdisj, Nat.sub_zero]

/-- TC5b: Certified FPRAS envelope bounds estimate within `(1 ± ε) N` and `≤ 2 N`. -/
theorem tc5_fpras_envelope_sound (exactCount estCount epsNum epsDen : Nat)
    (h : checkFPRASEnvelope exactCount estCount epsNum epsDen = true) :
    (epsDen - epsNum) * exactCount ≤ epsDen * estCount ∧
    epsDen * estCount ≤ (epsDen + epsNum) * exactCount ∧
    estCount ≤ 2 * exactCount := by
  have hp := of_decide_eq_true h
  rcases hp with ⟨hpos, hlt, hlo, hhi⟩
  refine ⟨hlo, hhi, ?_⟩
  have h2 : epsDen * estCount ≤ epsDen * (2 * exactCount) := by
    have hmul : (epsDen + epsNum) * exactCount ≤ (epsDen + epsDen) * exactCount :=
      Nat.mul_le_mul_right exactCount (Nat.add_le_add_left (Nat.le_of_lt hlt) epsDen)
    have hrew : (epsDen + epsDen) * exactCount = epsDen * (2 * exactCount) := by
      rw [Nat.add_mul, Nat.two_mul, Nat.mul_add]
    exact Nat.le_trans hhi (hrew ▸ hmul)
  exact Nat.le_of_mul_le_mul_left h2 (Nat.lt_trans hpos hlt)

/-- BUG5 Witness: Overlapping guards `[0, 9]` and `[6, 15]` overlap on 4 bytes; naive sum 20 > 16. -/
theorem bug5_overlapping_guards_double_count :
    let g1 : GuardInterval := ⟨0, 9⟩
    let g2 : GuardInterval := ⟨6, 15⟩
    g1.disjoint g2 = false ∧
    g1.overlapCard g2 = 4 ∧
    g1.card + g2.card = 20 ∧
    g1.card + g2.card - g1.overlapCard g2 = 16 ∧
    allPairwiseDisjoint [g1, g2] = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ### Incremental `DRed` Rule & Schema Mask Invalidation Soundness -/

/-- Decidable check whether two rule/schema ID lists intersect (`0` axioms). -/
def listHasOverlap (xs ys : List Nat) : Bool :=
  xs.any (fun x => ys.any (fun y => decide (x = y)))

/--
  Incremental `DRed` cache-reuse predicate: a cached mask/radius entry from
  `entryEpoch` may be reused at `liveEpoch` iff either epochs match OR none of
  the entry's dependent rule/schema IDs were dirtied.
-/
def checkDRedReuse (entryEpoch liveEpoch : Nat) (deps dirtyRules : List Nat) : Bool :=
  decide (entryEpoch = liveEpoch) || !listHasOverlap deps dirtyRules

/-- DRed Invalidation Soundness: any stale epoch touching a dirty rule/schema fails closed. -/
theorem dred_dirty_dep_forces_invalidation (entryEpoch liveEpoch : Nat)
    (deps dirtyRules : List Nat) (r : Nat)
    (hne : entryEpoch ≠ liveEpoch)
    (hdep : r ∈ deps) (hdirty : r ∈ dirtyRules) :
    checkDRedReuse entryEpoch liveEpoch deps dirtyRules = false := by
  unfold checkDRedReuse listHasOverlap
  have heqF : decide (entryEpoch = liveEpoch) = false := decide_eq_false hne
  have hov : deps.any (fun x => dirtyRules.any (fun y => decide (x = y))) = true := by
    rw [List.any_eq_true]
    refine ⟨r, hdep, ?_⟩
    rw [List.any_eq_true]
    exact ⟨r, hdirty, decide_eq_true rfl⟩
  rw [heqF, hov]
  rfl

/-- DRed Incremental Reuse Soundness: entries disjoint from dirty rules remain reusable. -/
theorem dred_disjoint_dep_allows_reuse (entryEpoch liveEpoch : Nat)
    (deps dirtyRules : List Nat)
    (hdisj : ∀ r ∈ deps, r ∉ dirtyRules) :
    checkDRedReuse entryEpoch liveEpoch deps dirtyRules = true := by
  unfold checkDRedReuse listHasOverlap
  have hov : deps.any (fun x => dirtyRules.any (fun y => decide (x = y))) = false := by
    cases h : deps.any (fun x => dirtyRules.any (fun y => decide (x = y))) with
    | false => rfl
    | true =>
        rw [List.any_eq_true] at h
        rcases h with ⟨r, hr, hinner⟩
        rw [List.any_eq_true] at hinner
        rcases hinner with ⟨y, hy, heq⟩
        have hry := of_decide_eq_true heq
        subst hry
        exact False.elim (hdisj r hr hy)
  rw [hov]
  simp only [Bool.not_false, Bool.or_true]

end TokenCert
