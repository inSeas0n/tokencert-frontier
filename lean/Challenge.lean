import TokenCert

/-!
# The Theorems of TokenCert, Restated, and Their Axioms (`Challenge.lean`)

`lake build` builds this file. Structured after the Palomar / minimal-import `Challenge.lean`
convention (Pure `Init`-only Lean 4.37.0, `0` Mathlib):
- Each definitional `example` shows by `rfl` how every predicate and operator used by the main
  theorems unfolds into primitive Lean `Init` types (`Nat`, `Bool`, `List`, `Option`, `Prop`).
- Each theorem `example` restates all 28 curated headline theorems spanning all five core paper
  theorem families (`TC1a`, `TC2a`–`TC2b`, `TC3a`–`TC3b`, `TC4a`–`TC4b`, `TC5` + `DRed`, and
  unified certificate checker soundness & non-vacuity inhabitation) with their full un-abbreviated
  types.
- Every `#guard_msgs` block fails the build unless every audited theorem matches its exact live
  axiom footprint strictly within `{propext, Quot.sound}` (`4` zero-axiom, `12` `[propext]`-only,
  `12` `[propext, Quot.sound]`; **`0` `Classical.choice`**, `0` `sorryAx`,
  `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` custom axioms).
-/

namespace TokenCert.Challenge

/-! ## Definitions (Definitional Unfolding Checks) -/

example : Sym = Nat := rfl
example : Tok = List Sym := rfl
example : BPEDict = List MergeRule := rfl

example (a b : Tok) : tokEq a b = decide (a = b) := rfl

example (r : MergeRule) : applyRule r [] = [] := rfl
example (r : MergeRule) (x : Tok) (rest : List Tok) :
    applyRule r (x :: rest) = applyRuleAux r x rest := rfl

example (ts : List Tok) : applyRules [] ts = ts := rfl
example (r : MergeRule) (rs : BPEDict) (ts : List Tok) :
    applyRules (r :: rs) ts = applyRules rs (applyRule r ts) := rfl

example : initTokens [] = [] := rfl
example (c : Sym) (rest : List Sym) :
    initTokens (c :: rest) = [c] :: initTokens rest := rfl

example (dict : BPEDict) (s : List Sym) :
    bpeEncode dict s = applyRules dict (initTokens s) := rfl

example : flattenTokens [] = [] := rfl
example (t : Tok) (ts : List Tok) :
    flattenTokens (t :: ts) = t ++ flattenTokens ts := rfl

example (dict : BPEDict) :
    hasSelfPairRule dict = dict.any (fun r => tokEq r.left r.right && !r.left.isEmpty) := rfl

example (t : Tok) : selfPairRule t = ⟨t, t⟩ := rfl

example (t : Tok) : repeatTok t 0 = [] := rfl
example (t : Tok) (n : Nat) : repeatTok t (n + 1) = t :: repeatTok t n := rfl

example (ts : List Tok) : internalBoundaries ts = internalBoundariesAux 0 ts := rfl

example (dict : BPEDict) (s : List Sym) (ts : List Tok) :
    isCanonicalTiling dict s ts = decide (ts = bpeEncode dict s) := rfl

example (a : Sym) (k : Nat) :
    plainEvenBoundaries a k =
      internalBoundaries (bpeEncode [selfPairRule [a]] (List.replicate (2 * k) a)) := rfl

example (a : Sym) (k : Nat) :
    shiftedPrependedBoundaries a k =
      (internalBoundaries (bpeEncode [selfPairRule [a]] (a :: List.replicate (2 * k) a))).map
        (fun b => b - 1) := rfl

example (n : Nat) : listGetOpt [] n = none := rfl
example (x : Nat) (xs : List Nat) : listGetOpt (x :: xs) 0 = some x := rfl
example (x : Nat) (xs : List Nat) (n : Nat) :
    listGetOpt (x :: xs) (n + 1) = listGetOpt xs n := rfl

example (ranks : List Nat) (u : Nat) :
    rankAt ranks u = match listGetOpt ranks u with | some r => r | none => 0 := rfl

example (pa : ProductAutomaton) (ranks : List Nat) (radius : Nat) :
    checkProductDAGRank pa ranks radius =
      (decide (ranks.length = pa.numStates) &&
        pa.edges.all (checkEdgeRank pa.numStates ranks radius)) := rfl

example (rL rR a b : Nat) :
    checkCutWindow rL rR a b = decide (a ≤ b ∧ rL + rR + 1 ≤ b - a) := rfl

example (r : MergeRule) (xs ys : List Tok) :
    boundarySafeForRule r xs ys =
      match xs.getLast? with
      | none => true
      | some lx =>
          match ys.head? with
          | none => true
          | some hy => !(tokEq lx r.left && tokEq hy r.right) := rfl

example (xs ys : List Tok) : stagewiseCutSafe [] xs ys = true := rfl
example (r : MergeRule) (rs : BPEDict) (xs ys : List Tok) :
    stagewiseCutSafe (r :: rs) xs ys =
      (boundarySafeForRule r xs ys &&
        stagewiseCutSafe rs (applyRule r xs) (applyRule r ys)) := rfl

example (dict : BPEDict) (x y : List Sym) :
    isCertifiedCut dict x y = stagewiseCutSafe dict (initTokens x) (initTokens y) := rfl

example (c : Sym) (t : Tok) : symInTok c t = t.any (fun x => decide (x = c)) := rfl

example (dict : BPEDict) (c : Sym) :
    isBarrierSym dict c = dict.all (fun r => !symInTok c r.left && !symInTok c r.right) := rfl

example (a b : RatPair) : RatPair.eqv a b = (a.num * b.den = b.num * a.den) := rfl
example (a b : RatPair) : RatPair.le a b = (a.num * b.den ≤ b.num * a.den) := rfl
example (a b : RatPair) : RatPair.lt a b = (a.num * b.den < b.num * a.den) := rfl
example (a b : RatPair) : RatPair.mul a b = ⟨a.num * b.num, a.den * b.den⟩ := rfl
example (a b : RatPair) :
    RatPair.add a b = ⟨a.num * b.den + b.num * a.den, a.den * b.den⟩ := rfl
example (a b : RatPair) : RatPair.div a b = ⟨a.num * b.den, a.den * b.num⟩ := rfl

example : prodZ [] = ⟨1, 1⟩ := rfl
example (z : RatPair) (zs : List RatPair) : prodZ (z :: zs) = RatPair.mul z (prodZ zs) := rfl

example (z : RatPair) : checkStepZ z = decide (0 < z.num ∧ z.num ≤ z.den) := rfl

example (c : ConstrainedDecodingCert) :
    checkNonDegradation c =
      (c.groundTruthInC &&
        decide (0 < c.pStar.num ∧ c.pStar.num ≤ c.pStar.den) &&
        c.stepMasses.all checkStepZ) := rfl

example (a b : RatPair) : gadExactBranchA a b = RatPair.div a (RatPair.add a b) := rfl

example (g : GADCert) :
    checkGADCert g =
      (g.branchAValid.pos &&
        g.branchBValid.pos &&
        g.claimedBranchA.pos &&
        RatPair.eqvBool g.claimedBranchA (gadExactBranchA g.branchAValid g.branchBValid)) := rfl

example (g : GuardInterval) :
    g.card = (if g.lo ≤ g.hi then g.hi - g.lo + 1 else 0) := rfl

example (g1 g2 : GuardInterval) :
    g1.disjoint g2 = decide (g1.hi < g2.lo ∨ g2.hi < g1.lo) := rfl

example (g1 g2 : GuardInterval) :
    g1.overlapCard g2 =
      (let lo := if g1.lo ≤ g2.lo then g2.lo else g1.lo
       let hi := if g1.hi ≤ g2.hi then g1.hi else g2.hi
       if lo ≤ hi then hi - lo + 1 else 0) := rfl

example : allPairwiseDisjoint [] = true := rfl
example (g : GuardInterval) (gs : List GuardInterval) :
    allPairwiseDisjoint (g :: gs) =
      (gs.all (GuardInterval.disjoint g) && allPairwiseDisjoint gs) := rfl

example (gs : List GuardInterval) :
    sumGuardCards gs = gs.foldl (fun acc g => acc + g.card) 0 := rfl

example (exactCount estCount epsNum epsDen : Nat) :
    checkFPRASEnvelope exactCount estCount epsNum epsDen =
      decide (
        0 < epsNum ∧
        epsNum < epsDen ∧
        (epsDen - epsNum) * exactCount ≤ epsDen * estCount ∧
        epsDen * estCount ≤ (epsDen + epsNum) * exactCount
      ) := rfl

example (xs ys : List Nat) :
    listHasOverlap xs ys = xs.any (fun x => ys.any (fun y => decide (x = y))) := rfl

example (entryEpoch liveEpoch : Nat) (deps dirtyRules : List Nat) :
    checkDRedReuse entryEpoch liveEpoch deps dirtyRules =
      (decide (entryEpoch = liveEpoch) || !listHasOverlap deps dirtyRules) := rfl

example (cert : TokenCert) :
    checkTokenCert cert =
      (checkRadiusMode cert.dict cert.radiusMode &&
        isCertifiedCut cert.dict cert.spliceLeft cert.spliceRight &&
        checkNonDegradation cert.cdCert &&
        checkGADCert cert.gadCert &&
        checkSymGuardCert cert.symCert &&
        checkDRedReuse cert.dredEntryEpoch cert.dredLiveEpoch cert.dredDeps cert.dredDirty) := rfl

/-! ## Theorem Family TC1: Canonical BPE Tiling & Self-Pair Infinite Left-Ripple (`BUG1`) -/

example (dict : BPEDict) (s : List Sym) :
    flattenTokens (bpeEncode dict s) = s :=
  bpeEncode_flatten dict s

example (dict : BPEDict) (s : List Sym) (ts1 ts2 : List Tok)
    (h1 : isCanonicalTiling dict s ts1 = true)
    (h2 : isCanonicalTiling dict s ts2 = true) :
    ts1 = ts2 :=
  isCanonicalTiling_unique dict s ts1 ts2 h1 h2

example (a : Sym) (k b : Nat) (hb : b ∈ plainEvenBoundaries a k) :
    b ∉ shiftedPrependedBoundaries a k :=
  tc1a_selfPair_disjoint_boundaries a k b hb

example (a : Sym) (L : Nat) :
    ∃ (k off : Nat),
      off > L ∧
      off ∈ plainEvenBoundaries a k ∧
      off ∉ shiftedPrependedBoundaries a k :=
  tc1a_refutes_fixed_lookbehind a L

/-! ## Theorem Family TC2: Product-Automaton DAG Rank Radius (`TC2a`/`BUG2`) & Dense Cut Windows (`TC2b`) -/

example (pa : ProductAutomaton) (ranks : List Nat) (radius : Nat)
    (hcert : checkProductDAGRank pa ranks radius = true)
    {u v steps : Nat} (hp : ValidPath pa u v steps) :
    steps ≤ radius :=
  tc2a_productDAG_bounds_origin_radius pa ranks radius hcert hp

example (pa : ProductAutomaton) (ranks : List Nat) (radius : Nat)
    {u steps : Nat} (hpos : 0 < steps) (hcyc : ValidPath pa u u steps) :
    checkProductDAGRank pa ranks radius = false :=
  bug2_cycle_refutes_dagRank pa ranks radius hpos hcyc

example (pa : ProductAutomaton) (cw : CycleWitness)
    (hcw : checkCycleWitness pa cw = true) (ranks : List Nat) (radius : Nat) :
    checkProductDAGRank pa ranks radius = false :=
  cycleWitness_refutes_finite_radius pa cw hcw ranks radius

example (rL rR a b : Nat) (hw : checkCutWindow rL rR a b = true) :
    ∃ cut : Nat, a ≤ cut ∧ cut < b ∧ a + rL ≤ cut ∧ rR + 1 ≤ b - cut :=
  tc2b_dense_streaming_cut_window rL rR a b hw

example (rL rR a b : Nat) (hshort : b - a ≤ rL + rR) :
    ¬ ∃ cut : Nat, a + rL ≤ cut ∧ rR + 1 ≤ b - cut :=
  tc2b_underwidth_no_guaranteed_cut rL rR a b hshort

/-! ## Theorem Family TC3: Certified Streaming Cut-Point Splicing (`TC3a`/`TC3b`/`BUG3`) -/

example (dict : BPEDict) (x y : List Sym) (hcut : isCertifiedCut dict x y = true) :
    bpeEncode dict (x ++ y) = bpeEncode dict x ++ bpeEncode dict y :=
  tc3a_certified_cut_splice_eq dict x y hcut

example (dict : BPEDict) (pfx chunk sfx : List Sym)
    (h1 : isCertifiedCut dict pfx (chunk ++ sfx) = true)
    (h2 : isCertifiedCut dict chunk sfx = true) :
    bpeEncode dict (pfx ++ chunk ++ sfx) =
      bpeEncode dict pfx ++ bpeEncode dict chunk ++ bpeEncode dict sfx :=
  tc3b_subsequential_streaming_commit dict pfx chunk sfx h1 h2

example (dict : BPEDict) (c : Sym) (x tail : List Sym)
    (hbar : isBarrierSym dict c = true) :
    isCertifiedCut dict x (c :: tail) = true :=
  barrier_symbol_certifies_cut dict c x tail hbar

example :
    let dict : BPEDict := [⟨[97], [98]⟩]
    isCertifiedCut dict [97] [98] = false ∧
    bpeEncode dict ([97] ++ [98]) ≠ bpeEncode dict [97] ++ bpeEncode dict [98] :=
  bug3_uncertified_splice_desync

/-! ## Theorem Family TC4: Constrained-Decoding Non-Degradation (`TC4a`) & Exact GAD (`TC4b`) -/

example (c : ConstrainedDecodingCert) (hcert : checkNonDegradation c = true) :
    c.groundTruthInC = true ∧
    0 < (prodZ c.stepMasses).num ∧
    RatPair.le c.pStar (RatPair.div c.pStar (prodZ c.stepMasses)) :=
  tc4a_non_degradation_2610_35328 c hcert

example (c : ConstrainedDecodingCert) (hcert : checkNonDegradation c = true)
    (hstrict : c.stepMasses.any (fun z => decide (z.num < z.den)) = true) :
    RatPair.lt c.pStar (RatPair.div c.pStar (prodZ c.stepMasses)) :=
  tc4a_strict_improvement_2610_35328 c hcert hstrict

example (c : ConstrainedDecodingCert) (z : RatPair)
    (hmem : z ∈ c.stepMasses) (hzero : z.num = 0) :
    checkNonDegradation c = false :=
  bug4a_deadend_zero_mass_rejected c z hmem hzero

example (pStar : RatPair) (zs : List RatPair) :
    checkNonDegradation ⟨false, pStar, zs⟩ = false :=
  tc4a_excluded_ground_truth_rejected pStar zs

example (p1 p2 zTrue : RatPair) :
    RatPair.eqv
      (RatPair.div (RatPair.div p1 zTrue) (RatPair.div p2 zTrue))
      (RatPair.div p1 p2) :=
  tc4b_gad_exact_odds_preservation p1 p2 zTrue

example :
    let branchA : RatPair := ⟨1, 10⟩
    let branchB : RatPair := ⟨5, 10⟩
    let pLocal : RatPair := ⟨1, 2⟩
    let pGAD : RatPair := gadExactBranchA branchA branchB
    RatPair.eqv pGAD ⟨1, 6⟩ ∧
    RatPair.eqv pLocal (RatPair.mul ⟨3, 1⟩ pGAD) ∧
    checkGADCert ⟨branchA, branchB, pLocal⟩ = false ∧
    checkGADCert ⟨branchA, branchB, ⟨1, 6⟩⟩ = true :=
  bug4b_local_mask_3x_bias_witness

/-! ## Theorem Family TC5 & DRed: Disjoint Symbolic-NFA Counting, FPRAS & Incremental Invalidation -/

example (g1 g2 : GuardInterval) (hdisj : g1.disjoint g2 = true) :
    g1.card + g2.card - g1.overlapCard g2 = g1.card + g2.card :=
  tc5_disjoint_pair_exact_sum g1 g2 hdisj

example (exactCount estCount epsNum epsDen : Nat)
    (h : checkFPRASEnvelope exactCount estCount epsNum epsDen = true) :
    (epsDen - epsNum) * exactCount ≤ epsDen * estCount ∧
    epsDen * estCount ≤ (epsDen + epsNum) * exactCount ∧
    estCount ≤ 2 * exactCount :=
  tc5_fpras_envelope_sound exactCount estCount epsNum epsDen h

example :
    let g1 : GuardInterval := ⟨0, 9⟩
    let g2 : GuardInterval := ⟨6, 15⟩
    g1.disjoint g2 = false ∧
    g1.overlapCard g2 = 4 ∧
    g1.card + g2.card = 20 ∧
    g1.card + g2.card - g1.overlapCard g2 = 16 ∧
    allPairwiseDisjoint [g1, g2] = false :=
  bug5_overlapping_guards_double_count

example (entryEpoch liveEpoch : Nat) (deps dirtyRules : List Nat) (r : Nat)
    (hne : entryEpoch ≠ liveEpoch)
    (hdep : r ∈ deps) (hdirty : r ∈ dirtyRules) :
    checkDRedReuse entryEpoch liveEpoch deps dirtyRules = false :=
  dred_dirty_dep_forces_invalidation entryEpoch liveEpoch deps dirtyRules r hne hdep hdirty

example (entryEpoch liveEpoch : Nat) (deps dirtyRules : List Nat)
    (hdisj : ∀ r ∈ deps, r ∉ dirtyRules) :
    checkDRedReuse entryEpoch liveEpoch deps dirtyRules = true :=
  dred_disjoint_dep_allows_reuse entryEpoch liveEpoch deps dirtyRules hdisj

/-! ## Unified Zero-TCB Certificate Checker Soundness & Non-Vacuity Inhabitation -/

example (dict : BPEDict) (rm : RadiusCertMode)
    (h : checkRadiusMode dict rm = true) :
    RadiusSafe dict rm :=
  checkRadiusMode_sound dict rm h

example (cert : TokenCert) (h : checkTokenCert cert = true) :
    SafeTokenizerProtocol cert :=
  checkTokenCert_sound cert h

example : SafeTokenizerProtocol finiteRadiusCertWitness :=
  finiteRadiusCertWitness_safe

example : SafeTokenizerProtocol infiniteSelfPairCertWitness :=
  infiniteSelfPairCertWitness_safe

/-! ## Strict Exact Axiom Pinning (`⊆ {propext, Quot.sound}`, `0 Classical.choice`, `0 sorryAx`) -/

/-- info: 'TokenCert.bpeEncode_flatten' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TokenCert.bpeEncode_flatten

/-- info: 'TokenCert.isCanonicalTiling_unique' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TokenCert.isCanonicalTiling_unique

/-- info: 'TokenCert.tc1a_selfPair_disjoint_boundaries' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TokenCert.tc1a_selfPair_disjoint_boundaries

/-- info: 'TokenCert.tc1a_refutes_fixed_lookbehind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TokenCert.tc1a_refutes_fixed_lookbehind

/-- info: 'TokenCert.tc2a_productDAG_bounds_origin_radius' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TokenCert.tc2a_productDAG_bounds_origin_radius

/-- info: 'TokenCert.bug2_cycle_refutes_dagRank' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TokenCert.bug2_cycle_refutes_dagRank

/-- info: 'TokenCert.cycleWitness_refutes_finite_radius' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TokenCert.cycleWitness_refutes_finite_radius

/-- info: 'TokenCert.tc2b_dense_streaming_cut_window' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TokenCert.tc2b_dense_streaming_cut_window

/-- info: 'TokenCert.tc2b_underwidth_no_guaranteed_cut' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TokenCert.tc2b_underwidth_no_guaranteed_cut

/-- info: 'TokenCert.tc3a_certified_cut_splice_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TokenCert.tc3a_certified_cut_splice_eq

/-- info: 'TokenCert.tc3b_subsequential_streaming_commit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TokenCert.tc3b_subsequential_streaming_commit

/-- info: 'TokenCert.barrier_symbol_certifies_cut' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TokenCert.barrier_symbol_certifies_cut

/-- info: 'TokenCert.bug3_uncertified_splice_desync' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TokenCert.bug3_uncertified_splice_desync

/-- info: 'TokenCert.tc4a_non_degradation_2610_35328' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TokenCert.tc4a_non_degradation_2610_35328

/-- info: 'TokenCert.tc4a_strict_improvement_2610_35328' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TokenCert.tc4a_strict_improvement_2610_35328

/-- info: 'TokenCert.bug4a_deadend_zero_mass_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TokenCert.bug4a_deadend_zero_mass_rejected

/-- info: 'TokenCert.tc4a_excluded_ground_truth_rejected' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TokenCert.tc4a_excluded_ground_truth_rejected

/-- info: 'TokenCert.tc4b_gad_exact_odds_preservation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TokenCert.tc4b_gad_exact_odds_preservation

/-- info: 'TokenCert.bug4b_local_mask_3x_bias_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TokenCert.bug4b_local_mask_3x_bias_witness

/-- info: 'TokenCert.tc5_disjoint_pair_exact_sum' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TokenCert.tc5_disjoint_pair_exact_sum

/-- info: 'TokenCert.tc5_fpras_envelope_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TokenCert.tc5_fpras_envelope_sound

/-- info: 'TokenCert.bug5_overlapping_guards_double_count' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TokenCert.bug5_overlapping_guards_double_count

/-- info: 'TokenCert.dred_dirty_dep_forces_invalidation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TokenCert.dred_dirty_dep_forces_invalidation

/-- info: 'TokenCert.dred_disjoint_dep_allows_reuse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TokenCert.dred_disjoint_dep_allows_reuse

/-- info: 'TokenCert.checkRadiusMode_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TokenCert.checkRadiusMode_sound

/-- info: 'TokenCert.checkTokenCert_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TokenCert.checkTokenCert_sound

/-- info: 'TokenCert.finiteRadiusCertWitness_safe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TokenCert.finiteRadiusCertWitness_safe

/-- info: 'TokenCert.infiniteSelfPairCertWitness_safe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TokenCert.infiniteSelfPairCertWitness_safe

end TokenCert.Challenge
