/-
  TokenCert.CertificateCheckerAndSoundness
  Unified constructive decidable certificate checker `checkTokenCert : TokenCert → Bool`
  (0 Classical.choice, 0 Mathlib, 0 sorryAx, 0 native_decide), master soundness theorem,
  concrete non-vacuity inhabitation witnesses (both finite-radius DAG and infinite-radius
  self-pair dictionaries), and executable golden-vector evaluation helpers.
-/
import TokenCert.BPECanonicalAndSelfPair
import TokenCert.ProductAutomatonRadiusAndCuts
import TokenCert.StreamingCutSplicing
import TokenCert.ConstrainedDecodingGADAndSymbolicCount

namespace TokenCert

/-- Radius classification mode carried by a `TokenCert`. -/
inductive RadiusCertMode where
  | finiteDAG
      (rL rR windowA windowB : Nat)
      (pa : ProductAutomaton)
      (ranks : List Nat)
  | infiniteSelfPair (selfTok : Tok)
  | infiniteCycle (pa : ProductAutomaton) (cw : CycleWitness)
  deriving Repr, BEq, DecidableEq

/-- Unified proof-carrying certificate covering BPE radius, cut splicing, GAD, symbolic counting, and DRed freshness. -/
structure TokenCert where
  dict : BPEDict
  radiusMode : RadiusCertMode
  spliceLeft : List Sym
  spliceRight : List Sym
  cdCert : ConstrainedDecodingCert
  gadCert : GADCert
  symCert : SymGuardCert
  dredEntryEpoch : Nat
  dredLiveEpoch : Nat
  dredDeps : List Nat
  dredDirty : List Nat
  deriving Repr, BEq, DecidableEq

/-- Decidable checker for the radius component of a `TokenCert`. -/
def checkRadiusMode (dict : BPEDict) : RadiusCertMode → Bool
  | .finiteDAG rL rR windowA windowB pa ranks =>
      !hasSelfPairRule dict &&
      checkProductDAGRank pa ranks rL &&
      checkCutWindow rL rR windowA windowB
  | .infiniteSelfPair selfTok =>
      !selfTok.isEmpty && dict.any (fun r => decide (r = selfPairRule selfTok))
  | .infiniteCycle pa cw =>
      checkCycleWitness pa cw

/-- Unified constructive zero-TCB certificate checker (`0 Classical.choice`). -/
def checkTokenCert (cert : TokenCert) : Bool :=
  checkRadiusMode cert.dict cert.radiusMode &&
  isCertifiedCut cert.dict cert.spliceLeft cert.spliceRight &&
  checkNonDegradation cert.cdCert &&
  checkGADCert cert.gadCert &&
  checkSymGuardCert cert.symCert &&
  checkDRedReuse cert.dredEntryEpoch cert.dredLiveEpoch cert.dredDeps cert.dredDirty

/-- Semantic radius invariant established by `checkRadiusMode`. -/
def RadiusSafe (dict : BPEDict) : RadiusCertMode → Prop
  | .finiteDAG rL rR windowA windowB pa _ =>
      hasSelfPairRule dict = false ∧
      (∀ u v steps, ValidPath pa u v steps → steps ≤ rL) ∧
      (∃ cut : Nat, windowA ≤ cut ∧ cut < windowB ∧ windowA + rL ≤ cut ∧ rR + 1 ≤ windowB - cut)
  | .infiniteSelfPair selfTok =>
      selfTok ≠ [] ∧ selfPairRule selfTok ∈ dict
  | .infiniteCycle pa _ =>
      ∀ ranks radius, checkProductDAGRank pa ranks radius = false

/-- Master semantic safety specification across all five TokenCert guarantees (`TC1`–`TC5` + `DRed`). -/
def SafeTokenizerProtocol (cert : TokenCert) : Prop :=
  RadiusSafe cert.dict cert.radiusMode ∧
  (bpeEncode cert.dict (cert.spliceLeft ++ cert.spliceRight) =
    bpeEncode cert.dict cert.spliceLeft ++ bpeEncode cert.dict cert.spliceRight) ∧
  (cert.cdCert.groundTruthInC = true ∧
    0 < (prodZ cert.cdCert.stepMasses).num ∧
    RatPair.le cert.cdCert.pStar (RatPair.div cert.cdCert.pStar (prodZ cert.cdCert.stepMasses))) ∧
  (0 < (RatPair.add cert.gadCert.branchAValid cert.gadCert.branchBValid).num ∧
    RatPair.eqv cert.gadCert.claimedBranchA
      (gadExactBranchA cert.gadCert.branchAValid cert.gadCert.branchBValid)) ∧
  (allPairwiseDisjoint cert.symCert.guards = true ∧
    cert.symCert.claimedTotal = sumGuardCards cert.symCert.guards ∧
    cert.symCert.fprasEst ≤ 2 * cert.symCert.claimedTotal) ∧
  (cert.dredEntryEpoch = cert.dredLiveEpoch ∨
    ∀ r ∈ cert.dredDeps, r ∉ cert.dredDirty)

theorem checkRadiusMode_sound (dict : BPEDict) (rm : RadiusCertMode)
    (h : checkRadiusMode dict rm = true) : RadiusSafe dict rm := by
  cases rm with
  | finiteDAG rL rR windowA windowB pa ranks =>
      unfold checkRadiusMode at h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      rcases h with ⟨⟨hNoSelf, hDag⟩, hWin⟩
      refine ⟨hNoSelf, ?_, tc2b_dense_streaming_cut_window rL rR windowA windowB hWin⟩
      intro u v steps hp
      exact tc2a_productDAG_bounds_origin_radius pa ranks rL hDag hp
  | infiniteSelfPair selfTok =>
      unfold checkRadiusMode at h
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true,
        decide_eq_true_eq] at h
      rcases h with ⟨hNonEmpty, ⟨r, hr, heq⟩⟩
      subst heq
      refine ⟨?_, hr⟩
      intro hNil
      rw [hNil] at hNonEmpty
      simp at hNonEmpty
  | infiniteCycle pa cw =>
      unfold checkRadiusMode at h
      intro ranks radius
      exact cycleWitness_refutes_finite_radius pa cw h ranks radius

private theorem checkDRedReuse_sound (eLive eEntry : Nat) (deps dirty : List Nat)
    (h : checkDRedReuse eEntry eLive deps dirty = true) :
    eEntry = eLive ∨ ∀ r ∈ deps, r ∉ dirty := by
  unfold checkDRedReuse listHasOverlap at h
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  rcases h with heq | hno
  · exact Or.inl heq
  · right
    intro r hr hmem
    have htrue : deps.any (fun x => dirty.any (fun y => decide (x = y))) = true := by
      rw [List.any_eq_true]
      refine ⟨r, hr, ?_⟩
      rw [List.any_eq_true]
      exact ⟨r, hmem, decide_eq_true rfl⟩
    rw [htrue] at hno
    cases hno

/--
  Master Soundness Theorem (`checkTokenCert_sound`):
  If the zero-TCB constructive checker `checkTokenCert cert` returns `true`, then
  ALL five formal safety properties (`RadiusSafe`, `TC3a` exact splice equivalence,
  `TC4a` constrained-decoding non-degradation, `TC4b` exact GAD conditional alignment,
  `TC5` disjoint-guard symbolic counting + FPRAS envelope, and `DRed` freshness)
  hold simultaneously.
-/
theorem checkTokenCert_sound (cert : TokenCert)
    (h : checkTokenCert cert = true) : SafeTokenizerProtocol cert := by
  unfold checkTokenCert at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨hRad, hCut⟩, hCD⟩, hGAD⟩, hSym⟩, hDRed⟩
  refine ⟨checkRadiusMode_sound cert.dict cert.radiusMode hRad,
          tc3a_certified_cut_splice_eq cert.dict cert.spliceLeft cert.spliceRight hCut,
          tc4a_non_degradation_2610_35328 cert.cdCert hCD,
          tc4b_gadCert_sound cert.gadCert hGAD,
          ?_,
          checkDRedReuse_sound cert.dredLiveEpoch cert.dredEntryEpoch cert.dredDeps cert.dredDirty hDRed⟩
  unfold checkSymGuardCert at hSym
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hSym
  rcases hSym with ⟨⟨⟨_, hDisj⟩, hTot⟩, hEnv⟩
  have hFpras := tc5_fpras_envelope_sound cert.symCert.claimedTotal cert.symCert.fprasEst
    cert.symCert.epsNum cert.symCert.epsDen hEnv
  exact ⟨hDisj, hTot, hFpras.2.2⟩

/-! ### Concrete Non-Vacuity Inhabitation Witnesses (Finite-Radius DAG & Infinite Self-Pair) -/

/-- Non-vacuity Witness 1: Finite-radius acyclic dictionary (`("a","b")->"ab"`, `R_L=2, R_R=1, W=4`). -/
def finiteRadiusCertWitness : TokenCert :=
  { dict := [⟨[97], [98]⟩]
    radiusMode := .finiteDAG 2 1 0 4
      ⟨3, [⟨0, 1⟩, ⟨1, 2⟩]⟩
      [0, 1, 2]
    spliceLeft := [97, 98, 10]       -- "ab\n" (newline barrier)
    spliceRight := [97, 98]          -- "ab"
    cdCert := ⟨true, ⟨1, 4⟩, [⟨3, 4⟩, ⟨1, 2⟩]⟩
    gadCert := ⟨⟨1, 10⟩, ⟨5, 10⟩, ⟨1, 6⟩⟩
    symCert := ⟨[⟨48, 57⟩, ⟨65, 90⟩], 36, 37, 1, 10⟩  -- '0'..'9' (10) + 'A'..'Z' (26) = 36
    dredEntryEpoch := 4
    dredLiveEpoch := 5
    dredDeps := [1, 2]
    dredDirty := [7, 9]
  }

/-- Non-vacuity Witness 2: Infinite-radius self-pair dictionary (`("a","a")->"aa"` like `cl100k`/`GPT-2`). -/
def infiniteSelfPairCertWitness : TokenCert :=
  { dict := [⟨[97], [97]⟩]
    radiusMode := .infiniteSelfPair [97]
    spliceLeft := [97, 97, 10]       -- "aa\n" (barrier-certified cut despite R_L = ∞!)
    spliceRight := [97, 97]          -- "aa"
    cdCert := ⟨true, ⟨1, 5⟩, [⟨4, 5⟩]⟩
    gadCert := ⟨⟨2, 10⟩, ⟨3, 10⟩, ⟨2, 5⟩⟩
    symCert := ⟨[⟨97, 122⟩], 26, 26, 1, 20⟩
    dredEntryEpoch := 12
    dredLiveEpoch := 12
    dredDeps := [0, 3]
    dredDirty := [0]
  }

theorem finiteRadiusCertWitness_valid : checkTokenCert finiteRadiusCertWitness = true := by
  rfl

theorem finiteRadiusCertWitness_safe : SafeTokenizerProtocol finiteRadiusCertWitness :=
  checkTokenCert_sound finiteRadiusCertWitness finiteRadiusCertWitness_valid

theorem infiniteSelfPairCertWitness_valid : checkTokenCert infiniteSelfPairCertWitness = true := by
  rfl

theorem infiniteSelfPairCertWitness_safe : SafeTokenizerProtocol infiniteSelfPairCertWitness :=
  checkTokenCert_sound infiniteSelfPairCertWitness infiniteSelfPairCertWitness_valid

/-! ### Non-Vacuity Witness 3: Infinite-Radius Non-Self-Pair Product Cycle -/

def infiniteCycleCertWitness : TokenCert :=
  { dict := [⟨[97], [98]⟩, ⟨[98], [97]⟩]
    radiusMode := .infiniteCycle ⟨2, [⟨0, 1⟩, ⟨1, 0⟩]⟩ ⟨[0, 1, 0]⟩
    spliceLeft := [97, 98, 10]
    spliceRight := [98, 97]
    cdCert := ⟨true, ⟨1, 2⟩, [⟨1, 2⟩]⟩
    gadCert := ⟨⟨3, 10⟩, ⟨7, 10⟩, ⟨3, 10⟩⟩
    symCert := ⟨[⟨32, 32⟩, ⟨48, 57⟩], 11, 11, 1, 10⟩
    dredEntryEpoch := 3
    dredLiveEpoch := 3
    dredDeps := [0, 1]
    dredDirty := []
  }

theorem infiniteCycleCertWitness_valid : checkTokenCert infiniteCycleCertWitness = true := by
  rfl

theorem infiniteCycleCertWitness_safe : SafeTokenizerProtocol infiniteCycleCertWitness :=
  checkTokenCert_sound infiniteCycleCertWitness infiniteCycleCertWitness_valid

end TokenCert
