/-
  VerifyAxioms.lean
  Exhaustive #print axioms audit across every public theorem in the 5-module
  Pure-Init Lean 4.37.0 TokenCert tower (67 public theorems).
  Required: 0 sorryAx, 0 Lean.ofReduceBool, 0 Lean.trustCompiler, 0 Classical.choice, 0 custom axioms.
-/
import TokenCert

-- Module 1: BPECanonicalAndSelfPair (29)
#print axioms TokenCert.tokEq_true_iff
#print axioms TokenCert.tokEq_self
#print axioms TokenCert.applyRule_nil
#print axioms TokenCert.applyRule_singleton
#print axioms TokenCert.applyRule_cons_cons
#print axioms TokenCert.flattenTokens_append
#print axioms TokenCert.flattenTokens_initTokens
#print axioms TokenCert.applyRule_flatten
#print axioms TokenCert.applyRules_flatten
#print axioms TokenCert.bpeEncode_flatten
#print axioms TokenCert.applyRule_length_le
#print axioms TokenCert.applyRules_length_le
#print axioms TokenCert.initTokens_length
#print axioms TokenCert.bpeEncode_length_le
#print axioms TokenCert.applyRule_fixed_of_no_pair
#print axioms TokenCert.applyRule_elim_adjacent
#print axioms TokenCert.isCanonicalTiling_iff
#print axioms TokenCert.isCanonicalTiling_unique
#print axioms TokenCert.initTokens_replicate
#print axioms TokenCert.applyRule_selfPair_even
#print axioms TokenCert.applyRule_selfPair_odd
#print axioms TokenCert.internalBoundariesAux_repeatPair_parity
#print axioms TokenCert.internalBoundariesAux_repeatPair_snoc_parity
#print axioms TokenCert.plainEvenBoundaries_even
#print axioms TokenCert.internalBoundariesAux_gt
#print axioms TokenCert.shiftedPrependedBoundaries_odd
#print axioms TokenCert.tc1a_selfPair_disjoint_boundaries
#print axioms TokenCert.mem_internalBoundariesAux_repeatPair
#print axioms TokenCert.tc1a_refutes_fixed_lookbehind

-- Module 2: ProductAutomatonRadiusAndCuts (8)
#print axioms TokenCert.checkProductDAGRank_edge_strict
#print axioms TokenCert.validPath_rank_bound
#print axioms TokenCert.tc2a_productDAG_bounds_origin_radius
#print axioms TokenCert.bug2_cycle_refutes_dagRank
#print axioms TokenCert.consecutiveEdges_to_validPath
#print axioms TokenCert.cycleWitness_refutes_finite_radius
#print axioms TokenCert.tc2b_dense_streaming_cut_window
#print axioms TokenCert.tc2b_underwidth_no_guaranteed_cut

-- Module 3: StreamingCutSplicing (8)
#print axioms TokenCert.applyRule_append_of_boundarySafe
#print axioms TokenCert.applyRules_append_of_stagewiseCutSafe
#print axioms TokenCert.initTokens_append
#print axioms TokenCert.tc3a_certified_cut_splice_eq
#print axioms TokenCert.tc3b_subsequential_streaming_commit
#print axioms TokenCert.stagewiseCutSafe_of_head_barrier
#print axioms TokenCert.barrier_symbol_certifies_cut
#print axioms TokenCert.bug3_uncertified_splice_desync

-- Module 4: ConstrainedDecodingGADAndSymbolicCount (14)
#print axioms TokenCert.tc4a_non_degradation_2610_35328
#print axioms TokenCert.tc4a_strict_improvement_2610_35328
#print axioms TokenCert.bug4a_deadend_zero_mass_rejected
#print axioms TokenCert.tc4a_excluded_ground_truth_rejected
#print axioms TokenCert.tc4b_gad_exact_odds_preservation
#print axioms TokenCert.tc4b_gadCert_sound
#print axioms TokenCert.bug4b_local_mask_3x_bias_witness
#print axioms TokenCert.guard_disjoint_no_shared_symbol
#print axioms TokenCert.guard_disjoint_overlap_zero
#print axioms TokenCert.tc5_disjoint_pair_exact_sum
#print axioms TokenCert.tc5_fpras_envelope_sound
#print axioms TokenCert.bug5_overlapping_guards_double_count
#print axioms TokenCert.dred_dirty_dep_forces_invalidation
#print axioms TokenCert.dred_disjoint_dep_allows_reuse

-- Module 5: CertificateCheckerAndSoundness (8)
#print axioms TokenCert.checkRadiusMode_sound
#print axioms TokenCert.checkTokenCert_sound
#print axioms TokenCert.finiteRadiusCertWitness_valid
#print axioms TokenCert.finiteRadiusCertWitness_safe
#print axioms TokenCert.infiniteSelfPairCertWitness_valid
#print axioms TokenCert.infiniteSelfPairCertWitness_safe
#print axioms TokenCert.infiniteCycleCertWitness_valid
#print axioms TokenCert.infiniteCycleCertWitness_safe
