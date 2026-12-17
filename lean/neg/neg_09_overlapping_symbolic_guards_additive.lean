-- NEG-09 (BUG5): Overlapping symbolic guards [0,9] & [6,15] claimed additive MUST fail kernel elaboration.
import TokenCert

open TokenCert

theorem neg_09_overlapping_symbolic_guards_additive :
    checkSymGuardCert ⟨[⟨0, 9⟩, ⟨6, 15⟩], 20, 20, 1, 10⟩ = true := by
  rfl
