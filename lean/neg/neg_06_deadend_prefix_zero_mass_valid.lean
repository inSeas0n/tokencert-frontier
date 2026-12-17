-- NEG-06 (BUG4a): Dead-end prefix with Z_next = 0 claimed valid MUST fail kernel elaboration.
import TokenCert

open TokenCert

theorem neg_06_deadend_prefix_zero_mass_valid :
    checkNonDegradation ⟨true, ⟨1, 4⟩, [⟨1, 2⟩, ⟨0, 1⟩]⟩ = true := by
  rfl
