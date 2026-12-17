-- NEG-08 (ATK-09): Constraint excluding ground truth (Y* not in Y_C) MUST fail kernel elaboration.
import TokenCert

open TokenCert

theorem neg_08_constraint_excludes_ground_truth :
    checkNonDegradation ⟨false, ⟨1, 4⟩, [⟨3, 4⟩]⟩ = true := by
  rfl
