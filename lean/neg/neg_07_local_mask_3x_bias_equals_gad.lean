-- NEG-07 (BUG4b): Local masking 3x bias (1/2 vs exact GAD 1/6) MUST fail kernel elaboration.
import TokenCert

open TokenCert

theorem neg_07_local_mask_3x_bias_equals_gad :
    checkGADCert ⟨⟨1, 10⟩, ⟨5, 10⟩, ⟨1, 2⟩⟩ = true := by
  rfl
