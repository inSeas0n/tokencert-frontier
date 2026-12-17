-- NEG-01 (BUG1): Self-pair dictionary claimed finite radius MUST fail kernel elaboration.
import TokenCert

open TokenCert

theorem neg_01_selfpair_claimed_finite_radius :
    checkTokenCert { finiteRadiusCertWitness with dict := [⟨[97], [97]⟩] } = true := by
  rfl
