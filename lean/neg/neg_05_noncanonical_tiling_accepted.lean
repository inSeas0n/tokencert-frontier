-- NEG-05: Non-canonical tiling skipping earlier merge priority MUST fail kernel elaboration.
import TokenCert

open TokenCert

theorem neg_05_noncanonical_tiling_accepted :
    isCanonicalTiling [⟨[97], [98]⟩] [97, 98] [[97], [98]] = true := by
  rfl
