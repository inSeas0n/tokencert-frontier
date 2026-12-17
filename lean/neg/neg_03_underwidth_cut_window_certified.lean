-- NEG-03: Under-width cut window W = 3 < R_L + R_R + 1 = 4 MUST fail kernel elaboration.
import TokenCert

open TokenCert

theorem neg_03_underwidth_cut_window_certified :
    checkCutWindow 2 1 0 3 = true := by
  rfl
