-- NEG-10 (ATK-11): Stale DRed mask after schema/rule edit MUST fail kernel elaboration.
import TokenCert

open TokenCert

theorem neg_10_stale_dred_mask_after_schema_edit :
    checkDRedReuse 4 5 [1, 7] [7, 9] = true := by
  rfl
