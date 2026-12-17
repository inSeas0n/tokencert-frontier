-- NEG-02 (BUG2): Product-automaton cycle claimed acyclic rank MUST fail kernel elaboration.
import TokenCert

open TokenCert

theorem neg_02_product_cycle_ranked_acyclic :
    checkProductDAGRank ⟨2, [⟨0, 1⟩, ⟨1, 0⟩]⟩ [0, 1] 2 = true := by
  rfl
