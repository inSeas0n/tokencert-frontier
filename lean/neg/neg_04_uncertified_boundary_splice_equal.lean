-- NEG-04 (BUG3): Uncertified boundary splice across mergeable pair ('a','b') MUST fail kernel elaboration.
import TokenCert

open TokenCert

theorem neg_04_uncertified_boundary_splice_equal :
    let dict : BPEDict := [⟨[97], [98]⟩]
    bpeEncode dict ([97] ++ [98]) = bpeEncode dict [97] ++ bpeEncode dict [98] := by
  rfl
