/-
  TokenCert.StreamingCutSplicing
  Constructive Pure-Init Lean 4.37.0 formalization (0 Mathlib, 0 sorryAx,
  0 native_decide, 0 Classical.choice) of safe subsequential streaming emission,
  Certified Cut-Point Splicing Equivalence (`bpeEncode (x ++ y) = bpeEncode x ++ bpeEncode y`,
  TC3a), barrier-symbol sufficiency, and uncertified chunk-splice desync witness (BUG3).
-/
import TokenCert.BPECanonicalAndSelfPair

namespace TokenCert

/-- Check whether `xs` and `ys` cannot trigger rule `r` across their shared boundary. -/
def boundarySafeForRule (r : MergeRule) (xs ys : List Tok) : Bool :=
  match xs.getLast? with
  | none => true
  | some lx =>
      match ys.head? with
      | none => true
      | some hy => !(tokEq lx r.left && tokEq hy r.right)

/-- Stagewise executable cut-boundary safety checker across all rules in `dict`. -/
def stagewiseCutSafe : BPEDict → List Tok → List Tok → Bool
  | [], _, _ => true
  | r :: rs, xs, ys =>
      boundarySafeForRule r xs ys &&
      stagewiseCutSafe rs (applyRule r xs) (applyRule r ys)

/-- Certified cut-point predicate for concatenating strings `x` and `y` under `dict`. -/
def isCertifiedCut (dict : BPEDict) (x y : List Sym) : Bool :=
  stagewiseCutSafe dict (initTokens x) (initTokens y)

/-- Constructive symbol membership check (`0` axioms). -/
def symInTok (c : Sym) (t : Tok) : Bool :=
  t.any (fun x => decide (x = c))

/-- Check whether base symbol `c` is a dictionary barrier (absent from every merge rule). -/
def isBarrierSym (dict : BPEDict) (c : Sym) : Bool :=
  dict.all (fun r => !symInTok c r.left && !symInTok c r.right)

/-! ### Single-Stage Boundary-Safe Distribution Lemma -/

private theorem getLast?_cons_cons (x y : Tok) (rest : List Tok) :
    (x :: y :: rest).getLast? = (y :: rest).getLast? := rfl

private theorem applyRuleAux_append_of_boundarySafe (r : MergeRule) :
    ∀ (rest : List Tok) (prev : Tok) (ys : List Tok),
      boundarySafeForRule r (prev :: rest) ys = true →
      applyRuleAux r prev (rest ++ ys) = applyRuleAux r prev rest ++ applyRule r ys
  | [], prev, ys, hsafe => by
      cases ys with
      | nil => rfl
      | cons y ys' =>
          simp only [List.nil_append]
          unfold applyRuleAux applyRule
          unfold boundarySafeForRule at hsafe
          simp only [List.getLast?_singleton, List.head?_cons] at hsafe
          cases hpair : (tokEq prev r.left && tokEq y r.right) with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, List.singleton_append]
          | true =>
              rw [hpair] at hsafe
              cases hsafe
  | x2 :: rest', prev, ys, hsafe => by
      simp only [List.cons_append]
      unfold applyRuleAux
      cases (tokEq prev r.left && tokEq x2 r.right) with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append]
          have hsafe' : boundarySafeForRule r (x2 :: rest') ys = true := by
            unfold boundarySafeForRule at hsafe ⊢
            rw [getLast?_cons_cons] at hsafe
            exact hsafe
          exact congrArg (List.cons prev)
            (applyRuleAux_append_of_boundarySafe r rest' x2 ys hsafe')
      | true =>
          simp only [↓reduceIte, List.cons_append]
          cases rest' with
          | nil =>
              cases ys with
              | nil => rfl
              | cons y ys' => rfl
          | cons x3 rest'' =>
              simp only [List.cons_append]
              have hsafe' : boundarySafeForRule r (x3 :: rest'') ys = true := by
                unfold boundarySafeForRule at hsafe ⊢
                have hl : (prev :: x2 :: x3 :: rest'').getLast? = (x3 :: rest'').getLast? := rfl
                rw [hl] at hsafe
                exact hsafe
              exact congrArg (List.cons (prev ++ x2))
                (applyRuleAux_append_of_boundarySafe r rest'' x3 ys hsafe')

/--
  Core single-stage cut lemma: if `boundarySafeForRule r xs ys = true`, then
  applying rule `r` to `xs ++ ys` distributes identically across `xs` and `ys`.
-/
theorem applyRule_append_of_boundarySafe (r : MergeRule) (xs ys : List Tok)
    (hsafe : boundarySafeForRule r xs ys = true) :
    applyRule r (xs ++ ys) = applyRule r xs ++ applyRule r ys := by
  cases xs with
  | nil => rfl
  | cons x rest => exact applyRuleAux_append_of_boundarySafe r rest x ys hsafe

theorem applyRules_append_of_stagewiseCutSafe (dict : BPEDict) (xs ys : List Tok)
    (hsafe : stagewiseCutSafe dict xs ys = true) :
    applyRules dict (xs ++ ys) = applyRules dict xs ++ applyRules dict ys := by
  induction dict generalizing xs ys with
  | nil => rfl
  | cons r rs ih =>
      unfold stagewiseCutSafe at hsafe
      simp only [Bool.and_eq_true] at hsafe
      rcases hsafe with ⟨hbd, hrest⟩
      simp only [applyRules]
      rw [applyRule_append_of_boundarySafe r xs ys hbd]
      exact ih (applyRule r xs) (applyRule r ys) hrest

theorem initTokens_append (x y : List Sym) :
    initTokens (x ++ y) = initTokens x ++ initTokens y := by
  induction x with
  | nil => rfl
  | cons c rest ih =>
      simp only [List.cons_append, initTokens, ih]

/-! ### TC3a: Certified Cut-Point Splicing Equivalence -/

/--
  TC3a (Certified Cut-Point Splicing Equivalence):
  Whenever `isCertifiedCut dict x y = true`, BPE encoding distributes bit-for-bit
  across the splice boundary: `bpeEncode dict (x ++ y) = bpeEncode dict x ++ bpeEncode dict y`.
-/
theorem tc3a_certified_cut_splice_eq (dict : BPEDict) (x y : List Sym)
    (hcut : isCertifiedCut dict x y = true) :
    bpeEncode dict (x ++ y) = bpeEncode dict x ++ bpeEncode dict y := by
  unfold bpeEncode
  rw [initTokens_append]
  exact applyRules_append_of_stagewiseCutSafe dict (initTokens x) (initTokens y) hcut

/--
  Safe Subsequential Streaming Emission (Multi-Chunk Commit):
  If a streaming prefix `pfx` is cut-certified against `chunk ++ sfx` AND `chunk` is
  cut-certified against `sfx`, emitting `bpeEncode dict pfx` immediately is bit-exact
  with full-stream tokenization.
-/
theorem tc3b_subsequential_streaming_commit (dict : BPEDict) (pfx chunk sfx : List Sym)
    (h1 : isCertifiedCut dict pfx (chunk ++ sfx) = true)
    (h2 : isCertifiedCut dict chunk sfx = true) :
    bpeEncode dict (pfx ++ chunk ++ sfx) =
      bpeEncode dict pfx ++ bpeEncode dict chunk ++ bpeEncode dict sfx := by
  rw [List.append_assoc]
  rw [tc3a_certified_cut_splice_eq dict pfx (chunk ++ sfx) h1]
  rw [tc3a_certified_cut_splice_eq dict chunk sfx h2]
  rw [List.append_assoc]

/-! ### Barrier-Symbol Sufficiency (Static Cut Certification) -/

private theorem singleton_ne_of_not_symInTok (c : Sym) (t : Tok) (h : symInTok c t = false) :
    tokEq [c] t = false := by
  cases hb : tokEq [c] t with
  | false => rfl
  | true =>
      have heq : [c] = t := (tokEq_true_iff [c] t).mp hb
      rw [← heq] at h
      unfold symInTok at h
      simp only [List.any_cons, List.any_nil, Bool.or_false] at h
      exact False.elim (Bool.noConfusion h)

private theorem applyRule_preserves_head_barrier (r : MergeRule) (c : Sym) (ys : List Tok)
    (hnoL : symInTok c r.left = false)
    (hhead : ys.head? = some [c]) :
    (applyRule r ys).head? = some [c] := by
  cases ys with
  | nil => cases hhead
  | cons y rest =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      cases rest with
      | nil => rfl
      | cons z zs =>
          rw [applyRule_cons_cons, singleton_ne_of_not_symInTok c r.left hnoL]
          rfl

theorem stagewiseCutSafe_of_head_barrier (dict : BPEDict) (c : Sym) (xs ys : List Tok)
    (hbar : isBarrierSym dict c = true)
    (hhead : ys.head? = some [c]) :
    stagewiseCutSafe dict xs ys = true := by
  induction dict generalizing xs ys with
  | nil => rfl
  | cons r rs ih =>
      unfold isBarrierSym at hbar
      simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hbar
      rcases hbar with ⟨⟨hnoL, hnoR⟩, hrest⟩
      unfold stagewiseCutSafe
      simp only [Bool.and_eq_true]
      constructor
      · unfold boundarySafeForRule
        cases xs.getLast? with
        | none => rfl
        | some _ =>
            rw [hhead]
            dsimp only
            rw [singleton_ne_of_not_symInTok c r.right hnoR, Bool.and_false]
            rfl
      · exact ih (applyRule r xs) (applyRule r ys) hrest
          (applyRule_preserves_head_barrier r c ys hnoL hhead)

/-- Any symbol `c` absent from all dictionary merge rules acts as a universal streaming cut barrier. -/
theorem barrier_symbol_certifies_cut (dict : BPEDict) (c : Sym) (x tail : List Sym)
    (hbar : isBarrierSym dict c = true) :
    isCertifiedCut dict x (c :: tail) = true := by
  unfold isCertifiedCut
  exact stagewiseCutSafe_of_head_barrier dict c (initTokens x) (initTokens (c :: tail)) hbar rfl

/-! ### BUG3: Uncertified Chunk-Splice Desync Witness -/

/--
  BUG3 Witness: Under rule `("a", "b") -> "ab"` (`97 = 'a'`, `98 = 'b'`),
  splitting `"ab"` between `"a"` and `"b"` fails cut certification and causes a
  token-count desync (`1` full token vs `2` spliced tokens).
-/
theorem bug3_uncertified_splice_desync :
    let dict : BPEDict := [⟨[97], [98]⟩]
    isCertifiedCut dict [97] [98] = false ∧
    bpeEncode dict ([97] ++ [98]) ≠ bpeEncode dict [97] ++ bpeEncode dict [98] := by
  refine ⟨rfl, ?_⟩
  intro h
  cases h

end TokenCert
