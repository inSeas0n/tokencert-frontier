/-
  TokenCert.BPECanonicalAndSelfPair
  Constructive Pure-Init Lean 4.37.0 formalization (0 Mathlib, 0 sorryAx,
  0 native_decide, 0 Classical.choice) of canonical stagewise Byte-Pair Encoding (BPE),
  span-concatenation preservation, merge-priority canonicality, and the
  Self-Pair Infinite Left-Ripple Theorem (TC1a closing BUG1, arXiv:2611.13061).
-/

namespace TokenCert

/-- Base symbol (byte or Unicode scalar ID). -/
abbrev Sym := Nat

/-- A BPE token is a sequence of base symbols. -/
abbrev Tok := List Sym

/-- A stagewise BPE merge rule merging adjacent `(left, right)` into `left ++ right`. -/
structure MergeRule where
  left : Tok
  right : Tok
  deriving Repr, BEq, DecidableEq

/-- Ordered stagewise BPE merge dictionary. -/
abbrev BPEDict := List MergeRule

/-- Constructive boolean equality on tokens (`0` axioms). -/
def tokEq (a b : Tok) : Bool :=
  decide (a = b)

/-- Structurally recursive helper for single-stage left-to-right greedy BPE merge pass. -/
def applyRuleAux (r : MergeRule) (prev : Tok) : List Tok → List Tok
  | [] => [prev]
  | y :: rest =>
      if tokEq prev r.left && tokEq y r.right then
        (prev ++ y) :: match rest with
          | [] => []
          | z :: zs => applyRuleAux r z zs
      else
        prev :: applyRuleAux r y rest

/-- Single-stage left-to-right greedy BPE merge pass (Berglund & van der Merwe / Nidhögg). -/
def applyRule (r : MergeRule) : List Tok → List Tok
  | [] => []
  | x :: rest => applyRuleAux r x rest

theorem applyRule_nil (r : MergeRule) : applyRule r [] = [] := rfl

theorem applyRule_singleton (r : MergeRule) (x : Tok) : applyRule r [x] = [x] := rfl

theorem applyRule_cons_cons (r : MergeRule) (x y : Tok) (rest : List Tok) :
    applyRule r (x :: y :: rest) =
      if tokEq x r.left && tokEq y r.right then
        (x ++ y) :: applyRule r rest
      else
        x :: applyRule r (y :: rest) := by
  cases rest <;> rfl

/-- Apply all ordered merge rules stage by stage. -/
def applyRules : BPEDict → List Tok → List Tok
  | [], ts => ts
  | r :: rs, ts => applyRules rs (applyRule r ts)

/-- Lift base symbols into singleton tokens. -/
def initTokens : List Sym → List Tok
  | [] => []
  | c :: rest => [c] :: initTokens rest

/-- Canonical stagewise BPE encoder. -/
def bpeEncode (dict : BPEDict) (s : List Sym) : List Tok :=
  applyRules dict (initTokens s)

/-- Flatten a token sequence back to base symbols. -/
def flattenTokens : List Tok → List Sym
  | [] => []
  | t :: ts => t ++ flattenTokens ts

/-- Non-overlapping structural helper checking adjacent pair `(u, v)`. -/
def hasAdjacentPairAux (u v prev : Tok) : List Tok → Bool
  | [] => false
  | y :: rest =>
      if tokEq prev u && tokEq y v then true else hasAdjacentPairAux u v y rest

/-- Check whether `(u, v)` appears as an adjacent pair in `ts`. -/
def hasAdjacentPair (u v : Tok) : List Tok → Bool
  | [] => false
  | x :: rest => hasAdjacentPairAux u v x rest

/-- Check whether any rule in `dict` still has an adjacent mergeable pair in `ts`. -/
def hasAnyMergeablePair (dict : BPEDict) (ts : List Tok) : Bool :=
  dict.any (fun r => hasAdjacentPair r.left r.right ts)

/-- Check whether a dictionary contains a non-empty self-pair rule `(t, t) -> tt`. -/
def hasSelfPairRule (dict : BPEDict) : Bool :=
  dict.any (fun r => tokEq r.left r.right && !r.left.isEmpty)

/-- Self-pair merge rule `(t, t) -> t ++ t`. -/
def selfPairRule (t : Tok) : MergeRule :=
  ⟨t, t⟩

/-- Repeat token `t` exactly `n` times. -/
def repeatTok (t : Tok) : Nat → List Tok
  | 0 => []
  | n + 1 => t :: repeatTok t n

/-- Non-overlapping structural helper for internal boundary offsets. -/
def internalBoundariesStep (acc : Nat) (prev : Tok) : List Tok → List Nat
  | [] => []
  | y :: rest =>
      let next := acc + prev.length
      next :: internalBoundariesStep next y rest

/-- Compute internal character boundary offsets of a tokenization (excluding `0` and total length). -/
def internalBoundariesAux (acc : Nat) : List Tok → List Nat
  | [] => []
  | t :: rest => internalBoundariesStep acc t rest

/-- Internal character boundary offsets of `ts`. -/
def internalBoundaries (ts : List Tok) : List Nat :=
  internalBoundariesAux 0 ts

/-- Check whether `ts` is the unique canonical BPE tiling of `s` under `dict`. -/
def isCanonicalTiling (dict : BPEDict) (s : List Sym) (ts : List Tok) : Bool :=
  decide (ts = bpeEncode dict s)

/-! ### Constructive Helpers -/

theorem tokEq_true_iff (a b : Tok) : tokEq a b = true ↔ a = b :=
  ⟨of_decide_eq_true, fun h => decide_eq_true h⟩

theorem tokEq_self (a : Tok) : tokEq a a = true :=
  decide_eq_true rfl

/-! ### Span-Concatenation Preservation & Length Monotonicity -/

theorem flattenTokens_append (xs ys : List Tok) :
    flattenTokens (xs ++ ys) = flattenTokens xs ++ flattenTokens ys := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.cons_append, flattenTokens, ih, List.append_assoc]

theorem flattenTokens_initTokens (s : List Sym) :
    flattenTokens (initTokens s) = s := by
  induction s with
  | nil => rfl
  | cons c rest ih =>
      simp only [initTokens, flattenTokens, List.singleton_append, ih]

private theorem applyRuleAux_flatten (r : MergeRule) :
    ∀ (rest : List Tok) (prev : Tok),
      flattenTokens (applyRuleAux r prev rest) = prev ++ flattenTokens rest
  | [], _ => rfl
  | y :: rest', prev => by
      unfold applyRuleAux
      cases (tokEq prev r.left && tokEq y r.right) with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, flattenTokens]
          rw [applyRuleAux_flatten r rest' y]
      | true =>
          simp only [↓reduceIte, flattenTokens, List.append_assoc]
          cases rest' with
          | nil => rfl
          | cons z zs =>
              rw [applyRuleAux_flatten r zs z]
              rfl

theorem applyRule_flatten (r : MergeRule) (ts : List Tok) :
    flattenTokens (applyRule r ts) = flattenTokens ts := by
  cases ts with
  | nil => rfl
  | cons x rest => exact applyRuleAux_flatten r rest x

theorem applyRules_flatten (dict : BPEDict) (ts : List Tok) :
    flattenTokens (applyRules dict ts) = flattenTokens ts := by
  induction dict generalizing ts with
  | nil => rfl
  | cons r rs ih =>
      simp only [applyRules]
      rw [ih (applyRule r ts), applyRule_flatten r ts]

theorem bpeEncode_flatten (dict : BPEDict) (s : List Sym) :
    flattenTokens (bpeEncode dict s) = s := by
  unfold bpeEncode
  rw [applyRules_flatten, flattenTokens_initTokens]

private theorem applyRuleAux_length_le (r : MergeRule) :
    ∀ (rest : List Tok) (prev : Tok),
      (applyRuleAux r prev rest).length ≤ rest.length + 1
  | [], _ => Nat.le_refl 1
  | y :: rest', prev => by
      unfold applyRuleAux
      cases (tokEq prev r.left && tokEq y r.right) with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
          exact Nat.succ_le_succ (applyRuleAux_length_le r rest' y)
      | true =>
          simp only [↓reduceIte, List.length_cons]
          cases rest' with
          | nil => exact Nat.le_succ 1
          | cons z zs =>
              simp only [List.length_cons]
              exact Nat.le_trans (Nat.succ_le_succ (applyRuleAux_length_le r zs z))
                (Nat.le_succ (zs.length + 2))

theorem applyRule_length_le (r : MergeRule) (ts : List Tok) :
    (applyRule r ts).length ≤ ts.length := by
  cases ts with
  | nil => exact Nat.le_refl 0
  | cons x rest => exact applyRuleAux_length_le r rest x

theorem applyRules_length_le (dict : BPEDict) (ts : List Tok) :
    (applyRules dict ts).length ≤ ts.length := by
  induction dict generalizing ts with
  | nil => exact Nat.le_refl ts.length
  | cons r rs ih =>
      simp only [applyRules]
      exact Nat.le_trans (ih (applyRule r ts)) (applyRule_length_le r ts)

theorem initTokens_length (s : List Sym) : (initTokens s).length = s.length := by
  induction s with
  | nil => rfl
  | cons _ _ ih => simp only [initTokens, List.length_cons, ih]

theorem bpeEncode_length_le (dict : BPEDict) (s : List Sym) :
    (bpeEncode dict s).length ≤ s.length := by
  unfold bpeEncode
  have h := applyRules_length_le dict (initTokens s)
  rw [initTokens_length] at h
  exact h

/-! ### Merge-Priority Canonicality & Fixed-Point Lemmas -/

private theorem applyRuleAux_fixed_of_no_pair (r : MergeRule) :
    ∀ (rest : List Tok) (prev : Tok),
      hasAdjacentPairAux r.left r.right prev rest = false →
      applyRuleAux r prev rest = prev :: rest
  | [], _, _ => rfl
  | y :: rest', prev, h => by
      unfold applyRuleAux
      unfold hasAdjacentPairAux at h
      cases hxy : (tokEq prev r.left && tokEq y r.right) with
      | false =>
          rw [hxy] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
          rw [applyRuleAux_fixed_of_no_pair r rest' y h]
      | true =>
          rw [hxy] at h
          simp only [↓reduceIte] at h
          cases h

theorem applyRule_fixed_of_no_pair (r : MergeRule) (ts : List Tok)
    (h : hasAdjacentPair r.left r.right ts = false) :
    applyRule r ts = ts := by
  cases ts with
  | nil => rfl
  | cons x rest => exact applyRuleAux_fixed_of_no_pair r rest x h

private theorem append_ne_left {u v : Tok} (hv : v ≠ []) : u ++ v ≠ u := by
  intro heq
  have hlen := congrArg List.length heq
  rw [List.length_append] at hlen
  cases v with
  | nil => exact hv rfl
  | cons _ tail =>
      simp only [List.length_cons] at hlen
      have hgt : u.length < u.length + (tail.length + 1) :=
        Nat.lt_add_of_pos_right (Nat.succ_pos tail.length)
      rw [hlen] at hgt
      exact Nat.lt_irrefl u.length hgt

private theorem append_ne_right {u v : Tok} (hu : u ≠ []) : u ++ v ≠ v := by
  intro heq
  have hlen := congrArg List.length heq
  rw [List.length_append] at hlen
  cases u with
  | nil => exact hu rfl
  | cons _ tail =>
      simp only [List.length_cons] at hlen
      have hgt : v.length < (tail.length + 1) + v.length :=
        Nat.lt_add_of_pos_left (Nat.succ_pos tail.length)
      rw [hlen] at hgt
      exact Nat.lt_irrefl v.length hgt

private theorem tokEq_false_of_ne {a b : Tok} (h : a ≠ b) : tokEq a b = false := by
  unfold tokEq
  exact decide_eq_false h

private theorem applyRuleAux_head_cases (r : MergeRule) (prev : Tok) (rest : List Tok) :
    (∃ t rest', applyRuleAux r prev rest = t :: rest' ∧
      (t = prev ∨ ∃ y, t = prev ++ y ∧ prev = r.left ∧ y = r.right)) := by
  cases rest with
  | nil => exact ⟨prev, [], rfl, Or.inl rfl⟩
  | cons y ys =>
      unfold applyRuleAux
      cases hxy : (tokEq prev r.left && tokEq y r.right) with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨prev, applyRuleAux r y ys, rfl, Or.inl rfl⟩
      | true =>
          simp only [↓reduceIte]
          cases h1 : tokEq prev r.left with
          | false => rw [h1] at hxy; cases hxy
          | true =>
              cases h2 : tokEq y r.right with
              | false => rw [h1, h2] at hxy; cases hxy
              | true =>
                  exact ⟨prev ++ y, _, rfl,
                    Or.inr ⟨y, rfl, (tokEq_true_iff _ _).mp h1, (tokEq_true_iff _ _).mp h2⟩⟩

private theorem applyRuleAux_elim_adjacent (r : MergeRule) (hl : r.left ≠ []) (hr : r.right ≠ []) :
    ∀ (rest : List Tok) (prev : Tok),
      hasAdjacentPair r.left r.right (applyRuleAux r prev rest) = false
  | [], _ => rfl
  | y :: rest', prev => by
      unfold applyRuleAux
      cases hxy : (tokEq prev r.left && tokEq y r.right) with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have ih := applyRuleAux_elim_adjacent r hl hr rest' y
          rcases applyRuleAux_head_cases r y rest' with ⟨hd, tl, hres, hhd⟩
          rw [hres] at ih ⊢
          change (if (tokEq prev r.left && tokEq hd r.right) = true then true
            else hasAdjacentPairAux r.left r.right hd tl) = false
          have hpair : (tokEq prev r.left && tokEq hd r.right) = false := by
            rcases hhd with rfl | ⟨w, rfl, hyEq, hwEq⟩
            · exact hxy
            · have hne : y ++ w ≠ r.right := by
                rw [hyEq, hwEq]
                exact append_ne_right hl
              rw [tokEq_false_of_ne hne, Bool.and_false]
          rw [hpair]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ih
      | true =>
          simp only [↓reduceIte]
          have h1 : tokEq prev r.left = true := by
            cases ha : tokEq prev r.left with
            | true => rfl
            | false => rw [ha] at hxy; cases hxy
          have h2 : tokEq y r.right = true := by
            cases hb : tokEq y r.right with
            | true => rfl
            | false => rw [h1, hb] at hxy; cases hxy
          have hpEq : prev = r.left := (tokEq_true_iff _ _).mp h1
          have hyEq : y = r.right := (tokEq_true_iff _ _).mp h2
          cases rest' with
          | nil => rfl
          | cons z zs =>
              dsimp only
              have ih := applyRuleAux_elim_adjacent r hl hr zs z
              rcases applyRuleAux_head_cases r z zs with ⟨hd, tl, hres, _⟩
              rw [hres] at ih ⊢
              change (if (tokEq (prev ++ y) r.left && tokEq hd r.right) = true then true
                else hasAdjacentPairAux r.left r.right hd tl) = false
              have hne : prev ++ y ≠ r.left := by
                rw [hpEq, hyEq]
                exact append_ne_left hr
              rw [tokEq_false_of_ne hne, Bool.false_and]
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact ih

theorem applyRule_elim_adjacent (r : MergeRule) (hl : r.left ≠ []) (hr : r.right ≠ [])
    (ts : List Tok) :
    hasAdjacentPair r.left r.right (applyRule r ts) = false := by
  cases ts with
  | nil => rfl
  | cons x rest => exact applyRuleAux_elim_adjacent r hl hr rest x

theorem isCanonicalTiling_iff (dict : BPEDict) (s : List Sym) (ts : List Tok) :
    isCanonicalTiling dict s ts = true ↔ ts = bpeEncode dict s :=
  ⟨of_decide_eq_true, fun h => decide_eq_true h⟩

theorem isCanonicalTiling_unique (dict : BPEDict) (s : List Sym) (ts1 ts2 : List Tok)
    (h1 : isCanonicalTiling dict s ts1 = true)
    (h2 : isCanonicalTiling dict s ts2 = true) :
    ts1 = ts2 := by
  rw [isCanonicalTiling_iff] at h1 h2
  rw [h1, h2]

/-! ### TC1a: Self-Pair Infinite Left-Ripple Theorem (Closing BUG1) -/

theorem initTokens_replicate (a : Sym) (n : Nat) :
    initTokens (List.replicate n a) = repeatTok [a] n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [List.replicate_succ, initTokens, repeatTok]
      exact congrArg (List.cons [a]) ih

theorem applyRule_selfPair_even (t : Tok) (k : Nat) :
    applyRule (selfPairRule t) (repeatTok t (2 * k)) = repeatTok (t ++ t) k := by
  induction k with
  | zero => rfl
  | succ m ih =>
      have h2 : 2 * (m + 1) = 2 * m + 2 := Nat.mul_succ 2 m
      rw [h2]
      simp only [repeatTok]
      rw [applyRule_cons_cons]
      simp only [selfPairRule, tokEq_self, Bool.and_self, ↓reduceIte]
      exact congrArg (List.cons (t ++ t)) ih

theorem applyRule_selfPair_odd (t : Tok) (k : Nat) :
    applyRule (selfPairRule t) (repeatTok t (2 * k + 1)) = repeatTok (t ++ t) k ++ [t] := by
  induction k with
  | zero => rfl
  | succ m ih =>
      have h2 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by
        rw [Nat.mul_succ, Nat.add_right_comm]
      rw [h2]
      simp only [repeatTok]
      rw [applyRule_cons_cons]
      simp only [selfPairRule, tokEq_self, Bool.and_self, ↓reduceIte, List.cons_append]
      exact congrArg (List.cons (t ++ t)) ih

private theorem add_two_mod_two (n : Nat) : (n + 2) % 2 = n % 2 :=
  Nat.add_mod_right n 2

/-- All internal boundaries of `repeatTok [a, a] k` starting from `acc` share parity with `acc`. -/
theorem internalBoundariesAux_repeatPair_parity (a : Sym) (acc k b : Nat)
    (hb : b ∈ internalBoundariesAux acc (repeatTok [a, a] k)) :
    b % 2 = acc % 2 := by
  induction k generalizing acc with
  | zero => cases hb
  | succ m ih =>
      cases m with
      | zero => cases hb
      | succ m' =>
          have hstep :
              internalBoundariesAux acc (repeatTok [a, a] (m' + 2)) =
              (acc + 2) :: internalBoundariesAux (acc + 2) (repeatTok [a, a] (m' + 1)) := rfl
          rw [hstep, List.mem_cons] at hb
          cases hb with
          | inl heq =>
              rw [heq]
              exact add_two_mod_two acc
          | inr htail =>
              rw [ih (acc + 2) htail, add_two_mod_two acc]

/-- All internal boundaries of `repeatTok [a, a] k ++ [[a]]` starting from `acc` share parity with `acc`. -/
theorem internalBoundariesAux_repeatPair_snoc_parity (a : Sym) (acc k b : Nat)
    (hb : b ∈ internalBoundariesAux acc (repeatTok [a, a] k ++ [[a]])) :
    b % 2 = acc % 2 := by
  induction k generalizing acc with
  | zero => cases hb
  | succ m ih =>
      cases m with
      | zero =>
          change b ∈ [acc + 2] at hb
          rw [List.mem_singleton] at hb
          rw [hb]
          exact add_two_mod_two acc
      | succ m' =>
          have hstep :
              internalBoundariesAux acc (repeatTok [a, a] (m' + 2) ++ [[a]]) =
              (acc + 2) :: internalBoundariesAux (acc + 2) (repeatTok [a, a] (m' + 1) ++ [[a]]) := rfl
          rw [hstep, List.mem_cons] at hb
          cases hb with
          | inl heq =>
              rw [heq]
              exact add_two_mod_two acc
          | inr htail =>
              rw [ih (acc + 2) htail, add_two_mod_two acc]

/-- Shifted boundaries inside suffix `w = a^(2k)` when prepended by one `a`. -/
def shiftedPrependedBoundaries (a : Sym) (k : Nat) : List Nat :=
  (internalBoundaries (bpeEncode [selfPairRule [a]] (a :: List.replicate (2 * k) a))).map (fun b => b - 1)

/-- Plain internal boundaries inside `w = a^(2k)`. -/
def plainEvenBoundaries (a : Sym) (k : Nat) : List Nat :=
  internalBoundaries (bpeEncode [selfPairRule [a]] (List.replicate (2 * k) a))

theorem plainEvenBoundaries_even (a : Sym) (k b : Nat)
    (hb : b ∈ plainEvenBoundaries a k) : b % 2 = 0 := by
  unfold plainEvenBoundaries bpeEncode at hb
  simp only [applyRules, initTokens_replicate, applyRule_selfPair_even, List.singleton_append,
    internalBoundaries] at hb
  exact internalBoundariesAux_repeatPair_parity a 0 k b hb

private theorem internalBoundariesStep_gt :
    ∀ (rest : List Tok) (acc : Nat) (prev : Tok),
      0 < prev.length → (∀ t ∈ rest, 0 < t.length) →
      ∀ b, b ∈ internalBoundariesStep acc prev rest → acc < b
  | [], _, _, _, _, _, hb => by cases hb
  | y :: rest', acc, prev, hprev, hrest, b, hb => by
      simp only [internalBoundariesStep, List.mem_cons] at hb
      cases hb with
      | inl heq =>
          rw [heq]
          exact Nat.lt_add_of_pos_right hprev
      | inr htail =>
          have hy : 0 < y.length := hrest y (List.mem_cons_self ..)
          have htl : ∀ t ∈ rest', 0 < t.length := fun t ht => hrest t (List.mem_cons_of_mem y ht)
          have hgt := internalBoundariesStep_gt rest' (acc + prev.length) y hy htl b htail
          exact Nat.lt_trans (Nat.lt_add_of_pos_right hprev) hgt

theorem internalBoundariesAux_gt (acc : Nat) (ts : List Tok)
    (hpos : ∀ t ∈ ts, 0 < t.length) (b : Nat)
    (hb : b ∈ internalBoundariesAux acc ts) : acc < b := by
  cases ts with
  | nil => cases hb
  | cons t rest =>
      exact internalBoundariesStep_gt rest acc t (hpos t (List.mem_cons_self ..))
        (fun x hx => hpos x (List.mem_cons_of_mem t hx)) b hb

private theorem repeatTok_pair_len_pos (a : Sym) (k : Nat) (t : Tok)
    (ht : t ∈ repeatTok [a, a] k ++ [[a]]) : 0 < t.length := by
  rw [List.mem_append] at ht
  cases ht with
  | inl h1 =>
      induction k with
      | zero => cases h1
      | succ m ihm =>
          simp only [repeatTok, List.mem_cons] at h1
          cases h1 with
          | inl heq => rw [heq]; exact Nat.succ_pos 1
          | inr h1' => exact ihm h1'
  | inr h2 =>
      rw [List.mem_singleton] at h2
      rw [h2]
      exact Nat.succ_pos 0

private theorem sub_one_mod_two_of_even_pos (n : Nat) (hpos : 0 < n) (heven : n % 2 = 0) :
    (n - 1) % 2 = 1 := by
  have hdiv : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
  rw [heven, Nat.add_zero] at hdiv
  cases hq : n / 2 with
  | zero =>
      rw [hq] at hdiv
      rw [hdiv] at hpos
      exact False.elim (Nat.lt_irrefl 0 hpos)
  | succ q =>
      rw [hq, Nat.mul_succ] at hdiv
      have hsub : n - 1 = 2 * q + 1 := by
        rw [hdiv]
        rfl
      rw [hsub]
      rw [Nat.mul_add_mod]

theorem shiftedPrependedBoundaries_odd (a : Sym) (k b : Nat)
    (hb : b ∈ shiftedPrependedBoundaries a k) : b % 2 = 1 := by
  unfold shiftedPrependedBoundaries bpeEncode at hb
  rw [List.mem_map] at hb
  rcases hb with ⟨orig, horig, rfl⟩
  have hrep : a :: List.replicate (2 * k) a = List.replicate (2 * k + 1) a := rfl
  simp only [applyRules] at horig
  rw [hrep, initTokens_replicate, applyRule_selfPair_odd] at horig
  simp only [List.singleton_append, internalBoundaries] at horig
  have heven : orig % 2 = 0 := internalBoundariesAux_repeatPair_snoc_parity a 0 k orig horig
  have hpos : 0 < orig :=
    internalBoundariesAux_gt 0 (repeatTok [a, a] k ++ [[a]]) (repeatTok_pair_len_pos a k) orig horig
  exact sub_one_mod_two_of_even_pos orig hpos heven

/--
  TC1a (Self-Pair Infinite Left-Ripple Disjointness Theorem, arXiv:2611.13061):
  Under an effective self-pair rule `(a, a) -> aa`, for EVERY `k`, the internal token
  boundaries of `a^(2k)` and the shifted internal boundaries of `a · a^(2k)` are
  100% disjoint (`even ≠ odd`), certifying infinite origin radius `R_L = ∞`.
-/
theorem tc1a_selfPair_disjoint_boundaries (a : Sym) (k b : Nat)
    (hb : b ∈ plainEvenBoundaries a k) :
    b ∉ shiftedPrependedBoundaries a k := by
  intro hshift
  have h0 := plainEvenBoundaries_even a k b hb
  have h1 := shiftedPrependedBoundaries_odd a k b hshift
  rw [h0] at h1
  cases h1

/-- Witness offset `acc + 2 * (m + 1)` is explicitly in `internalBoundariesAux acc (repeatTok [a, a] (m + 2))`. -/
theorem mem_internalBoundariesAux_repeatPair (a : Sym) (acc m : Nat) :
    acc + 2 * (m + 1) ∈ internalBoundariesAux acc (repeatTok [a, a] (m + 2)) := by
  induction m generalizing acc with
  | zero =>
      change acc + 2 ∈ [acc + 2]
      exact List.mem_singleton.mpr rfl
  | succ m' ih =>
      have hstep :
          internalBoundariesAux acc (repeatTok [a, a] (m' + 3)) =
          (acc + 2) :: internalBoundariesAux (acc + 2) (repeatTok [a, a] (m' + 2)) := rfl
      rw [hstep, List.mem_cons]
      right
      have hrec := ih (acc + 2)
      have heq : acc + 2 + 2 * (m' + 1) = acc + 2 * (m' + 2) := by
        rw [Nat.mul_succ 2 (m' + 1), Nat.add_assoc, Nat.add_comm 2 (2 * (m' + 1))]
      rw [← heq]
      exact hrec

/--
  TC1a Refutation of Every Fixed Lookbehind (Closing BUG1):
  For ANY claimed finite lookbehind radius `L : Nat`, taking `k = L + 2` gives an
  explicit internal boundary at offset `off = 2 * (L + 1) > L` that exists in `a^(2k)`
  yet disappears completely after prepending a single symbol `a`.
-/
theorem tc1a_refutes_fixed_lookbehind (a : Sym) (L : Nat) :
    ∃ (k off : Nat),
      off > L ∧
      off ∈ plainEvenBoundaries a k ∧
      off ∉ shiftedPrependedBoundaries a k := by
  have hgt : L < 2 * (L + 1) := by
    rw [Nat.two_mul]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self L) (Nat.le_add_right (L + 1) (L + 1))
  have hmem : 2 * (L + 1) ∈ plainEvenBoundaries a (L + 2) := by
    unfold plainEvenBoundaries bpeEncode
    simp only [applyRules, initTokens_replicate, applyRule_selfPair_even, List.singleton_append,
      internalBoundaries]
    have h := mem_internalBoundariesAux_repeatPair a 0 L
    rw [Nat.zero_add] at h
    exact h
  exact ⟨L + 2, 2 * (L + 1), hgt, hmem, tc1a_selfPair_disjoint_boundaries a (L + 2) (2 * (L + 1)) hmem⟩

end TokenCert
