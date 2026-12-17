/-
  TokenCert.ProductAutomatonRadiusAndCuts
  Constructive Pure-Init Lean 4.37.0 formalization (0 Mathlib, 0 sorryAx,
  0 native_decide, 0 Classical.choice) of the disjoint-boundary product automaton P_D,
  strict topological DAG rank origin-radius bound (TC2a), periodic cycle refutation (BUG2),
  and the Dense Streaming Cut Window Theorem W = R_L + R_R + 1 (TC2b).
-/

namespace TokenCert

/-- Directed transition edge in the disjoint-boundary product automaton `P_D`. -/
structure ProductEdge where
  src : Nat
  dst : Nat
  deriving Repr, BEq, DecidableEq

/-- Disjoint-boundary product automaton `P_D = A_D ×_≠ A_D`. -/
structure ProductAutomaton where
  numStates : Nat
  edges : List ProductEdge
  deriving Repr, BEq, DecidableEq

/-- Cycle witness in `P_D` (sequence of states starting and ending at the same state). -/
structure CycleWitness where
  states : List Nat
  deriving Repr, BEq, DecidableEq

/-- Constructive `Option`-valued indexing (`0` axioms, avoids `Classical.choice`). -/
def listGetOpt : List Nat → Nat → Option Nat
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listGetOpt xs n

/-- Constructive last element of a non-empty list (`0` axioms). -/
def listLastNat (x : Nat) : List Nat → Nat
  | [] => x
  | y :: rest => listLastNat y rest

/-- Lookup rank of state `u` (returns 0 if out of bounds). -/
def rankAt (ranks : List Nat) (u : Nat) : Nat :=
  match listGetOpt ranks u with
  | some r => r
  | none => 0

/-- Check strict rank monotonicity `rank[src] < rank[dst] ≤ radius` for one edge. -/
def checkEdgeRank (numStates : Nat) (ranks : List Nat) (radius : Nat) (e : ProductEdge) : Bool :=
  if decide (e.src < numStates) && decide (e.dst < numStates) then
    match listGetOpt ranks e.src with
    | none => false
    | some ru =>
        match listGetOpt ranks e.dst with
        | none => false
        | some rv => decide (ru < rv ∧ rv ≤ radius)
  else
    false

/-- Decidable certificate checker for an acyclic ranked product automaton `P_D`. -/
def checkProductDAGRank (pa : ProductAutomaton) (ranks : List Nat) (radius : Nat) : Bool :=
  decide (ranks.length = pa.numStates) &&
  pa.edges.all (checkEdgeRank pa.numStates ranks radius)

/-- Non-overlapping helper checking consecutive state pairs are valid edges of `pa`. -/
def checkConsecutiveEdgesStep (pa : ProductAutomaton) (u : Nat) : List Nat → Bool
  | [] => decide (u < pa.numStates)
  | v :: rest =>
      decide (u < pa.numStates) &&
      pa.edges.any (fun e => decide (e = ⟨u, v⟩)) &&
      checkConsecutiveEdgesStep pa v rest

/-- Check that consecutive state pairs in `states` are valid edges of `pa`. -/
def checkConsecutiveEdges (pa : ProductAutomaton) : List Nat → Bool
  | [] => true
  | u :: rest => checkConsecutiveEdgesStep pa u rest

/-- Check whether `cw` witnesses a non-empty directed cycle in `P_D`. -/
def checkCycleWitness (pa : ProductAutomaton) (cw : CycleWitness) : Bool :=
  match cw.states with
  | [] => false
  | u :: tl =>
      match tl with
      | [] => false
      | v :: rest =>
          decide (u = listLastNat v rest) &&
          checkConsecutiveEdgesStep pa u (v :: rest)

/-- Inductive proposition for a valid directed path in `P_D` from `u` to `v` of length `steps`. -/
inductive ValidPath (pa : ProductAutomaton) : Nat → Nat → Nat → Prop where
  | refl (u : Nat) (hu : u < pa.numStates) : ValidPath pa u u 0
  | step {u v w steps : Nat}
      (hu : u < pa.numStates)
      (hedge : ⟨u, v⟩ ∈ pa.edges)
      (hrest : ValidPath pa v w steps) :
      ValidPath pa u w (steps + 1)

/-! ### Constructive Helpers -/

private theorem listGetOpt_some_of_lt :
    ∀ (xs : List Nat) (i : Nat), i < xs.length → ∃ r, listGetOpt xs i = some r
  | [], _, h => False.elim (Nat.not_lt_zero _ h)
  | x :: _, 0, _ => ⟨x, rfl⟩
  | _ :: xs, n + 1, h => listGetOpt_some_of_lt xs n (Nat.lt_of_succ_lt_succ h)

/-! ### TC2a: Product-Automaton DAG Rank Bounds Origin Radius -/

theorem checkProductDAGRank_edge_strict (pa : ProductAutomaton) (ranks : List Nat)
    (radius : Nat) (e : ProductEdge)
    (hcert : checkProductDAGRank pa ranks radius = true)
    (he : e ∈ pa.edges) :
    e.src < pa.numStates ∧
    e.dst < pa.numStates ∧
    rankAt ranks e.src < rankAt ranks e.dst ∧
    rankAt ranks e.dst ≤ radius := by
  unfold checkProductDAGRank at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcert
  rcases hcert with ⟨hlen, hall⟩
  have hedge := hall e he
  unfold checkEdgeRank at hedge
  cases hbounds : (decide (e.src < pa.numStates) && decide (e.dst < pa.numStates)) with
  | false =>
      rw [hbounds] at hedge
      cases hedge
  | true =>
      rw [hbounds] at hedge
      simp only [↓reduceIte] at hedge
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbounds
      rcases hbounds with ⟨hs, hd⟩
      rcases listGetOpt_some_of_lt ranks e.src (hlen ▸ hs) with ⟨ru, hru⟩
      rcases listGetOpt_some_of_lt ranks e.dst (hlen ▸ hd) with ⟨rv, hrv⟩
      rw [hru, hrv] at hedge
      have hpair := of_decide_eq_true hedge
      unfold rankAt
      rw [hru, hrv]
      exact ⟨hs, hd, hpair.1, hpair.2⟩

theorem validPath_rank_bound (pa : ProductAutomaton) (ranks : List Nat) (radius : Nat)
    (hcert : checkProductDAGRank pa ranks radius = true)
    {u v steps : Nat} (hp : ValidPath pa u v steps) :
    rankAt ranks u + steps ≤ rankAt ranks v ∧ (steps > 0 → rankAt ranks v ≤ radius) := by
  induction hp with
  | refl u _ =>
      exact ⟨Nat.le_refl _, fun h => False.elim (Nat.lt_irrefl 0 h)⟩
  | @step u w v k _ hedge hrest ih =>
      have he := checkProductDAGRank_edge_strict pa ranks radius ⟨u, w⟩ hcert hedge
      dsimp only at he
      rcases ih with ⟨hmono, hcap⟩
      constructor
      · have h1 : rankAt ranks u + 1 ≤ rankAt ranks w := Nat.succ_le_of_lt he.2.2.1
        have h2 : rankAt ranks u + 1 + k ≤ rankAt ranks w + k := Nat.add_le_add_right h1 k
        have h3 : rankAt ranks u + (k + 1) = rankAt ranks u + 1 + k := by
          rw [Nat.add_assoc, Nat.add_comm k 1, ← Nat.add_assoc]
        rw [h3]
        exact Nat.le_trans h2 hmono
      · intro _
        cases k with
        | zero =>
            cases hrest
            exact he.2.2.2
        | succ k' =>
            exact hcap (Nat.succ_pos k')

/--
  TC2a (Product-Automaton DAG Rank Origin-Radius Bound, arXiv:2611.13061):
  If `checkProductDAGRank pa ranks radius = true`, then EVERY disjoint-boundary
  unaligned run in `P_D` has length at most `radius`, certifying finite origin
  radius `R_L ≤ radius`.
-/
theorem tc2a_productDAG_bounds_origin_radius (pa : ProductAutomaton) (ranks : List Nat)
    (radius : Nat) (hcert : checkProductDAGRank pa ranks radius = true)
    {u v steps : Nat} (hp : ValidPath pa u v steps) :
    steps ≤ radius := by
  cases steps with
  | zero => exact Nat.zero_le radius
  | succ k =>
      have hb := validPath_rank_bound pa ranks radius hcert hp
      have hcap := hb.2 (Nat.succ_pos k)
      have hle : k + 1 ≤ rankAt ranks u + (k + 1) := Nat.le_add_left (k + 1) (rankAt ranks u)
      exact Nat.le_trans (Nat.le_trans hle hb.1) hcap

/-! ### BUG2: Product-Automaton Cycle Refutation -/

/-- Any non-empty cycle in `P_D` makes `checkProductDAGRank` impossible for all ranks and radii. -/
theorem bug2_cycle_refutes_dagRank (pa : ProductAutomaton) (ranks : List Nat) (radius : Nat)
    {u steps : Nat} (hpos : 0 < steps) (hcyc : ValidPath pa u u steps) :
    checkProductDAGRank pa ranks radius = false := by
  cases hc : checkProductDAGRank pa ranks radius with
  | false => rfl
  | true =>
      have hb := validPath_rank_bound pa ranks radius hc hcyc
      have hgt : rankAt ranks u < rankAt ranks u + steps := Nat.lt_add_of_pos_right hpos
      exact False.elim (Nat.not_lt_of_ge hb.1 hgt)

theorem consecutiveEdges_to_validPath (pa : ProductAutomaton) :
    ∀ (rest : List Nat) (u : Nat),
      checkConsecutiveEdgesStep pa u rest = true →
      ValidPath pa u (listLastNat u rest) rest.length
  | [], u, h => ValidPath.refl u (of_decide_eq_true h)
  | v :: rest', u, h => by
      simp only [checkConsecutiveEdgesStep, Bool.and_eq_true, decide_eq_true_eq,
        List.any_eq_true] at h
      rcases h with ⟨⟨hu, ⟨e, he, heq⟩⟩, hrest⟩
      subst heq
      exact ValidPath.step hu he (consecutiveEdges_to_validPath pa rest' v hrest)

/--
  Executable Cycle-Witness Soundness (Closing BUG2):
  Whenever `checkCycleWitness pa cw = true`, `P_D` contains a non-empty directed cycle,
  so NO finite topological rank certificate can ever be accepted for `pa`.
-/
theorem cycleWitness_refutes_finite_radius (pa : ProductAutomaton) (cw : CycleWitness)
    (hcw : checkCycleWitness pa cw = true) (ranks : List Nat) (radius : Nat) :
    checkProductDAGRank pa ranks radius = false := by
  unfold checkCycleWitness at hcw
  cases hs : cw.states with
  | nil => rw [hs] at hcw; cases hcw
  | cons u tl =>
      cases tl with
      | nil => rw [hs] at hcw; cases hcw
      | cons v rest =>
          rw [hs] at hcw
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcw
          rcases hcw with ⟨hloop, hpath⟩
          have hp := consecutiveEdges_to_validPath pa (v :: rest) u hpath
          change ValidPath pa u (listLastNat v rest) (rest.length + 1) at hp
          rw [← hloop] at hp
          exact bug2_cycle_refutes_dagRank pa ranks radius (Nat.succ_pos rest.length) hp

/-! ### TC2b: Dense Streaming Cut Window Theorem (`W = R_L + R_R + 1`) -/

/-- Decidable check that window `[a, b)` has width at least `rL + rR + 1`. -/
def checkCutWindow (rL rR a b : Nat) : Bool :=
  decide (a ≤ b ∧ rL + rR + 1 ≤ b - a)

/--
  TC2b (Dense Streaming Cut Window Theorem, arXiv:2611.13061):
  Whenever a streaming buffer window `[a, b)` has width `b - a ≥ R_L + R_R + 1`,
  there exists an interior synchronization cut `cut = a + R_L` with at least `R_L`
  symbols of left context and `R_R + 1` symbols of right lookahead.
-/
theorem tc2b_dense_streaming_cut_window (rL rR a b : Nat)
    (hw : checkCutWindow rL rR a b = true) :
    ∃ cut : Nat, a ≤ cut ∧ cut < b ∧ a + rL ≤ cut ∧ rR + 1 ≤ b - cut := by
  have h := of_decide_eq_true hw
  rcases h with ⟨hab, hwid⟩
  have hsum : rL + rR + 1 + a ≤ b := Nat.add_le_of_le_sub hab hwid
  have hlt : a + rL < b := by
    have h1 : a + rL + 1 ≤ rL + rR + 1 + a := by
      have heq : rL + rR + 1 + a = (a + rL + 1) + rR := by
        rw [Nat.add_comm (rL + rR + 1) a, ← Nat.add_assoc, ← Nat.add_assoc,
          Nat.add_right_comm (a + rL) rR 1]
      rw [heq]
      exact Nat.le_add_right _ _
    exact Nat.lt_of_succ_le (Nat.le_trans h1 hsum)
  have hrem : rR + 1 ≤ b - (a + rL) := by
    apply Nat.le_sub_of_add_le
    have heq : rR + 1 + (a + rL) = rL + rR + 1 + a := by
      rw [Nat.add_comm (rR + 1) (a + rL), Nat.add_comm a rL, Nat.add_assoc rL a (rR + 1),
        Nat.add_comm a (rR + 1), ← Nat.add_assoc, ← Nat.add_assoc]
    rw [heq]
    exact hsum
  exact ⟨a + rL, Nat.le_add_right a rL, hlt, Nat.le_refl _, hrem⟩

/-- Sharpness of `W = R_L + R_R + 1`: any narrower window `b - a ≤ R_L + R_R` fails to guarantee a cut. -/
theorem tc2b_underwidth_no_guaranteed_cut (rL rR a b : Nat)
    (hshort : b - a ≤ rL + rR) :
    ¬ ∃ cut : Nat, a + rL ≤ cut ∧ rR + 1 ≤ b - cut := by
  intro hex
  rcases hex with ⟨cut, h1, h2⟩
  have hcb : cut ≤ b := by
    cases Nat.le_total cut b with
    | inl h => exact h
    | inr h =>
        have hz : b - cut = 0 := Nat.sub_eq_zero_of_le h
        rw [hz] at h2
        exact False.elim (Nat.not_succ_le_zero rR h2)
  have hadd : rR + 1 + cut ≤ b := Nat.add_le_of_le_sub hcb h2
  have hlow : rR + 1 + (a + rL) ≤ b := Nat.le_trans (Nat.add_le_add_left h1 (rR + 1)) hadd
  have hsub : rL + rR + 1 ≤ b - a := by
    apply Nat.le_sub_of_add_le
    have heq : rL + rR + 1 + a = rR + 1 + (a + rL) := by
      rw [Nat.add_comm (rR + 1) (a + rL), Nat.add_comm a rL, Nat.add_assoc rL a (rR + 1),
        Nat.add_comm a (rR + 1), ← Nat.add_assoc, ← Nat.add_assoc]
    rw [heq]
    exact hlow
  exact Nat.not_lt_of_ge hshort (Nat.lt_of_succ_le hsub)

end TokenCert
