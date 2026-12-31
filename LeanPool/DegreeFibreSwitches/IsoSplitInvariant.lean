/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.IsoCriterion
public import LeanPool.DegreeFibreSwitches.BoxBasics

/-!
# Root incidence counts in the original widths

Adapted from the finite-box proof in BoxSeparatedInvariant.lean.
The separation argument uses only the absent edges between the two sides.
The four vertices of a switch are covered by its two removed edges, so all
intermediate states stay inside the union of the walks. No truncation or
restriction on the number of returns to the root is needed.
-/

@[expose] public section
namespace DegreeBox.SplitProof

variable {n : Nat} {a : Fin n} {u v : List (Fin n)} {c : Caps n}
variable {G H : Graph n}

/-- A label visited by at least one of the two walks. -/
def vertex (a : Fin n) (u v : List (Fin n)) (x : Fin n) : Prop :=
  x ∈ a :: u ∨ x ∈ a :: v

/-- Every edge has both endpoints in the union of the two walks. -/
def supported (a : Fin n) (u v : List (Fin n)) (G : Graph n) : Prop :=
  ∀ e ∈ G, vertex a u v e.1 ∧ vertex a u v e.2

/-- Test for a copy joining the root to a vertex of the first walk. -/
def hit (a : Fin n) (u : List (Fin n)) (e : Edge n) : Bool :=
  decide ((e.1 = a ∧ e.2 ∈ a :: u) ∨ (e.2 = a ∧ e.1 ∈ a :: u))

/-- Number of copies at the root on the first side, counted with multiplicity. -/
def score (a : Fin n) (u : List (Fin n)) (G : Graph n) : Nat :=
  (G.filter (hit a u)).length

/-- The count adds over concatenated lists, including lists with common pairs. -/
theorem score_append (a : Fin n) (u : List (Fin n)) (G H : Graph n) :
    score a u (G ++ H) = score a u G + score a u H := by
  simp [score]

private theorem score_perm (a : Fin n) (u : List (Fin n)) (p : G.Perm H) :
    score a u G = score a u H :=
  (p.filter (hit a u)).length_eq

private theorem ends (x y : Fin n) :
    (vertex a u v (edge x y).1 ∧ vertex a u v (edge x y).2) ↔
      vertex a u v x ∧ vertex a u v y := by
  unfold edge
  split <;> simp [and_comm]

private theorem cap_pos (f : Fits c G) {e : Edge n} (he : e ∈ G) : 0 < c e :=
  Nat.lt_of_lt_of_le (List.count_pos_iff.mpr he) (f.2 e)

private theorem same_side (h : SplitOdd c a u v) {x y : Fin n}
    (sx : vertex a u v x) (sy : vertex a u v y)
    (hx : x ≠ a) (hy : y ≠ a) (pos : 0 < c (edge x y)) :
    x ∈ a :: u ↔ y ∈ a :: u := by
  simp only [vertex, List.mem_cons, hx, hy, false_or] at sx sy ⊢
  constructor
  · intro hu
    rcases sy with ht | ht
    · exact ht
    · have hz := (h.2.2.2 x hu hx y ht hy).2
      omega
  · intro hu
    rcases sx with ht | ht
    · exact ht
    · have hz := (h.2.2.2 y hu hy x ht hx).2
      rw [edge_comm y x] at hz
      omega

/-- The contribution of one unordered pair to the root count. -/
private def contribution (a : Fin n) (u : List (Fin n)) (x y : Fin n) : Nat :=
  if (x = a ∧ y ∈ a :: u) ∨ (y = a ∧ x ∈ a :: u) then 1 else 0

private theorem score_cons (a : Fin n) (u : List (Fin n)) (x y : Fin n) (G : Graph n) :
    score a u (edge x y :: G) = score a u G + contribution a u x y := by
  have ht : hit a u (edge x y) =
      decide ((x = a ∧ y ∈ a :: u) ∨ (y = a ∧ x ∈ a :: u)) := by
    unfold hit edge
    split <;> simp [or_comm]
  unfold score contribution
  simp only [List.filter_cons, ht, decide_eq_true_eq]
  split <;> simp

private theorem four (h : SplitOdd c a u v) (x y z w : Fin n)
    (nd : [x, y, z, w].Nodup)
    (sx : vertex a u v x) (sy : vertex a u v y)
    (sz : vertex a u v z) (sw : vertex a u v w)
    (xy : 0 < c (edge x y)) (yz : 0 < c (edge y z))
    (zw : 0 < c (edge z w)) (wx : 0 < c (edge w x)) :
    contribution a u x y + contribution a u z w =
      contribution a u y z + contribution a u w x := by
  simp at nd
  by_cases hx : x = a
  · subst x
    have hy : y ≠ a := by grind
    have hz : z ≠ a := by grind
    have hw : w ≠ a := by grind
    have eq := (same_side h sy sz hy hz yz).trans (same_side h sz sw hz hw zw)
    simp only [contribution, eq]
    simp [hy, hz, hw]
  by_cases hy : y = a
  · subst y
    have hz : z ≠ a := by grind
    have hw : w ≠ a := by grind
    have eq := (same_side h sz sw hz hw zw).trans (same_side h sw sx hw hx wx)
    simp only [contribution, eq]
    simp [hx, hz, hw]
  by_cases hz : z = a
  · subst z
    have hw : w ≠ a := by grind
    have eq := (same_side h sw sx hw hx wx).trans (same_side h sx sy hx hy xy)
    simp only [contribution, eq]
    simp [hx, hy, hw]
  by_cases hw : w = a
  · subst w
    have eq := (same_side h sx sy hx hy xy).trans (same_side h sy sz hy hz yz)
    simp only [contribution, eq]
    simp [hx, hy, hz]
  simp [contribution, hx, hy, hz, hw]

private theorem one_switch (h : SplitOdd c a u v) (fg : Fits c G) (fh : Fits c H)
    (s : Switch G H) (sg : supported a u v G) :
    supported a u v H ∧ score a u G = score a u H := by
  obtain ⟨x, y, z, w, U, nd, p, q⟩ := s
  have xy : edge x y ∈ G := p.mem_iff.mpr (by simp)
  have zw : edge z w ∈ G := p.mem_iff.mpr (by simp)
  have yz : edge y z ∈ H := q.mem_iff.mpr (by simp)
  have wx : edge w x ∈ H := q.mem_iff.mpr (by simp)
  obtain ⟨sx, sy⟩ := (ends x y).mp (sg _ xy)
  obtain ⟨sz, sw⟩ := (ends z w).mp (sg _ zw)
  constructor
  · intro e he
    rcases List.mem_cons.mp (q.mem_iff.mp he) with heq | ht
    · subst e
      exact (ends y z).mpr ⟨sy, sz⟩
    rcases List.mem_cons.mp ht with heq | hu
    · subst e
      exact (ends w x).mpr ⟨sw, sx⟩
    exact sg e (p.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu)))
  · have eq := four h x y z w nd sx sy sz sw (cap_pos fg xy) (cap_pos fh yz)
      (cap_pos fg zw) (cap_pos fh wx)
    rw [score_perm a u p, score_perm a u q, score_cons, score_cons, score_cons, score_cons]
    omega

/-- A legal path inside the original widths preserves support and the root count. -/
theorem invariant (h : SplitOdd c a u v) (r : Reach (Fits c) G H)
    (sg : supported a u v G) :
    supported a u v H ∧ score a u G = score a u H := by
  induction r with
  | perm _ _ p =>
    exact ⟨fun e he => sg e (p.mem_iff.mpr he), score_perm a u p⟩
  | step fg fh s => exact one_switch h fg fh s sg
  | trans _ _ ih jk =>
    obtain ⟨sh, eq⟩ := ih sg
    obtain ⟨sk, ef⟩ := jk sh
    exact ⟨sk,eq.trans ef⟩

/-- Every endpoint of this graph belongs to the indicated walk. -/
def onSide (a : Fin n) (u : List (Fin n)) (G : Graph n) : Prop :=
  ∀ e ∈ G, e.1 ∈ a :: u ∧ e.2 ∈ a :: u

/-- Joining one list from each walk gives a supported graph. -/
theorem support_join (sg : onSide a u G) (sh : onSide a v H) :
    supported a u v (G ++ H) := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact ⟨Or.inl (sg e h).1, Or.inl (sg e h).2⟩
  · exact ⟨Or.inr (sh e h).1, Or.inr (sh e h).2⟩

/-- On the first side all copies incident to the root contribute. -/
theorem score_left (sg : onSide a u G) : score a u G = deg G a := by
  unfold score deg
  apply congrArg List.length
  apply List.filter_congr
  intro e he
  obtain ⟨h₁, h₂⟩ := sg e he
  simp only [hit, h₁, h₂, and_true]

private theorem intersection (h : SplitOdd c a u v) {x : Fin n}
    (hu : x ∈ a :: u) (hv : x ∈ a :: v) : x = a := by
  by_cases hx : x = a
  · exact hx
  have h₁ := (List.mem_cons.mp hu).resolve_left hx
  have h₂ := (List.mem_cons.mp hv).resolve_left hx
  exact False.elim ((h.2.2.2 x h₁ hx x h₂ hx).1 rfl)

/-- On the second side a contributing copy would have to be a loop. -/
theorem score_right (h : SplitOdd c a u v) (sg : onSide a v G) (cl : Clean G) :
    score a u G = 0 := by
  unfold score
  cases eq : G.filter (hit a u) with
  | nil => rfl
  | cons e es =>
    have he : e ∈ G.filter (hit a u) := by rw [eq]; simp
    obtain ⟨hm, ht⟩ := List.mem_filter.mp he
    obtain ⟨h₁, h₂⟩ := sg e hm
    have hlt := cl e hm
    simp only [hit, decide_eq_true_eq] at ht
    rcases ht with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · have heq := intersection h hb h₂
      omega
    · have heq := intersection h ha h₁
      omega

end DegreeBox.SplitProof
