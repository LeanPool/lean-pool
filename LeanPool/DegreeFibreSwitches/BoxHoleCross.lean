/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.BoxHoleFill
public import LeanPool.DegreeFibreSwitches.BoxBasics

/-! # The two vertex classes of a closed even walk -/

@[expose] public section
namespace DegreeBox.HoleProof

variable {n : Nat} {S T : List (Fin n)} {U W : Graph n} {c : Caps n}
  {a b : Fin n}

/-- The two labels lie in opposite classes, in either order. -/
def Opp (S T : List (Fin n)) (a b : Fin n) : Prop :=
  (a ∈ S ∧ b ∈ T) ∨ (a ∈ T ∧ b ∈ S)

/-- Every pair in the displayed graph crosses the two classes. -/
def Crossing (S T : List (Fin n)) (W : Graph n) : Prop :=
  ∀ e ∈ W, Opp S T e.1 e.2

theorem edge_both : ((edge a b).1 ∈ S ∧ (edge a b).2 ∈ S) ↔ a ∈ S ∧ b ∈ S := by
  unfold edge
  split
  · rfl
  · exact and_comm

theorem edge_opp : Opp S T (edge a b).1 (edge a b).2 ↔ Opp S T a b := by
  unfold edge
  split
  · rfl
  · change Opp S T b a ↔ Opp S T a b
    unfold Opp
    grind

private theorem alternating (a b : Fin n) (w : List (Fin n))
    (hs : ∀ x ∈ evens ((a :: w) ++ [b]), x ∈ S)
    (ht : ∀ x ∈ odds ((a :: w) ++ [b]), x ∈ T) :
    Crossing S T (walk a w b) := by
  induction w generalizing a S T with
  | nil =>
    intro e he
    rw [walk, List.mem_singleton] at he
    rw [he, edge_opp]
    exact Or.inl ⟨hs a (by simp), ht b (by simp)⟩
  | cons x xs ih =>
    rw [List.cons_append, evens_cons] at hs
    rw [List.cons_append, odds_cons] at ht
    intro e he
    rw [walk, List.mem_cons] at he
    rcases he with first | rest
    · rw [first, edge_opp]
      exact Or.inl ⟨hs a (List.mem_cons_self ..), ht x (by simp)⟩
    · have tail := ih x ht (fun v hv => hs v (List.mem_cons_of_mem _ hv))
      exact (tail e rest).symm

theorem cycle_crossing (a : Fin n) (w : List (Fin n)) (odd : w.length % 2 = 1) :
    Crossing (evens (a :: w)) (odds (a :: w)) (walk a w a) := by
  have even : (a :: w).length % 2 = 0 := by rw [List.length_cons]; omega
  apply alternating
  · intro x hx
    rw [evens_append_even _ _ even] at hx
    rcases List.mem_append.mp hx with left | right
    · exact left
    · simp at right
      simp [right]
  · intro x hx
    rw [odds_append_even _ _ even] at hx
    simpa using hx

theorem Full.apart (h : Full c S U) (dis : Apart S T) (cross : Crossing S T W) :
    Apart U W := by
  intro e hu hw
  obtain ⟨_, s, t⟩ := h.inside hu
  rcases cross e hw with ht | hs
  · exact dis _ t ht.2
  · exact dis _ s hs.1

theorem Full.denied (h : Full c S U) (ne : a ≠ b)
    (cap : U.count (edge a b) < c (edge a b)) : ¬ (a ∈ S ∧ b ∈ S) := by
  intro both
  rw [h _, ite_eq_left ⟨edge_lt_iff.mpr ne, edge_both.mpr both⟩] at cap
  exact Nat.lt_irrefl _ cap

theorem closes (h : ∀ s ∈ S, ∀ t ∈ T, 0 < c (edge s t) → edge s t ∈ W)
    (opp : Opp S T a b) (cap : 0 < c (edge a b)) : edge a b ∈ W := by
  rcases opp with direct | rev
  · exact h a direct.1 b direct.2 cap
  · rw [edge_comm a b] at cap ⊢
    exact h b rev.2 a rev.1 cap

end DegreeBox.HoleProof
end
