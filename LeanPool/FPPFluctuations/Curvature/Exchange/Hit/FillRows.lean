/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Data.Finset.Basic

/-! Assign a zero-length interval to a missing row at the end of the last visited row. -/

public section

namespace FPPCurvature

/-- Fill the unvisited slots of an ordered family by repeating the preceding endpoint. This
keeps all endpoints marked and preserves the actual visited intervals. -/
theorem hit_fill_missing_rows {α : Type*} {N : ℕ} (index : α → ℕ) (marked : α → Prop)
    (visited : Finset (Fin N)) (p q : α) (a b : Fin N → α)
    (hp : marked p) (hpq : index p ≤ index q)
    (ha : ∀ i ∈ visited, marked (a i)) (hb : ∀ i ∈ visited, marked (b i))
    (hfirst : ∀ i ∈ visited, index p ≤ index (a i))
    (hlast : ∀ i ∈ visited, index (b i) ≤ index q)
    (hrow : ∀ i ∈ visited, index (a i) ≤ index (b i))
    (horder : ∀ i ∈ visited, ∀ j ∈ visited, i < j → index (b i) ≤ index (a j)) :
    ∃ a' b' : Fin N → α,
      (∀ j ∈ visited, a' j = a j ∧ b' j = b j) ∧ (∀ j ∉ visited, a' j = b' j) ∧
      (∀ j, marked (a' j) ∧ marked (b' j)) ∧
      (∀ j, index p ≤ index (a' j) ∧ index (a' j) ≤ index (b' j) ∧ index (b' j) ≤ index q) ∧
      (∀ j j' : Fin N, j.val + 1 = j'.val → index (b' j) ≤ index (a' j')) := by
  classical
  let last : ℕ → α := Nat.rec p fun n prev =>
    if h : n < N then if (⟨n, h⟩ : Fin N) ∈ visited then b ⟨n, h⟩ else prev else prev
  have hstep (i : Fin N) : last (i.val + 1) = if i ∈ visited then b i else last i.val := by
    rcases i with ⟨n, hn⟩
    simp only [last, dite_eq_left hn]
  have hlastSpec (n : ℕ) : marked (last n) ∧ index p ≤ index (last n) ∧ index (last n) ≤ index q ∧
      ∀ j ∈ visited, n ≤ j.val → index (last n) ≤ index (a j) := by
    induction n with
    | zero => exact ⟨hp, le_rfl, hpq, fun j hj _ => hfirst j hj⟩
    | succ n ih =>
      by_cases hn : n < N
      · let i : Fin N := ⟨n, hn⟩
        have hrec : last (n + 1) = if i ∈ visited then b i else last n := hstep i
        by_cases hi : i ∈ visited
        · rw [hrec, ite_eq_left hi]
          exact ⟨hb i hi, (hfirst i hi).trans (hrow i hi), hlast i hi,
            fun j hj hnj => horder i hi j hj (by change n < j.val; omega)⟩
        · rw [hrec, ite_eq_right hi]
          exact ⟨ih.1, ih.2.1, ih.2.2.1, fun j hj hnj => ih.2.2.2 j hj (by omega)⟩
      · have he : last (n + 1) = last n := by simp only [last, dite_eq_right hn]
        rw [he]
        exact ⟨ih.1, ih.2.1, ih.2.2.1, fun j hj hnj => ih.2.2.2 j hj (by omega)⟩
  let a' := fun i : Fin N => if i ∈ visited then a i else last i.val
  let b' := fun i : Fin N => last (i.val + 1)
  have visited_eq (i : Fin N) (hi : i ∈ visited) : a' i = a i ∧ b' i = b i := by
    simp only [a', b', hstep, ite_eq_left hi, and_self]
  have empty_eq (i : Fin N) (hi : i ∉ visited) : a' i = b' i := by
    simp only [a', b', hstep, ite_eq_right hi]
  refine ⟨a', b', visited_eq, empty_eq, ?_, ?_, ?_⟩
  · intro j
    refine ⟨?_, (hlastSpec (j.val + 1)).1⟩
    by_cases hj : j ∈ visited
    · exact (visited_eq j hj).1.symm ▸ ha j hj
    · exact (empty_eq j hj).symm ▸ (hlastSpec (j.val + 1)).1
  · intro j
    by_cases hj : j ∈ visited
    · rw [(visited_eq j hj).1, (visited_eq j hj).2]
      exact ⟨hfirst j hj, hrow j hj, hlast j hj⟩
    · rw [empty_eq j hj]
      exact ⟨(hlastSpec (j.val + 1)).2.1, le_rfl, (hlastSpec (j.val + 1)).2.2.1⟩
  · intro j j' h
    change index (last (j.val + 1)) ≤ index (if j' ∈ visited then a j' else last j'.val)
    rw [h]
    split
    · rename_i hmem
      exact (hlastSpec j'.val).2.2.2 j' hmem le_rfl
    · exact le_rfl

end FPPCurvature
