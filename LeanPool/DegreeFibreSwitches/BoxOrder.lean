/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.BoxRegularDef
public import LeanPool.DegreeFibreSwitches.BoxBasics

/-! # Passing from ordered positions to the two parity classes -/

@[expose] public section
namespace DegreeBox

variable {n : Nat} {c : Caps n} {a : Fin n} {w : List (Fin n)}

/-- A member of a parity class has an occurrence with that prefix parity. -/
private theorem split_occurrence {α : Type} (x : List α) (t : α) :
    (t ∈ evens x → ∃ u v : List α, x = u ++ t :: v ∧ u.length % 2 = 0) ∧
    (t ∈ odds x → ∃ u v : List α, x = u ++ t :: v ∧ u.length % 2 = 1) := by
  induction x with
  | nil => simp
  | cons a x ih =>
    rw [evens_cons, odds_cons]
    constructor
    · intro ht
      rcases List.mem_cons.mp ht with head | tail
      · subst t
        exact ⟨[], x, rfl, rfl⟩
      · obtain ⟨u, v, eq, odd⟩ := ih.2 tail
        refine ⟨a :: u, v, congrArg (List.cons a) eq, ?_⟩
        rw [List.length_cons]
        omega
    · intro ht
      obtain ⟨u, v, eq, even⟩ := ih.1 ht
      refine ⟨a :: u, v, congrArg (List.cons a) eq, ?_⟩
      rw [List.length_cons]
      omega

/-- Deleting the first position exchanges the two classes. The graph in the
edge test remains the full walk throughout this induction. -/
private theorem classes_of_positions (G : Graph n) (x : List (Fin n))
    (h : ∀ (l : List (Fin n)) (s : Fin n) (u : List (Fin n)) (t : Fin n)
      (v : List (Fin n)), x = l ++ s :: (u ++ t :: v) →
        (u.length % 2 = 1 → s ≠ t) ∧
        (u.length % 2 = 0 → s ≠ t → 0 < c (edge s t) → edge s t ∈ G)) :
    (evens x).Nodup ∧ (odds x).Nodup ∧
      ∀ s ∈ evens x, ∀ t ∈ odds x, s ≠ t → 0 < c (edge s t) → edge s t ∈ G := by
  induction x with
  | nil => simp
  | cons a x ih =>
    obtain ⟨he, ho, uses⟩ := ih (by
      intro l s u t v eq
      exact h (a :: l) s u t v (congrArg (List.cons a) eq))
    rw [evens_cons, odds_cons]
    refine ⟨List.nodup_cons.mpr ⟨?_, ho⟩, he, ?_⟩
    · intro ha
      obtain ⟨u, v, eq, odd⟩ := (split_occurrence x a).2 ha
      exact (h [] a u a v (congrArg (List.cons a) eq)).1 odd rfl
    · intro s hs t ht ne cap
      rcases List.mem_cons.mp hs with head | tail
      · subst s
        obtain ⟨u, v, eq, even⟩ := (split_occurrence x t).1 ht
        exact (h [] a u t v (congrArg (List.cons a) eq)).2 even ne cap
      · rw [edge_comm s t] at cap ⊢
        exact uses t ht s tail (Ne.symm ne) cap

/-- Ordered pairs of positions suffice for regularity, with no condition on
the capacity of a diagonal pair when opposite positions have the same label. -/
theorem regular_of_positions
    (h : ∀ (l : List (Fin n)) (s : Fin n) (u : List (Fin n)) (t : Fin n)
      (v : List (Fin n)), a :: w = l ++ s :: (u ++ t :: v) →
        (u.length % 2 = 1 → s ≠ t) ∧
        (u.length % 2 = 0 → s ≠ t → 0 < c (edge s t) → edge s t ∈ walk a w a)) :
    Regular c a w := by
  obtain ⟨he, ho, uses⟩ := classes_of_positions (c := c) (walk a w a) (a :: w) h
  exact ⟨he, ho, uses⟩

end DegreeBox
