/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.Probability.HasLaw
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.Grid
public import Mathlib.Data.List.Dedup
public import Mathlib.Data.Finset.Card

/-!
# Helpers for `sparse_path`: travel of lists of sites

The cost of a list `l` of sites started from `a` is the sum of the `ℓ¹` distances of successive
sites, `travel a l` (written with `List.zipWith`). We prove:
the recursion `travel a (x :: l) = dist1 x a + travel x l`; the triangle inequality
`travel a l ≤ dist1 a x + travel x l`; monotonicity along sublists (deleting sites does not
increase the travel); a list of distinct sites has length at most `travel + 1`; and the support of
a walk in the grid has travel equal to its length.
-/

@[expose] public section

namespace AhlbergHoffman.Strict.Improvement.SparsePathAux

/-- The `ℓ¹` distance on `ℤ²`. -/
def dist1 (a b : ℤ × ℤ) : ℤ := |a.1 - b.1| + |a.2 - b.2|

/-- The travel of a list of sites started from `a`: the sum of the successive `ℓ¹` distances. -/
def travel (a : ℤ × ℤ) (l : List (ℤ × ℤ)) : ℤ :=
  (List.zipWith (fun a b : ℤ × ℤ => |a.1 - b.1| + |a.2 - b.2|) l (a :: l)).sum

theorem dist1_nonneg (a b : ℤ × ℤ) : 0 ≤ dist1 a b := by
  unfold dist1
  positivity

theorem dist1_comm (a b : ℤ × ℤ) : dist1 a b = dist1 b a := by
  unfold dist1
  rw [abs_sub_comm a.1, abs_sub_comm a.2]

theorem dist1_self (a : ℤ × ℤ) : dist1 a a = 0 := by
  simp [dist1]

theorem dist1_triangle (a b c : ℤ × ℤ) : dist1 a c ≤ dist1 a b + dist1 b c := by
  unfold dist1
  have h1 := abs_sub_le a.1 b.1 c.1
  have h2 := abs_sub_le a.2 b.2 c.2
  linarith

theorem one_le_dist1 {a b : ℤ × ℤ} (h : a ≠ b) : 1 ≤ dist1 a b := by
  unfold dist1
  by_contra hlt
  apply h
  rcases abs_cases (a.1 - b.1) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases abs_cases (a.2 - b.2) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    exact Prod.ext (by omega) (by omega)

@[simp] theorem travel_nil (a : ℤ × ℤ) : travel a [] = 0 := by
  simp [travel]

theorem travel_cons (a x : ℤ × ℤ) (l : List (ℤ × ℤ)) :
    travel a (x :: l) = dist1 x a + travel x l := by
  simp [travel, dist1]

theorem travel_nonneg (a : ℤ × ℤ) (l : List (ℤ × ℤ)) : 0 ≤ travel a l := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
    rw [travel_cons]
    exact add_nonneg (dist1_nonneg _ _) (ih x)

/-- Starting from `a` costs at most the distance to `x` plus the travel started from `x`. -/
theorem travel_le_dist1_add (a x : ℤ × ℤ) (l : List (ℤ × ℤ)) :
    travel a l ≤ dist1 a x + travel x l := by
  cases l with
  | nil => simpa using dist1_nonneg a x
  | cons y l =>
    rw [travel_cons, travel_cons]
    have h1 := dist1_triangle y x a
    have h2 := dist1_comm x a
    have h3 := dist1_comm a x
    linarith

/-- Deleting sites from a list does not increase its travel. -/
theorem travel_mono {l' l : List (ℤ × ℤ)} (h : l'.Sublist l) : ∀ a, travel a l' ≤ travel a l := by
  induction h with
  | slnil => intro a; simp
  | @cons l₁ l₂ x h ih =>
    intro a
    rw [travel_cons]
    have h1 := travel_le_dist1_add a x l₁
    have h2 := ih x
    have h3 := dist1_comm x a
    linarith
  | cons_cons x h ih =>
    intro a
    rw [travel_cons, travel_cons]
    have := ih x
    linarith

/-- A list of distinct sites not containing the start has length at most its travel. -/
theorem length_le_travel_of_not_mem (l : List (ℤ × ℤ)) (hl : l.Nodup) :
    ∀ a, a ∉ l → (l.length : ℤ) ≤ travel a l := by
  induction l with
  | nil => intro a _; simp
  | cons x l ih =>
    intro a ha
    rw [List.nodup_cons] at hl
    have hax : x ≠ a := fun h => ha (h ▸ List.mem_cons_self)
    have h1 := one_le_dist1 hax
    have h2 := ih hl.2 x hl.1
    rw [travel_cons, List.length_cons]
    push_cast
    linarith

/-- A list of distinct sites has length at most its travel plus one. -/
theorem length_le_travel_add_one (l : List (ℤ × ℤ)) (hl : l.Nodup) (a : ℤ × ℤ) :
    (l.length : ℤ) ≤ travel a l + 1 := by
  cases l with
  | nil => simp
  | cons x l =>
    rw [List.nodup_cons] at hl
    have h2 := length_le_travel_of_not_mem l hl.2 x hl.1
    rw [travel_cons, List.length_cons]
    push_cast
    have h3 := dist1_nonneg x a
    linarith

/-- The number of distinct sites of a list is at most its travel plus one. -/
theorem card_toFinset_le (l : List (ℤ × ℤ)) (a : ℤ × ℤ) :
    (l.toFinset.card : ℤ) ≤ travel a l + 1 := by
  rw [List.card_toFinset]
  have h1 := length_le_travel_add_one l.dedup (List.nodup_dedup l) a
  have h2 := travel_mono (List.dedup_sublist l) a
  linarith

/-- Neighbours in the grid are at `ℓ¹` distance one. -/
theorem dist1_of_adj {a b : ℤ × ℤ} (h : AhlbergHoffman.grid.Adj a b) : dist1 a b = 1 := by
  simp only [AhlbergHoffman.grid, SimpleGraph.fromRel_adj] at h
  obtain ⟨-, h | h⟩ := h <;>
  · rcases h with h | h <;>
    · subst h
      simp [dist1]

/-- The travel of the support of a walk in the grid is the distance from its start to `a` plus its
length. -/
theorem travel_support {u v : ℤ × ℤ} (γ : AhlbergHoffman.grid.Walk u v) :
    ∀ a, travel a γ.support = dist1 u a + γ.length := by
  induction γ with
  | nil => intro a; simp [travel_cons]
  | @cons u w v h p ih =>
    intro a
    rw [SimpleGraph.Walk.support_cons, travel_cons, ih, SimpleGraph.Walk.length_cons,
      dist1_comm w u, dist1_of_adj h]
    push_cast
    ring

end AhlbergHoffman.Strict.Improvement.SparsePathAux
