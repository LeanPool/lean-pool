/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.SparseSum

/-! Sparse coefficient arithmetic with lists, for kernel replay. -/

@[expose] public section

namespace EN.Certificate

/-- Merge two sorted lists of rational pattern terms. -/
def replayMerge {A : Type*} (le : A → A → Bool) : ℕ → List A → List A → List A
  | 0, u, v => u ++ v
  | _ + 1, [], v => v
  | _ + 1, u, [] => u
  | n + 1, a :: u, b :: v =>
    if le a b then a :: replayMerge le n u (b :: v)
    else b :: replayMerge le n (a :: u) v

private theorem replayMerge_perm {A : Type*} (le : A → A → Bool) (n : ℕ) (u v : List A) :
    (replayMerge le n u v).Perm (u ++ v) := by
  induction n generalizing u v with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    cases u with
    | nil => simp [replayMerge]
    | cons a u =>
      cases v with
      | nil => simp [replayMerge]
      | cons b v =>
        unfold replayMerge
        split
        · exact (ih u (b :: v)).cons a
        · exact ((ih (a :: u) v).cons b).trans List.perm_middle.symm

/-- Merge sort with structural fuel for kernel replay. -/
def replaySort {A : Type*} (le : A → A → Bool) : ℕ → List A → List A
  | 0, u => u
  | n + 1, u =>
    let half := u.length / 2
    replayMerge le u.length (replaySort le n (u.take half)) (replaySort le n (u.drop half))

theorem replaySort_perm {A : Type*} (le : A → A → Bool) (n : ℕ) (l : List A) :
    (replaySort le n l).Perm l := by
  induction n generalizing l with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    unfold replaySort
    have he : (l.take (l.length / 2) ++ l.drop (l.length / 2)).Perm l := by
      rw [List.take_append_drop]
    exact (replayMerge_perm le _ _ _).trans (((ih _).append (ih _)).trans he)

variable {K R : Type*} [DecidableEq K] [AddCommMonoid R]

/-- Add a coefficient to the leading term when its key agrees, or add a new head. -/
def combineHead (out : List (K × R)) (term : K × R) : List (K × R) :=
  match out with
  | [] => [term]
  | head :: tail =>
    if head.1 = term.1 then (term.1, head.2 + term.2) :: tail else term :: out

private theorem coefficient_combineHead (p : K) (out : List (K × R)) (term : K × R) :
    sparseCoefficient p (combineHead out term) =
      sparseCoefficient p out + (if term.1 = p then term.2 else 0) := by
  cases out with
  | nil => simp [combineHead, sparseCoefficient]
  | cons head tail =>
    by_cases hk : head.1 = term.1
    · rw [combineHead, ite_eq_left hk]
      by_cases hp : term.1 = p <;> simp [sparseCoefficient, hk, hp, add_right_comm]
    · rw [combineHead, ite_eq_right hk]
      simp only [sparseCoefficient, List.map_cons, List.sum_cons]
      exact add_comm _ _

private theorem coefficient_fold_combineHead (p : K) (out terms : List (K × R)) :
    sparseCoefficient p (terms.foldl combineHead out) =
      sparseCoefficient p out + sparseCoefficient p terms := by
  induction terms generalizing out with
  | nil => simp [sparseCoefficient]
  | cons x xs ih =>
    rw [List.foldl_cons, ih, coefficient_combineHead]
    simp only [sparseCoefficient, List.map_cons, List.sum_cons, add_assoc]

/-- Combine adjacent entries with the same key after sorting. The order is
used to bring equal keys together. The coefficient identity holds for any
comparison supplied to the sort. -/
def replayCollect (le : K → K → Bool) (terms : List (K × R)) : List (K × R) :=
  (replaySort (fun a b => le a.1 b.1) (Nat.log2 terms.length + 1) terms).foldl combineHead []

theorem coefficient_replayCollect (le : K → K → Bool) (terms : List (K × R)) (p : K) :
    sparseCoefficient p (replayCollect le terms) = sparseCoefficient p terms := by
  rw [replayCollect, coefficient_fold_combineHead]
  change 0 + _ = _
  rw [zero_add]
  unfold sparseCoefficient
  exact ((replaySort_perm _ _ terms).map _).sum_eq

/-- Compare two short sparse rows at every key in their combined support. -/
def replayEqualRows [DecidableEq R] (u v : List (K × R)) : Bool :=
  (u ++ v).all fun (p, _) => decide (sparseCoefficient p u = sparseCoefficient p v)

theorem replayEqualRows_sound [DecidableEq R] (u v : List (K × R))
    (h : replayEqualRows u v = true) (p : K) :
    sparseCoefficient p u = sparseCoefficient p v := by
  by_cases hp : ∃ a ∈ u ++ v, a.1 = p
  · obtain ⟨⟨key, c⟩, ha, rfl⟩ := hp
    exact of_decide_eq_true (List.all_eq_true.mp h (key, c) ha)
  · have hz (l : List (K × R)) (hmem : ∀ a ∈ l, a ∈ u ++ v) : sparseCoefficient p l = 0 := by
      unfold sparseCoefficient
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      exact ite_eq_right (fun he => hp ⟨a, hmem a ha, he⟩)
    rw [hz u (fun a ha => List.mem_append_left _ ha),
      hz v (fun a ha => List.mem_append_right _ ha)]

end EN.Certificate
