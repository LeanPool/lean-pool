/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayStagedMerge

/-! Split ordered coefficient runs and relate the calculation to a list permutation. -/

/- A variant of ReplaySparse for the closed pattern tables. The preservation
   proofs below follow ReplaySparse and ReplayStagedMerge. The permutation
   theorem applies for every comparison and every depth. -/
@[expose] public section
namespace EN.Certificate.RunCollect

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

/-- Consume up to 2^depth elements and return the sorted prefix and unused suffix.
    The two recursive calls pass the suffix on directly. -/
def replayTakeRuns {A : Type*} (le : A → A → Bool) :
    ℕ → List A → List A × List A
  | 0, [] => ([], [])
  | 0, a :: t => ([a], t)
  | _ + 1, [] => ([], [])
  | n + 1, a :: t =>
    let l := replayTakeRuns le n (a :: t)
    let r := replayTakeRuns le n l.2
    (replayMerge le (2 ^ (n+1)) l.1 r.1, r.2)

theorem replayTakeRuns_perm {A : Type*} (le : A → A → Bool) (n : ℕ) (xs : List A) :
    ((replayTakeRuns le n xs).1 ++ (replayTakeRuns le n xs).2).Perm xs := by
  induction n generalizing xs with
  | zero => cases xs <;> exact List.Perm.refl _
  | succ n ih =>
    cases xs with
    | nil => exact List.Perm.refl _
    | cons a t =>
      let l := replayTakeRuns le n (a :: t)
      let r := replayTakeRuns le n l.2
      change (replayMerge le (2 ^ (n+1)) l.1 r.1 ++ r.2).Perm (a :: t)
      refine ((replayMerge_perm le _ _ _).append_right _).trans ?_
      rw [List.append_assoc]
      exact ((ih l.2).append_left l.1).trans (ih (a :: t))

/-- Keep any unused tail, even for insufficient depth. -/
def replayRunSort {A : Type*} (le : A → A → Bool) (n : ℕ) (xs : List A) : List A :=
  let runs := replayTakeRuns le n xs
  runs.1 ++ runs.2

theorem replayRunSort_perm {A : Type*} (le : A → A → Bool) (n : ℕ) (xs : List A) :
    (replayRunSort le n xs).Perm xs := replayTakeRuns_perm le n xs

section
variable {K R : Type*} [DecidableEq K] [AddCommMonoid R]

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
  (replayRunSort (fun a b => le a.1 b.1) (Nat.log2 terms.length + 1) terms).foldl combineHead []

theorem coefficient_replayCollect (le : K → K → Bool) (terms : List (K × R)) (p : K) :
    sparseCoefficient p (replayCollect le terms) = sparseCoefficient p terms := by
  rw [replayCollect, coefficient_fold_combineHead]
  change 0 + _ = _
  rw [zero_add]
  unfold sparseCoefficient
  exact ((replayRunSort_perm _ _ terms).map _).sum_eq

end

theorem replayCoefficientsEq_collect (le : PatternKey → PatternKey → Bool) (u rows : ReplayTerms)
    (h : replayCollect le u = rows) : ReplayCoefficientsEq u rows := by
  intro p
  rw [← h, coefficient_replayCollect]

private theorem mem_combineHead_keys (out : ReplayTerms) (term : PatternKey × ℚ) (p : PatternKey) :
    p ∈ (combineHead out term).map Prod.fst ↔ p ∈ out.map Prod.fst ∨ p = term.1 := by
  cases out with
  | nil => simp [combineHead]
  | cons head rest =>
    by_cases he : head.1 = term.1 <;> simp [combineHead, he] <;> tauto

private theorem mem_foldl_combineHead_keys (terms out : ReplayTerms) (p : PatternKey) :
    p ∈ (terms.foldl combineHead out).map Prod.fst ↔ p ∈ out.map Prod.fst ∨ p ∈ terms.map
      Prod.fst := by
  induction terms generalizing out with
  | nil => simp
  | cons term terms ih =>
    simp only [List.foldl_cons, ih, mem_combineHead_keys, List.map_cons, List.mem_cons]
    tauto

theorem mem_replayCollect_keys (le : PatternKey → PatternKey → Bool) (u : ReplayTerms) (p :
    PatternKey) :
    p ∈ (replayCollect le u).map Prod.fst ↔ p ∈ u.map Prod.fst := by
  rw [replayCollect, mem_foldl_combineHead_keys]
  simp only [List.map_nil, List.not_mem_nil, false_or]
  exact ((replayRunSort_perm _ _ _).map Prod.fst).mem_iff

theorem replaySameKeys_collect (le : PatternKey → PatternKey → Bool) (u rows : ReplayTerms)
    (h : replayCollect le u = rows) : ReplaySameKeys u rows :=
  fun p => h ▸ (mem_replayCollect_keys le u p).symm

end EN.Certificate.RunCollect
