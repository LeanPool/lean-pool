/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Replay.RunCollect

public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplayStagedMerge

/-! Collect square coefficients by representative index before expanding
their gluing keys. This avoids normalizing the same key for every pair. -/

@[expose] public section

namespace EN.Certificate

/-- Expand a coefficient at a gluing representative into its pattern keys. -/
def expandOrbitTerms {A : Type*} (keys : A → List PatternKey)
    (terms : List (A × ℚ)) : ReplayTerms :=
  terms.flatMap fun (a, q) => (keys a).map fun key => (key, q)

private theorem sparseCoefficient_scaleKeys (p : PatternKey) (keys : List PatternKey)
    (x y : ℚ) :
    sparseCoefficient p (keys.map fun k => (k, x + y)) =
      sparseCoefficient p (keys.map fun k => (k, x)) +
      sparseCoefficient p (keys.map fun k => (k, y)) := by
  induction keys with
  | nil => simp [sparseCoefficient]
  | cons k rest ih =>
    simp only [List.map_cons, sparseCoefficient, List.sum_cons] at ih ⊢
    rw [ih]
    by_cases hk : k = p <;> simp only [hk, ↓reduceIte] <;> ring

private theorem coefficient_expand_cons {A : Type*} (keys : A → List PatternKey)
    (p : PatternKey) (a : A × ℚ) (terms : List (A × ℚ)) :
    sparseCoefficient p (expandOrbitTerms keys (a :: terms)) =
      sparseCoefficient p ((keys a.1).map fun k => (k, a.2)) +
        sparseCoefficient p (expandOrbitTerms keys terms) := by
  rcases a with ⟨a, q⟩
  simp [expandOrbitTerms, sparseCoefficient]

private theorem coefficient_expand_combine {A : Type*} [DecidableEq A]
    (keys : A → List PatternKey) (p : PatternKey) (out : List (A × ℚ)) (a : A × ℚ) :
    sparseCoefficient p (expandOrbitTerms keys (combineHead out a)) =
      sparseCoefficient p (expandOrbitTerms keys out) +
        sparseCoefficient p ((keys a.1).map fun k => (k, a.2)) := by
  cases out with
  | nil => simp [combineHead, expandOrbitTerms, sparseCoefficient]
  | cons b rest =>
    by_cases h : b.1 = a.1
    · rw [combineHead, ite_eq_left h, coefficient_expand_cons, coefficient_expand_cons,
        sparseCoefficient_scaleKeys, h]
      ring
    · rw [combineHead, ite_eq_right h, coefficient_expand_cons]
      exact add_comm _ _

private theorem coefficient_expand_fold {A : Type*} [DecidableEq A]
    (keys : A → List PatternKey) (p : PatternKey) (out terms : List (A × ℚ)) :
    sparseCoefficient p (expandOrbitTerms keys (terms.foldl combineHead out)) =
      sparseCoefficient p (expandOrbitTerms keys out) +
        sparseCoefficient p (expandOrbitTerms keys terms) := by
  induction terms generalizing out with
  | nil => simp [expandOrbitTerms, sparseCoefficient]
  | cons a rest ih =>
    rw [List.foldl_cons, ih, coefficient_expand_combine, coefficient_expand_cons]
    ring

/-- Grouping terms by representative preserves every expanded coefficient. -/
theorem replayExpand_collect {A : Type*} [DecidableEq A]
    (keys : A → List PatternKey) (le : A → A → Bool) (terms : List (A × ℚ)) :
    ReplayCoefficientsEq (expandOrbitTerms keys terms)
      (expandOrbitTerms keys (RunCollect.replayCollect le terms)) := by
  intro p
  rw [RunCollect.replayCollect, coefficient_expand_fold]
  simp only [expandOrbitTerms, List.flatMap_nil, sparseCoefficient, List.map_nil, List.sum_nil,
    zero_add]
  exact (((RunCollect.replayRunSort_perm _ _ terms).flatMap_right _).map _).sum_eq.symm

private theorem mem_collect_representatives {A : Type*} [DecidableEq A]
    (le : A → A → Bool) (terms : List (A × ℚ)) (a : A) :
    a ∈ (RunCollect.replayCollect le terms).map Prod.fst ↔ a ∈ terms.map Prod.fst := by
  have step (out : List (A × ℚ)) (term : A × ℚ) :
      a ∈ (combineHead out term).map Prod.fst ↔ a ∈ out.map Prod.fst ∨ a = term.1 := by
    cases out with
    | nil => simp [combineHead]
    | cons head rest =>
      by_cases h : head.1 = term.1 <;> simp [combineHead, h] <;> tauto
  have fold (xs out : List (A × ℚ)) :
      a ∈ (xs.foldl combineHead out).map Prod.fst ↔
        a ∈ out.map Prod.fst ∨ a ∈ xs.map Prod.fst := by
    induction xs generalizing out with
    | nil => simp
    | cons x rest ih =>
      simp only [List.foldl_cons, ih, step, List.map_cons, List.mem_cons]
      tauto
  rw [RunCollect.replayCollect, fold]
  simp only [List.map_nil, List.not_mem_nil, false_or]
  exact ((RunCollect.replayRunSort_perm _ _ _).map Prod.fst).mem_iff

private theorem mem_expandOrbitTerms {A : Type*} (keys : A → List PatternKey)
    (terms : List (A × ℚ)) (p : PatternKey) :
    p ∈ (expandOrbitTerms keys terms).map Prod.fst ↔
      ∃ a ∈ terms.map Prod.fst, p ∈ keys a := by
  simp only [expandOrbitTerms, List.map_flatMap, List.map_map, Function.comp_def,
    List.mem_flatMap]
  constructor
  · rintro ⟨term, ht, hp⟩
    exact ⟨term.1, List.mem_map.mpr ⟨term, ht, rfl⟩, by simpa using hp⟩
  · rintro ⟨a, ha, hp⟩
    obtain ⟨term, ht, rfl⟩ := List.mem_map.mp ha
    exact ⟨term, ht, by simpa using hp⟩

/-- Grouping representatives also preserves keys with coefficient zero. -/
theorem replayExpand_sameKeys {A : Type*} [DecidableEq A]
    (keys : A → List PatternKey) (le : A → A → Bool) (terms : List (A × ℚ)) :
    ReplaySameKeys (expandOrbitTerms keys terms)
      (expandOrbitTerms keys (RunCollect.replayCollect le terms)) := by
  intro p
  simp only [mem_expandOrbitTerms, mem_collect_representatives]

/-- A slice of the square matrix with each entry labelled by its representative. -/
def orbitTermsSlice {n : ℕ} {A : Type*} (q : Fin n → Fin n → ℚ)
    (orbit : Fin n → Fin n → A) (start count : ℕ) (h : start + count ≤ n) : List (A × ℚ) :=
  (List.ofFn (fun i : Fin count => (⟨start + i.val, by have := i.isLt; omega⟩ : Fin n))).flatMap
    fun i => (List.finRange n).map fun j => (orbit i j, q i j)

theorem expandOrbitTerms_slice {n : ℕ} {A : Type*}
    (q : Fin n → Fin n → ℚ) (orbit : Fin n → Fin n → A) (keys : A → List PatternKey)
    (start count : ℕ) (h : start + count ≤ n) :
    expandOrbitTerms keys (orbitTermsSlice q orbit start count h) =
      replayBlockTermsSlice q (fun i j => keys (orbit i j)) start count h := by
  simp only [expandOrbitTerms, orbitTermsSlice, replayBlockTermsSlice,
    List.flatMap_assoc, List.flatMap_map]

end EN.Certificate
