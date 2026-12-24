/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitCoefficients.ZipColumns
public import LeanPool.ErdosNesetril.Certificate.ReplayUpperBlock

/-! Check coefficients aggregated over the orbits of flag representatives. -/

@[expose] public section

open scoped BigOperators

namespace EN.Certificate.UpperOrbit

/-- The coefficient contributed by a cell when the lower triangle is accounted for by symmetry. -/
def weighted {n : ℕ} (q : Fin n → Fin n → ℚ) (i j : Fin n) : ℚ :=
  if i = j then q i j else q i j + q i j

/-- The weighted pattern terms obtained by collecting the upper-triangular flag pairs. -/
def upperTerms {n : ℕ} (q : Fin n → Fin n → ℚ)
    (keys : Fin n → Fin n → List PatternKey) : ReplayTerms :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter fun j => decide (i ≤ j)).flatMap fun j =>
      (keys i j).map fun k => (k, weighted q i j)

private theorem sum_finRange {M : Type*} [AddCommMonoid M] {n : ℕ} (f : Fin n → M) :
    ((List.finRange n).map f).sum = ∑ i, f i := by
  classical
  have h : (List.finRange n).toFinset = Finset.univ := by
    ext i
    simp
  rw [← h]
  exact (List.sum_toFinset f (List.nodup_finRange n)).symm

private theorem sum_after_filter {A M : Type*} [AddCommMonoid M]
    (xs : List A) (P : A → Prop) [DecidablePred P] (f : A → M) :
    ((xs.filter fun x => decide (P x)).map f).sum =
    (xs.map fun x => if P x then f x else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : P x <;> simp [h, ih]

private theorem sum_triangle {A : Type*} [Fintype A] [LinearOrder A]
    (f : A → A → ℚ) (hs : ∀ i j, f i j = f j i) :
    (∑ i, ∑ j, f i j) =
    ∑ i, ∑ j, if i ≤ j then (if i = j then f i j else f i j + f i j) else 0 := by
  classical
  calc
    _ = (∑ i, ∑ j, if i ≤ j then f i j else 0) +
          (∑ i, ∑ j, if j < i then f i j else 0) := by
      simp only [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : i ≤ j
      · simp [h, not_lt_of_ge h]
      · simp [h, lt_of_not_ge h]
    _ = (∑ i, ∑ j, if i ≤ j then f i j else 0) +
          (∑ i, ∑ j, if i < j then f i j else 0) := by
      congr 1
      calc
        _ = ∑ j, ∑ i, if j < i then f i j else 0 := Finset.sum_comm
        _ = _ := by simp only [hs]
    _ = _ := by
      simp only [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h, h.le, h.ne]
      · simp
      · simp [not_le_of_gt h, not_lt_of_ge h.le]

private theorem coefficient_double (p : PatternKey) (keys : List PatternKey) (q : ℚ) :
    sparseCoefficient p (keys.map fun k => (k, q + q)) =
      sparseCoefficient p (keys.map fun k => (k, q)) +
        sparseCoefficient p (keys.map fun k => (k, q)) := by
  induction keys with
  | nil => simp [sparseCoefficient]
  | cons k keys ih =>
    simp only [List.map_cons, sparseCoefficient, List.sum_cons] at ih ⊢
    rw [ih]
    by_cases h : k = p <;> simp only [h, ↓reduceIte] <;> ring

theorem coefficientsEq {n : ℕ} (q : Fin n → Fin n → ℚ)
    (keys : Fin n → Fin n → List PatternKey) (hq : ∀ i j, q i j = q j i) :
    ReplayCoefficientsEq (replayBlockTerms q (reflectUpperKeys keys)) (upperTerms q keys) := by
  intro p
  let f (i j : Fin n) := sparseCoefficient p ((reflectUpperKeys keys i j).map fun k => (k, q i j))
  have hkeys (i j : Fin n) : reflectUpperKeys keys i j = reflectUpperKeys keys j i := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [reflectUpperKeys, h.le, not_le_of_gt h]
    · rfl
    · simp [reflectUpperKeys, h.le, not_le_of_gt h]
  have hf (i j : Fin n) : f i j = f j i := by
    dsimp only [f]
    rw [hkeys i j, hq i j]
  change sparseCoefficient p (replayBlockTerms q (reflectUpperKeys keys)) = _
  simp only [replayBlockTerms, upperTerms, sparseCoefficient_flatMap, sum_after_filter,
    sum_finRange]
  change (∑ i, ∑ j, f i j) = _
  rw [sum_triangle f hf]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i ≤ j
  · simp only [hij, ↓reduceIte, f, reflectUpperKeys, weighted]
    by_cases h : i = j <;> simp [h, coefficient_double]
  · simp [hij]

theorem sameKeys {n : ℕ} (q : Fin n → Fin n → ℚ)
    (keys : Fin n → Fin n → List PatternKey) :
    ReplaySameKeys (replayBlockTerms q (reflectUpperKeys keys)) (upperTerms q keys) := by
  intro p
  simp only [replayBlockTerms, upperTerms, List.map_flatMap, List.map_map, Function.comp_def,
    List.mem_flatMap, List.mem_finRange, true_and, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨i, j, hp⟩
    by_cases h : i ≤ j
    · exact ⟨i, j, h, by simpa [reflectUpperKeys, h] using hp⟩
    · exact ⟨j, i, le_of_not_ge h, by simpa [reflectUpperKeys, h] using hp⟩
  · rintro ⟨i, j, h, hp⟩
    exact ⟨i, j, by simpa [reflectUpperKeys, h] using hp⟩

private theorem upperIndicesEq {n : ℕ} (i : Fin n) :
    (List.finRange n).filter (fun j => decide (i ≤ j)) =
      List.ofFn (fun j : Fin (n - i.val) =>
        (⟨i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩ : Fin n)) := by
  have htake : ((List.finRange n).take i.val).filter (fun j => decide (i ≤ j)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    rintro j hj h
    rcases List.mem_take_iff_getElem.mp hj with ⟨k, hk, rfl⟩
    have hle : i.val ≤ k := by simpa [Fin.le_def] using of_decide_eq_true h
    simp only [List.length_finRange] at hk
    omega
  have hdrop : ((List.finRange n).drop i.val).filter (fun j => decide (i ≤ j)) =
      (List.finRange n).drop i.val := by
    apply List.filter_eq_self.mpr
    rintro j hj
    rcases List.mem_drop_iff_getElem.mp hj with ⟨k, hk, rfl⟩
    apply decide_eq_true
    simp [Fin.le_def]
  calc
    _ = ((List.finRange n).take i.val ++ (List.finRange n).drop i.val).filter
          (fun j => decide (i ≤ j)) := congrArg _ (List.take_append_drop _ _).symm
    _ = (List.finRange n).drop i.val := by rw [List.filter_append, htake, hdrop, List.nil_append]
    _ = _ := by
      apply List.ext_getElem
      · simp
      · intro k h₁ h₂
        apply Fin.ext
        simp [List.getElem_drop]

/-- Collect the terms for one consecutive range of upper-triangular orbit rows. -/
def upperOrbitTermsSlice {n : ℕ} {A : Type*} (q : Fin n → Fin n → ℚ)
    (orbit : Fin n → Fin n → A) (start count : ℕ) (h : start + count ≤ n) :
    List (A × ℚ) :=
  (List.ofFn (fun i : Fin count => (⟨start + i.val, by have := i.isLt; omega⟩ : Fin n))).flatMap
    fun i => orbitRowSlice (weighted q) orbit i i.val (n - i.val) (by have := i.isLt; omega)

theorem upperOrbitTermsSlice_one {n : ℕ} {A : Type*} (q : Fin n → Fin n → ℚ)
    (orbit : Fin n → Fin n → A) (i : Fin n) :
    upperOrbitTermsSlice q orbit i.val 1 (by have := i.isLt; omega) =
      orbitRowSlice (weighted q) orbit i i.val (n - i.val) (by have := i.isLt; omega) := by
  simp [upperOrbitTermsSlice, List.ofFn_succ, Fin.eta]

theorem upperOrbitTermsSlice_append {n : ℕ} {A : Type*} (q : Fin n → Fin n → ℚ)
    (orbit : Fin n → Fin n → A) (start count rest : ℕ) (h : start + (count + rest) ≤ n) :
    upperOrbitTermsSlice q orbit start (count + rest) h =
      upperOrbitTermsSlice q orbit start count (by omega) ++
        upperOrbitTermsSlice q orbit (start + count) rest (by omega) := by
  unfold upperOrbitTermsSlice
  rw [List.ofFn_add]
  simp only [List.flatMap_append, Fin.val_castLE, Fin.val_natAdd, Nat.add_assoc]

theorem expandUpperSlice_append {n : ℕ} {A : Type*} (q : Fin n → Fin n → ℚ)
    (orbit : Fin n → Fin n → A) (keys : A → List PatternKey)
    (start count rest : ℕ) (h : start + (count + rest) ≤ n) :
    expandOrbitTerms keys (upperOrbitTermsSlice q orbit start (count + rest) h) =
      expandOrbitTerms keys (upperOrbitTermsSlice q orbit start count (by omega)) ++
        expandOrbitTerms keys (upperOrbitTermsSlice q orbit (start + count) rest (by omega)) := by
  rw [upperOrbitTermsSlice_append]
  exact List.flatMap_append

theorem expandUpperSlice_full {n : ℕ} {A : Type*} (q : Fin n → Fin n → ℚ)
    (orbit : Fin n → Fin n → A) (orbitKeys : A → List PatternKey)
    (keys : Fin n → Fin n → List PatternKey)
    (hkeys : ∀ i j, i ≤ j → keys i j = orbitKeys (orbit i j)) :
    expandOrbitTerms orbitKeys (upperOrbitTermsSlice q orbit 0 n (by omega)) =
      upperTerms q keys := by
  simp only [expandOrbitTerms, upperOrbitTermsSlice, upperTerms,
    Nat.zero_add, Fin.eta, List.finRange, List.flatMap_assoc]
  apply List.flatMap_congr
  intro i hi
  have hmap : orbitRowSlice (weighted q) orbit i i.val (n - i.val)
      (by have := i.isLt; omega) =
      ((List.finRange n).filter fun j => decide (i ≤ j)).map
        (fun j => (orbit i j, weighted q i j)) := by
    rw [upperIndicesEq i, List.map_ofFn]
    rfl
  rw [hmap, List.flatMap_map]
  apply List.flatMap_congr
  intro j hj
  have hij := of_decide_eq_true (List.mem_filter.mp hj).2
  simp [hkeys i j hij]

theorem weightedOrbitRowSlice_eq_zip {n : ℕ} {A : Type*} (q : Fin n → Fin n → ℚ)
    (orbit : Fin n → Fin n → A) (i : Fin n) (row : List ℤ) (denominator : ℚ)
    (start count : ℕ) (h : start + count ≤ n) (hrow : start + count ≤ row.length)
    (hq : ∀ j : Fin n, q i j = ((row[j.val]?.getD 0 : ℤ) : ℚ) / denominator) :
    orbitRowSlice (weighted q) orbit i start count h =
      (orbitRowSliceZip (fun i j => (orbit i j, decide (i = j))) i row denominator start count
        h).map
        (fun ((a, diagonal), v) => (a, if diagonal then v else v + v)) := by
  rw [← orbitRowSlice_eq_zip q _ i row denominator start count h hrow hq]
  simp [orbitRowSlice, List.map_ofFn, Function.comp_def, weighted]


end EN.Certificate.UpperOrbit
