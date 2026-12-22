/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.SparseRows
public import LeanPool.ErdosNesetril.Certificate.SparseDensity

/-! Sparse arithmetic in the exact certificate. The semantics commute
with addition and scaling of coefficient tables. -/

@[expose] public section

namespace EN.Certificate

open scoped BigOperators

/-- A sparse map storing one rational coefficient per canonical pattern key. -/
abbrev CoefficientTable := Std.HashMap PatternKey ℚ

/-- The coefficient of a canonical pattern, read from a sparse table. -/
def coefficient (m : CoefficientTable) (K : Pattern) : ℚ := m.getD (serialize K) 0

/-- The evaluation of a coefficient table on a real density vector. -/
noncomputable def evaluate (m : CoefficientTable) (t : Pattern → ℝ) : ℝ :=
  ∑ K, (coefficient m K : ℝ) * t K

/-- Add a rational multiple of one table to another. -/
def addScaledTable (m : CoefficientTable) (q : ℚ) (n : CoefficientTable) : CoefficientTable :=
  (n.toList.map fun (k, c) => (k, q * c)).foldl addSparseTerm m

theorem sparseCoefficient_scale {K : Type*} [DecidableEq K] (p : K) (q : ℚ) (l : List (K × ℚ)) :
    sparseCoefficient p (l.map fun (k, c) => (k, q * c)) = q * sparseCoefficient p l := by
  induction l with
  | nil => simp [sparseCoefficient]
  | cons a l ih =>
    simp only [List.map_cons, sparseCoefficient, List.sum_cons] at *
    rw [ih, mul_add]
    by_cases h : a.1 = p <;> simp [h]

theorem coefficient_addScaledTable (m n : CoefficientTable) (q : ℚ) (K : Pattern) :
    coefficient (addScaledTable m q n) K = coefficient m K + q * coefficient n K := by
  simp only [coefficient, addScaledTable, getD_foldSparse, sparseCoefficient_scale,
    sparseCoefficient_toList]

theorem evaluate_addScaledTable (m n : CoefficientTable) (q : ℚ) (t : Pattern → ℝ) :
    evaluate (addScaledTable m q n) t = evaluate m t + (q : ℝ) * evaluate n t := by
  simp only [evaluate, coefficient_addScaledTable, Rat.cast_add, Rat.cast_mul,
    add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]

@[simp]
theorem evaluate_empty (t : Pattern → ℝ) : evaluate ∅ t = 0 := by
  simp [evaluate, coefficient]

theorem coefficient_foldScaled (m : CoefficientTable) (ts : List (ℚ × CoefficientTable))
    (K : Pattern) :
    coefficient (ts.foldl (fun out (q, n) => addScaledTable out q n) m) K =
      coefficient m K + (ts.map fun (q, n) => q * coefficient n K).sum := by
  induction ts generalizing m with
  | nil => simp
  | cons a ts ih =>
    rw [List.foldl_cons, ih, coefficient_addScaledTable]
    simp [add_assoc]

theorem evaluate_foldScaled (m : CoefficientTable) (ts : List (ℚ × CoefficientTable))
    (t : Pattern → ℝ) :
    evaluate (ts.foldl (fun out (q, n) => addScaledTable out q n) m) t =
      evaluate m t + (ts.map fun (q, n) => (q : ℝ) * evaluate n t).sum := by
  induction ts generalizing m with
  | nil => simp
  | cons a ts ih =>
    rw [List.foldl_cons, ih, evaluate_addScaledTable]
    simp [add_assoc]

/-- Transfer an integer sparse row into the rational coefficient ring. -/
def rowTable (row : DegreeRow) : CoefficientTable :=
  (row.toList.map fun (k, c) => (k, (c : ℚ))).foldl addSparseTerm ∅

theorem getD_rowTable (row : DegreeRow) (p : PatternKey) :
    (rowTable row).getD p 0 = ((sparseCoefficient p row.toList : ℤ) : ℚ) := by
  unfold rowTable
  rw [getD_sparseSum]
  generalize row.toList = l
  induction l with
  | nil => simp [sparseCoefficient]
  | cons x xs ih =>
    simp only [List.map_cons, sparseCoefficient, List.sum_cons] at *
    rw [ih, Int.cast_add]
    by_cases h : x.1 = p <;> simp [h]

end EN.Certificate
