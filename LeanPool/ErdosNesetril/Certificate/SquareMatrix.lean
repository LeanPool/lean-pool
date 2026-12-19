/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.LinearTables
public import LeanPool.ErdosNesetril.Certificate.Combine

/-! Assemble the rational positive semidefinite matrix of each flag block
from the sparse integer vectors supplied in the certificate. -/

@[expose] public section

namespace EN.Certificate

open scoped BigOperators

/-- A sparse table of rational coefficients keyed by matrix coordinates. -/
abbrev SquareTable := Std.HashMap (ℕ × ℕ) ℚ

/-- The matrix coefficient contributions of one square vector. -/
def vectorTerms (q : ℚ) (v : Array (ℕ × ℤ)) : List ((ℕ × ℕ) × ℚ) :=
  v.toList.flatMap fun (i, x) =>
    v.toList.map fun (j, y) => ((i, j), q * (x : ℚ) * (y : ℚ))

/-- Collect the matrix coefficients of all vectors in a weighted square. -/
def squareTerms (sq : WeightedSquares) : List ((ℕ × ℕ) × ℚ) :=
  sq.vectors.toList.flatMap (vectorTerms sq.weight)

/-- Collect the matrix coefficients of the squares in a certificate block. -/
def blockTerms (block : CertificateBlock) : List ((ℕ × ℕ) × ℚ) :=
  block.squares.toList.flatMap squareTerms

/-- Sum the rational outer products in one certificate block. -/
def squareTable (block : CertificateBlock) : SquareTable :=
  (blockTerms block).foldl addSparseTerm ∅

private theorem sparseCoefficient_append {K R : Type*} [DecidableEq K] [AddCommMonoid R]
    (p : K) (u v : List (K × R)) :
    sparseCoefficient p (u ++ v) = sparseCoefficient p u + sparseCoefficient p v := by
  simp [sparseCoefficient, List.sum_append]

theorem sparseCoefficient_flatMap {K A R : Type*} [DecidableEq K] [AddCommMonoid R]
    (p : K) (l : List A) (f : A → List (K × R)) :
    sparseCoefficient p (l.flatMap f) = (l.map fun x => sparseCoefficient p (f x)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, sparseCoefficient_append, List.map_cons, List.sum_cons, ih]

private theorem sparseCoefficient_lift (p : ℕ) (v : List (ℕ × ℤ)) :
    sparseCoefficient p (v.map fun (i, x) => (i, (x : ℚ))) =
      ((sparseCoefficient p v : ℤ) : ℚ) := by
  induction v with
  | nil => simp [sparseCoefficient]
  | cons x xs ih =>
    simp only [List.map_cons, sparseCoefficient, List.sum_cons] at *
    rw [ih, Int.cast_add]
    by_cases h : x.1 = p <;> simp [h]

private theorem vectorTerms_coefficient (q : ℚ) (v : Array (ℕ × ℤ)) (i j : ℕ) :
    sparseCoefficient (i, j) (vectorTerms q v) =
      q * (sparseCoefficient i v.toList : ℤ) * (sparseCoefficient j v.toList : ℤ) := by
  unfold vectorTerms
  let l := v.toList
  have hl (a : ℕ × ℤ) :
      sparseCoefficient (i, j) (l.map fun (b, y) => ((a.1, b), q * (a.2 : ℚ) * (y : ℚ))) =
        if a.1 = i then q * (a.2 : ℚ) * (sparseCoefficient j l : ℤ) else 0 := by
    induction l with
    | nil => simp [sparseCoefficient]
    | cons x xs ih =>
      simp only [List.map_cons, sparseCoefficient, List.sum_cons, Prod.mk.injEq] at *
      rw [ih, Int.cast_add]
      by_cases hi : a.1 = i <;> by_cases hj : x.1 = j <;> simp [hi, hj, mul_add]
  rw [sparseCoefficient_flatMap]
  have he (a : ℕ × ℤ) :
      sparseCoefficient (i, j) (l.map fun (b, y) => ((a.1, b), q * (a.2 : ℚ) * (y : ℚ))) =
        (q * (sparseCoefficient j l : ℤ)) * (if a.1 = i then (a.2 : ℚ) else 0) := by
    rw [hl]
    split <;> ring
  change (l.map fun a => sparseCoefficient (i, j)
    (l.map fun (b, y) => ((a.1, b), q * (a.2 : ℚ) * (y : ℚ)))).sum = _
  simp_rw [he]
  have hmul (xs : List (ℕ × ℤ)) (r : ℚ) :
      (xs.map fun a => r * (if a.1 = i then (a.2 : ℚ) else 0)).sum =
        r * (xs.map fun a => if a.1 = i then (a.2 : ℚ) else 0).sum := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]
  rw [hmul]
  have hsum :
      (l.map fun a => if a.1 = i then (a.2 : ℚ) else 0).sum =
        ((sparseCoefficient i l : ℤ) : ℚ) := by
    rw [← sparseCoefficient_lift i l]
    simp [sparseCoefficient, List.map_map, Function.comp_def]
  rw [hsum]
  ring

/-- The assembled matrix has exactly the coefficients of the input
outer products. -/
theorem squareTable_coefficient (block : CertificateBlock) (i j : ℕ) :
    (squareTable block).getD (i, j) 0 =
      (block.squares.toList.map fun sq =>
        (sq.vectors.toList.map fun v => sq.weight * (sparseCoefficient i v.toList : ℤ) *
          (sparseCoefficient j v.toList : ℤ)).sum).sum := by
  simp only [squareTable, getD_sparseSum, blockTerms, squareTerms, sparseCoefficient_flatMap,
    vectorTerms_coefficient]

private theorem sum_list_sum {I : Type*} [Fintype I] {A : Type*} (xs : List A) (f : A → I → ℝ) :
    (∑ i, (xs.map fun a => f a i).sum) = (xs.map fun a => ∑ i, f a i).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

private theorem list_cast_sum (xs : List ℚ) : ((xs.sum : ℚ) : ℝ) = (xs.map (↑)).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih]

private theorem list_sum_mul {A : Type*} (xs : List A) (f : A → ℝ) (q : ℝ) :
    (xs.map f).sum * q = (xs.map fun a => f a * q).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [add_mul, ih]

/-- Contracting the assembled rational matrix against a positive
semidefinite flag density matrix gives a nonnegative real value. -/
theorem squareTable_nonneg (block : CertificateBlock) (M : Matrix (Fin block.flags.size) (Fin
    block.flags.size) ℝ)
    (hM : M.PosSemidef) (hweights : ∀ s ∈ block.squares.toList, 0 ≤ s.weight) :
    0 ≤ ∑ i : Fin block.flags.size, ∑ j : Fin block.flags.size,
      ((squareTable block).getD (i.val, j.val) 0 : ℝ) * M i j := by
  have he (i j : Fin block.flags.size) :
      ((squareTable block).getD (i.val, j.val) 0 : ℝ) * M i j =
        (block.squares.toList.map fun sq =>
          (sq.vectors.toList.map fun v =>
            (sq.weight : ℝ) * ((sparseCoefficient i.val v.toList : ℤ) : ℝ) *
              ((sparseCoefficient j.val v.toList : ℤ) : ℝ) * M i j).sum).sum := by
    rw [squareTable_coefficient, list_cast_sum]
    simp only [List.map_map, Function.comp_def, list_sum_mul]
    apply congrArg List.sum
    apply List.map_congr_left
    intro sq _
    rw [list_cast_sum, list_sum_mul, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro v _
    simp [Rat.cast_mul]
  simp_rw [he, sum_list_sum]
  apply List.sum_nonneg
  intro x hx
  obtain ⟨sq, hsq, rfl⟩ := List.mem_map.mp hx
  apply List.sum_nonneg
  intro x hx
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
  have h := weighted_square_nonneg M hM sq.weight (hweights sq hsq)
    (fun i => sparseCoefficient i.val v.toList)
  convert h using 1
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end EN.Certificate
