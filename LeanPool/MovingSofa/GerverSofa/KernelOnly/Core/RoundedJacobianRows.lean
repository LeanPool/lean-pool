/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.MovingSofa.Development.IntervalArithmetic.Foundations.Development002

/-!
# Rounded row bounds for the preconditioned Jacobian

Round the signed products outward at a fixed integer scale and accumulate the
bounds as integers. The exact interval matrix is enclosed entry by entry.
-/

@[expose] public section

namespace GerverSofa.PartALeanCert.GridRow

open LeanCert.Core LeanCert.Engine

/-- Round a scaled rational product down using the original integer fractions. -/
def floorProduct (scale : ℤ) (a b : ℚ) : ℤ :=
  (scale * a.num * b.num) / ((a.den * b.den : ℕ) : ℤ)

private theorem floorProduct_eq (scale : ℤ) (a b : ℚ) :
    floorProduct scale a b = ⌊(scale : ℚ) * a * b⌋ := by
  have fraction (q : ℚ) : (q.num : ℚ) / (q.den : ℚ) = q := by
    rw [← Int.cast_natCast, Rat.intCast_div_eq_divInt, Rat.num_divInt_den]
  rw [floorProduct, ← Rat.floor_intCast_div_natCast]
  simp only [Int.cast_mul, Nat.cast_mul]
  rw [mul_assoc, mul_div_assoc, mul_div_mul_comm, ← mul_assoc, fraction, fraction]

/-- Round a scaled rational product up by negating before rounding down. -/
def ceilProduct (scale : ℤ) (a b : ℚ) : ℤ :=
  -floorProduct scale a (-b)

private theorem ceilProduct_eq (scale : ℤ) (a b : ℚ) :
    ceilProduct scale a b = ⌈(scale : ℚ) * a * b⌉ := by
  rw [ceilProduct, floorProduct_eq, mul_neg, Int.floor_neg, neg_neg]

/-- Round the lower endpoint of a scaled interval product down. -/
def lower (scale : ℤ) (q : ℚ) (interval : IntervalRat) : ℤ :=
  if 0 ≤ q then floorProduct scale q interval.lo else floorProduct scale q interval.hi

/-- Round the upper endpoint of a scaled interval product up. -/
def upper (scale : ℤ) (q : ℚ) (interval : IntervalRat) : ℤ :=
  if 0 ≤ q then ceilProduct scale q interval.hi else ceilProduct scale q interval.lo

private theorem lower_le (scale : ℤ) (q : ℚ) (interval : IntervalRat) :
    (lower scale q interval : ℚ) ≤ (scale : ℚ) * (interval.scale q).lo := by
  unfold lower IntervalRat.scale
  split_ifs <;> rw [floorProduct_eq, mul_assoc] <;> exact Int.floor_le _

private theorem le_upper (scale : ℤ) (q : ℚ) (interval : IntervalRat) :
    (scale : ℚ) * (interval.scale q).hi ≤ (upper scale q interval : ℚ) := by
  unfold upper IntervalRat.scale
  split_ifs <;> rw [ceilProduct_eq, mul_assoc] <;> exact Int.le_ceil _

private theorem bounds_of_excluded (scale : ℤ) (q : ℚ) (interval : IntervalRat)
    (excluded : ¬ SparseRowReplay.contributes q interval) :
    lower scale q interval = 0 ∧ upper scale q interval = 0 := by
  by_cases coefficient : q = 0
  · simp [coefficient, lower, upper, floorProduct, ceilProduct]
  have endpoints : interval.lo = 0 ∧ interval.hi = 0 := by
    simpa [SparseRowReplay.contributes, coefficient] using excluded
  simp [lower, upper, floorProduct, ceilProduct, endpoints.1, endpoints.2]

/-- Bound the scaled norm contribution of one preconditioned matrix entry,
omitting products that are identically zero. -/
def column {n : ℕ} (scale : ℤ) (Y : Matrix (Fin n) (Fin n) ℚ)
    (J : Matrix (Fin n) (Fin n) IntervalRat) (i j : Fin n) : ℤ :=
  let diagonal := if i = j then scale else 0
  let contributing := Finset.univ.filter (fun k => SparseRowReplay.contributes (Y i k) (J k j))
  let lowerSum := ∑ k ∈ contributing, lower scale (Y i k) (J k j)
  let upperSum := ∑ k ∈ contributing, upper scale (Y i k) (J k j)
  max (upperSum - diagonal) (diagonal - lowerSum)

private theorem scaled_column_le {n : ℕ} (scale : ℤ) (nonnegative : 0 ≤ (scale : ℚ))
    (Y : Matrix (Fin n) (Fin n) ℚ) (J : Matrix (Fin n) (Fin n) IntervalRat) (i j : Fin n) :
    (scale : ℚ) * intervalAbsBound (preconditionedJacobian Y J i j) ≤
      (column scale Y J i j : ℚ) := by
  have lowerSum : ((∑ k, lower scale (Y i k) (J k j) : ℤ) : ℚ) ≤
      (scale : ℚ) * (ratMulInterval Y J i j).lo := by
    rw [Int.cast_sum, ratMulInterval_lo, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => lower_le scale (Y i k) (J k j)
  have upperSum : (scale : ℚ) * (ratMulInterval Y J i j).hi ≤
      ((∑ k, upper scale (Y i k) (J k j) : ℤ) : ℚ) := by
    rw [Int.cast_sum, ratMulInterval_hi, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => le_upper scale (Y i k) (J k j)
  let diagonal : ℤ := if i = j then scale else 0
  have diagonalLo : (scale : ℚ) * (intervalIdentity i j).lo = (diagonal : ℚ) := by
    by_cases h : i = j <;> simp [diagonal, intervalIdentity, IntervalRat.singleton, h]
  have diagonalHi : (scale : ℚ) * (intervalIdentity i j).hi = (diagonal : ℚ) := diagonalLo
  let interval := preconditionedJacobian Y J i j
  have minBound : ((diagonal - ∑ k, upper scale (Y i k) (J k j) : ℤ) : ℚ) ≤
      (scale : ℚ) * interval.lo := by
    change _ ≤ (scale : ℚ) * ((intervalIdentity i j).lo + -(ratMulInterval Y J i j).hi)
    rw [Int.cast_sub, mul_add, mul_neg, diagonalLo, ← sub_eq_add_neg]
    exact sub_le_sub_left upperSum _
  have maxBound : (scale : ℚ) * interval.hi ≤
      ((diagonal - ∑ k, lower scale (Y i k) (J k j) : ℤ) : ℚ) := by
    change (scale : ℚ) * ((intervalIdentity i j).hi + -(ratMulInterval Y J i j).lo) ≤ _
    rw [Int.cast_sub, mul_add, mul_neg, diagonalHi, ← sub_eq_add_neg]
    exact sub_le_sub_left lowerSum _
  have ordered := mul_le_mul_of_nonneg_left interval.le nonnegative
  change (scale : ℚ) * max |interval.lo| |interval.hi| ≤ _
  have abs_scaled (value : ℚ) : (scale : ℚ) * |value| = |(scale : ℚ) * value| := by
    rw [abs_mul, abs_of_nonneg nonnegative]
  rw [mul_max_of_nonneg _ _ nonnegative, abs_scaled, abs_scaled]
  let contributing := Finset.univ.filter (fun k => SparseRowReplay.contributes (Y i k) (J k j))
  have excluded (k : Fin n) (missing : k ∉ contributing) :
      lower scale (Y i k) (J k j) = 0 ∧ upper scale (Y i k) (J k j) = 0 :=
    bounds_of_excluded scale (Y i k) (J k j) fun present =>
      missing (Finset.mem_filter.mpr ⟨Finset.mem_univ k, present⟩)
  have lowerFiltered : (∑ k ∈ contributing, lower scale (Y i k) (J k j)) =
      ∑ k, lower scale (Y i k) (J k j) :=
    Finset.sum_subset (Finset.filter_subset _ _) fun k _ missing => (excluded k missing).1
  have upperFiltered : (∑ k ∈ contributing, upper scale (Y i k) (J k j)) =
      ∑ k, upper scale (Y i k) (J k j) :=
    Finset.sum_subset (Finset.filter_subset _ _) fun k _ missing => (excluded k missing).2
  change _ ≤ ((max ((∑ k ∈ contributing, upper scale (Y i k) (J k j)) - diagonal)
    (diagonal - ∑ k ∈ contributing, lower scale (Y i k) (J k j)) : ℤ) : ℚ)
  rw [lowerFiltered, upperFiltered]
  rw [Int.cast_max]
  apply max_le
  · apply abs_le.mpr
    constructor
    · refine le_trans (neg_le_neg (le_max_left _ _)) ?_
      simpa only [← Int.cast_neg, neg_sub] using minBound
    · exact ordered.trans (maxBound.trans (le_max_right _ _))
  · apply abs_le.mpr
    constructor
    · refine le_trans (neg_le_neg (le_max_left _ _)) ?_
      have lowerBound : -((∑ k, upper scale (Y i k) (J k j) - diagonal : ℤ) : ℚ) ≤
          (scale : ℚ) * interval.lo := by
        simpa only [← Int.cast_neg, neg_sub] using minBound
      exact lowerBound.trans ordered
    · exact maxBound.trans (le_max_right _ _)

/-- Sum the rounded integer bounds in the selected preconditioned row. -/
def row {n : ℕ} (scale : ℤ) (Y : Matrix (Fin n) (Fin n) ℚ)
    (J : Matrix (Fin n) (Fin n) IntervalRat) (i : Fin n) : ℤ :=
  ∑ j, column scale Y J i j

/-- A strict rounded row bound gives the exact rational row inequality. -/
theorem row_sound {n : ℕ} (scale : ℤ) (positive : 0 < scale)
    (Y : Matrix (Fin n) (Fin n) ℚ) (J : Matrix (Fin n) (Fin n) IntervalRat) (i : Fin n)
    (bound : ℚ) (checked : (row scale Y J i : ℚ) < (scale : ℚ) * bound) :
    intervalMatrixRowBound (preconditionedJacobian Y J) i < bound := by
  have nonnegative : (0 : ℚ) ≤ (scale : ℚ) := by exact_mod_cast positive.le
  apply lt_of_mul_lt_mul_left _ nonnegative
  apply lt_of_le_of_lt _ checked
  rw [intervalMatrixRowBound, Finset.mul_sum, row, Int.cast_sum]
  exact Finset.sum_le_sum fun j _ => scaled_column_le scale nonnegative Y J i j

end GerverSofa.PartALeanCert.GridRow
