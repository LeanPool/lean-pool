/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Deletion.Quadratic
public import Mathlib.Analysis.Complex.Basic

/-!
# The two-coordinate diagonal inequality

After integration, each cross term couples a pair of monomials whose
exponents differ by two in opposite directions. A weighted Young
inequality charges the two ends separately.
-/

public section

namespace Lieb.Deletion

open scoped ComplexConjugate

variable {z j k : ℝ}

/-- The weight of the first distinguished coordinate at correlation z. -/
@[expose] noncomputable def leftWeight (z : ℝ) := (1+z)/2
/-- The weight of the second distinguished coordinate at correlation z. -/
@[expose] noncomputable def rightWeight (z : ℝ) := (1-z)/2

/-- The diagonal part of the integral on a single squared monomial. -/
@[expose] noncomputable def diagonal (z j k : ℝ) :=
  leftWeight z ^ 2 * (j+1)*(j+2) + rightWeight z ^ 2 * (k+1)*(k+2) -
    8/5 * (leftWeight z * (j+1) + rightWeight z * (k+1)) + 3/5

/-- The forward endpoint weight in the adjacent-monomial comparison. -/
@[expose] noncomputable def forward (z j k : ℝ) :=
  rightWeight z ^ 2 * k*(k-1)*(j+1)/(j+1+shift z)

/-- The backward endpoint weight in the adjacent-monomial comparison. -/
@[expose] noncomputable def backward (z j : ℝ) :=
  leftWeight z ^ 2 * j*(j-1+shift z)

theorem row_bound (hz : 0 ≤ z) (hu : z ≤ 1) (hj : 0 ≤ j) (hk : 0 ≤ k) :
    forward z j k + backward z j ≤ diagonal z j k := by
  have hs := shift_nonneg hz
  rw [← sub_nonneg]
  convert residual hz hu hj (mul_nonneg (sub_nonneg.mpr hu) hk) using 1
  unfold diagonal forward backward leftWeight rightWeight
  field_simp
  ring

theorem forward_nonneg (hz : 0 ≤ z) (j k : ℕ) : 0 ≤ forward z j k := by
  have hs := shift_nonneg hz
  cases k with
  | zero => simp [forward]
  | succ k =>
    have h : (0 : ℝ) ≤ ((k+1 : ℕ) : ℝ) - 1 := by simp
    unfold forward
    positivity

theorem backward_nonneg (hz : 0 ≤ z) (j : ℕ) : 0 ≤ backward z j := by
  have hs := shift_nonneg hz
  cases j with
  | zero => simp [backward]
  | succ j =>
    have h : (0 : ℝ) ≤ ((j+1 : ℕ) : ℝ) - 1 := by simp
    unfold backward
    positivity

private theorem young (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : ℂ) :
    2*a*b*(x*conj y).re ≤ a^2*‖x‖^2 + b^2*‖y‖^2 := by
  have h : (x*conj y).re ≤ ‖x‖ * ‖y‖ := by
    simpa using Complex.re_le_norm (x*conj y)
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*a*b),
    sq_nonneg (a*‖x‖ - b*‖y‖)]

theorem transfer (hz : 0 ≤ z) (hu : z ≤ 1) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (x y : ℂ) :
    2 * leftWeight z * rightWeight z * ((j+1)*(j+2)) * ((k+1)*(k+2)) * (x*conj y).re ≤
      ((k+1)*(k+2)) * forward z j (k+2) * ‖x‖^2 +
      ((j+1)*(j+2)) * backward z (j+2) * ‖y‖^2 := by
  have hs := shift_nonneg hz
  have ha : 0 ≤ leftWeight z := by unfold leftWeight; positivity
  have hb : 0 ≤ rightWeight z := div_nonneg (sub_nonneg.mpr hu) (by norm_num)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (j+1+shift z)/(j+1))
  convert young (rightWeight z * (k+1)*(k+2)) (leftWeight z * (j+2)*(j+1+shift z))
    (by positivity) (by positivity) x y using 1
  · field_simp
  · unfold forward backward
    field_simp
    ring

/-- The diagonal Gaussian moment of the two-coordinate monomial. -/
@[expose] noncomputable def weight (i : ℕ × ℕ) : ℝ := i.1.factorial * (i.2.factorial : ℝ)

theorem weight_nonneg (i : ℕ × ℕ) : 0 ≤ weight i := by unfold weight; positivity

theorem transfer_weight (hz : 0 ≤ z) (hu : z ≤ 1) (j k : ℕ) (x y : ℂ) :
    2 * leftWeight z * rightWeight z * weight (j+2,k+2) * (x*conj y).re ≤
      weight (j,k+2) * forward z j ((k : ℝ)+2) * ‖x‖^2 +
      weight (j+2,k) * backward z ((j : ℝ)+2) * ‖y‖^2 := by
  have h := mul_le_mul_of_nonneg_left
    (transfer hz hu (Nat.cast_nonneg j) (Nat.cast_nonneg k) x y) (weight_nonneg (j,k))
  simp only [weight, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at *
  convert h using 1 <;> ring

end Lieb.Deletion
