/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.ChartInterpolation

/-! # Interpolation on arbitrary real intervals -/

@[expose] public section

namespace Chowla.Lift

open Polynomial Finset Chowla.PrimeTwist.Spectrum
noncomputable section
namespace Poly

/-- A single interpolation constant for all coefficients of order ≤ d. -/
def interpolation (d : ℕ) : ℝ :=
  1 + ∑ i ∈ range (d + 1), rowWeight d i * ((d : ℝ) + 1) ^ i

theorem interpolation_ge (d : ℕ) : 1 ≤ interpolation d :=
  le_add_of_nonneg_right (sum_nonneg fun i _ =>
    mul_nonneg (rowWeight_nonneg _ _) (by positivity))

theorem row_le {d i : ℕ} (hi : i ≤ d) :
    rowWeight d i * ((d : ℝ) + 1) ^ i ≤ interpolation d := by
  refine (single_le_sum (f := fun i => rowWeight d i * ((d : ℝ) + 1) ^ i)
    (fun j _ => mul_nonneg (rowWeight_nonneg _ _) (by positivity))
    (mem_range.mpr (Nat.lt_succ_of_le hi))).trans ?_
  exact le_add_of_nonneg_left zero_le_one

variable {p : ℝ[X]} {d i : ℕ} {c R K : ℝ}

theorem dilation_degree (p : ℝ[X]) (s : ℝ) : (p.comp (C s * X)).natDegree ≤ p.natDegree := by
  apply natDegree_comp_le.trans
  exact (Nat.mul_le_mul_left _ (natDegree_C_mul_le _ _)).trans (by simp)

theorem translated_bound (hd : p.natDegree ≤ d) (hR : 0 < R)
    (h : ∀ t : ℝ, |t - c| ≤ R → |p.eval t| ≤ K) (hi : i ≤ d) :
    |(taylor c p).coeff i| * R ^ i ≤ interpolation d * K := by
  let s := R / (d + 1 : ℝ)
  have hs : 0 < s := by unfold s; positivity
  let q := (taylor c p).comp (C s * X)
  have hq : q.natDegree ≤ d := (dilation_degree _ _).trans (by rwa [natDegree_taylor])
  have hK : 0 ≤ K := (abs_nonneg _).trans (h c (by simpa using hR.le))
  have hval (j : ℕ) (hj : j ∈ range (d + 1)) : |q.eval (j : ℝ)| ≤ K := by
    rw [show q = _ from rfl, eval_comp, eval_mul, eval_C, eval_X, taylor_eval]
    apply h
    rw [add_sub_cancel_right, abs_of_nonneg (by positivity : 0 ≤ s * (j : ℝ)), mul_comm]
    have hj' : (j : ℝ) ≤ d + 1 := by exact_mod_cast (mem_range.mp hj).le
    exact (mul_le_mul_of_nonneg_right hj' hs.le).trans
      (le_of_eq (mul_div_cancel₀ _ (by positivity : (d : ℝ) + 1 ≠ 0)))
  have hcoef := interpolate_coeff hq hval i
  unfold q at hcoef
  rw [comp_C_mul_X_coeff, abs_mul, abs_of_pos (pow_pos hs _)] at hcoef
  calc
    _ = |(taylor c p).coeff i| * s ^ i * ((d : ℝ) + 1) ^ i := by
      rw [mul_assoc, ← mul_pow, show s * ((d : ℝ) + 1) = R from div_mul_cancel₀ _ (by positivity)]
    _ ≤ rowWeight d i * K * ((d : ℝ) + 1) ^ i := mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ ≤ _ := by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (row_le hi) hK

theorem top_bound (hd : p.natDegree ≤ d) (hR : 0 < R)
    (h : ∀ t : ℝ, |t - c| ≤ R → |p.eval t| ≤ K) :
    |p.coeff d| * R ^ d ≤ interpolation d * K := by
  simpa only [shift_top hd] using translated_bound hd hR h (i := d) le_rfl

end Poly
end
end Chowla.Lift
