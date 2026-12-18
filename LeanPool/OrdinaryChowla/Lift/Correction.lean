/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Lift.Jet

/-! # Logarithmic and monomial corrections for the leading coefficient -/

@[expose] public section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

variable {d : ℕ} {h x Y B L τ T e z t : ℝ}

/-- Top-order drift contributed by the logarithmic term. -/
def drift (d : ℕ) (τ h : ℝ) := (-1 : ℝ) ^ d * (d + 1 : ℝ) * τ * h ^ (d + 1)

/-- Scaled logarithmic jet with a correction in the highest centered monomial. -/
def correction (k : ℕ) (z T e : ℝ) : ℝ[X] :=
  C T * jet z k + C e * (X - C z) ^ k

theorem correction_degree (k : ℕ) (z T e : ℝ) :
    (correction k z T e).natDegree ≤ k := by
  apply (natDegree_add_le _ _).trans
  exact max_le ((natDegree_C_mul_le _ _).trans (jet_degree _ _))
    ((natDegree_C_mul_le _ _).trans (by simp [natDegree_pow]))

theorem correction_top (d : ℕ) (τ e : ℝ) (hh : 0 < h) (hx : 0 < x) :
    (correction (d + 1) (h * x) (drift d τ h) e).coeff (d + 1) = τ / x ^ (d + 1) + e := by
  have hm := ((monic_X_sub_C (h * x)).pow (d + 1)).coeff_natDegree
  rw [natDegree_pow, natDegree_X_sub_C, mul_one] at hm
  rw [correction, coeff_add, coeff_C_mul, jet_top, coeff_C_mul, hm, mul_one]
  congr 1
  unfold drift
  rw [mul_pow]
  have hsign : ((-1 : ℝ) ^ d) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  field_simp
  linear_combination τ * hsign

theorem drift_bound (hh : 0 < h)
    (ht : |τ| ≤ B * Y ^ ((d + 1) + 1) * (L / h ^ (d + 1))) :
    |drift d τ h| ≤ (d + 1 : ℝ) * B * L * Y ^ ((d + 1) + 1) := by
  unfold drift
  rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (by positivity : 0 ≤ (d : ℝ) + 1), abs_of_pos hh]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht
    (by positivity : 0 ≤ (d : ℝ) + 1)) (pow_pos hh _).le).trans (le_of_eq (by field_simp))

theorem relative_shift {s : ℝ} (hh : 0 < h) (hy : 0 < Y)
    (hx : Y ≤ x) (hs : 0 ≤ s) (ht : |t - h * x| ≤ s * h) :
    |(t - h * x) / (h * x)| ≤ s / Y := by
  have hx0 := hy.trans_le hx
  rw [abs_div, abs_of_pos (mul_pos hh hx0)]
  calc
    _ ≤ s * h / (h * Y) := by gcongr
    _ = _ := by field_simp

theorem scaled_log_error {s : ℝ} (d : ℕ) (hh : 0 < h) (hy : 0 < Y)
    (hx : Y ≤ x) (hs : 0 ≤ s) (hs' : 2 * s ≤ Y)
    (hB : 0 ≤ B) (hT : |T| ≤ B * Y ^ (d + 1)) (ht : |t - h * x| ≤ s * h) :
    |T * (jet (h * x) d).eval t - T * Real.log (t / (h * x))| ≤ 2 * B * s ^ (d + 1) := by
  have hz := mul_pos hh (hy.trans_le hx)
  have hr := relative_shift hh hy hx hs ht
  have hr' : s / Y ≤ 1 / 2 := (div_le_iff₀ hy).mpr (by linarith)
  rw [← mul_sub, abs_mul]
  calc
    _ ≤ (B * Y ^ (d + 1)) * (2 * |(t - h * x) / (h * x)|^(d + 1)) :=
      mul_le_mul hT (jet_error hz d (hr.trans hr')) (abs_nonneg _) (by positivity)
    _ ≤ (B * Y ^ (d + 1)) * (2 * (s / Y) ^ (d + 1)) := by gcongr
    _ = _ := by rw [div_pow]; field_simp

/-- Error allowance for the local polynomial correction. -/
def localCost (d : ℕ) : ℝ := 2 * (d : ℝ) * 6 ^ (d + 1) + 6 ^ d

theorem localCost_pos (d : ℕ) : 0 < localCost d := by unfold localCost; positivity

theorem correction_bound (hh : 0 < h) (hy : 12 ≤ Y) (hx : Y ≤ x)
    (hB : 0 < B) (hL : 0 < L)
    (hT : |T| ≤ (d : ℝ) * B * L * Y ^ (d + 1)) (he : |e| ≤ B * (L / h ^ d))
    (ht : |t - h * x| ≤ 6 * h) :
    |(correction d (h * x) T e).eval t - T * Real.log (t / (h * x))| ≤ localCost d * B * L := by
  rw [correction, eval_add, eval_mul, eval_C, eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_C,
    add_sub_right_comm]
  apply (abs_add_le _ _).trans
  have h1 := scaled_log_error d hh (by linarith : 0 < Y) hx (by norm_num : (0 : ℝ) ≤ 6)
    (by linarith) (by positivity) hT ht
  rw [abs_mul e, abs_pow]
  apply (add_le_add h1 (mul_le_mul he (pow_le_pow_left₀ (abs_nonneg _) ht d)
    (by positivity) (by positivity))).trans
  unfold localCost
  exact le_of_eq (by rw [mul_pow]; field_simp)

end Poly
end
end Chowla.Lift
