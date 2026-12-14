/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scale comparisons for the large and small shell-error cases. -/

public section

namespace FPPCurvature

/-- The box size bound implies (r le 4 k^{21}). -/
theorem compact_radius_le_pow {k r : ℝ} (hk : 1 ≤ k)
    (hr : r ≤ 4 * (k ^ (20 : ℕ)) ^ (101 / 100 : ℝ)) :
    r ≤ 4 * k ^ (21 : ℕ) := by
  refine hr.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [← Real.rpow_natCast_mul (zero_le_one.trans hk), ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hk (by norm_num)

/-- A polynomial threshold at level (k) makes the angular gap dominate the cost and errors. -/
theorem compact_cost_small_vs_layer {k r Q T C g : ℝ} (hk : 1 ≤ k) (hQ : 0 ≤ Q)
    (hT : T ^ 2 ≤ k) (hC : 0 < C) (hg : 0 < g) (hkC : 4 * C / g ≤ k)
    (hr : r ≤ 4 * k ^ (21 : ℕ)) (hQr : Q ^ 2 ≤ r) :
    C * T ^ 2 * Q < g * k ^ (19 : ℕ) := by
  have hk₀ := zero_lt_one.trans_le hk
  have hQ' : Q ≤ 2 * k ^ (11 : ℕ) := by
    have hh : k ^ (21 : ℕ) ≤ k ^ (22 : ℕ) := pow_le_pow_right₀ hk (by norm_num)
    have hq : Q ^ 2 ≤ (2 * k ^ (11 : ℕ)) ^ 2 := by
      calc
        _ ≤ 4 * k ^ (21 : ℕ) := hQr.trans hr
        _ ≤ 4 * k ^ (22 : ℕ) := by gcongr
        _ = _ := by ring
    exact le_of_sq_le_sq hq (by positivity)
  have hk₁ : k ^ (12 : ℕ) ≤ k ^ (18 : ℕ) := pow_le_pow_right₀ hk (by norm_num)
  have hCg : 4 * C ≤ g * k := by simpa only [mul_comm k g] using (div_le_iff₀ hg).mp hkC
  have hkpos : 0 < k ^ (18 : ℕ) := by positivity
  calc
    _ ≤ C * k * (2 * k ^ (11 : ℕ)) := by gcongr
    _ = 2 * C * k ^ (12 : ℕ) := by ring
    _ ≤ 2 * C * k ^ (18 : ℕ) := by gcongr
    _ < (g * k) * k ^ (18 : ℕ) := mul_lt_mul_of_pos_right (by linarith only [hC, hCg]) hkpos
    _ = _ := by ring

/-- In the large-error case a further factor of (T) absorbs the Hölder factor. -/
theorem compact_large_error_factor {k r T v : ℝ} (hk : 1 ≤ k) (hr : 0 < r)
    (hT : 1 ≤ T) (hkT : k ≤ T ^ 2) (hv : 0 ≤ v) (hr' : r ≤ 4 * k ^ (21 : ℕ)) :
    1 ≤ (4 : ℝ) ^ (1 / 20 : ℝ) * T * (v + k ^ (19 : ℕ) / r) ^ (1 / 20 : ℝ) := by
  have hk₀ := zero_lt_one.trans_le hk
  have ht₀ := zero_lt_one.trans_le hT
  have hs : 1 / (4 * T ^ 4) ≤ k ^ (19 : ℕ) / r := by
    apply (div_le_div_iff₀ (by positivity : 0 < 4 * T ^ 4) hr).mpr
    calc
      _ = r := one_mul _
      _ ≤ 4 * k ^ (21 : ℕ) := hr'
      _ = k ^ (19 : ℕ) * (4 * k ^ 2) := by ring
      _ ≤ k ^ (19 : ℕ) * (4 * (T ^ 2) ^ 2) := by gcongr
      _ = _ := by ring
  have hsp := Real.rpow_le_rpow (by positivity : 0 ≤ 1 / (4 * T ^ 4))
    (hs.trans (le_add_of_nonneg_left hv)) (show (0 : ℝ) ≤ 1 / 20 by norm_num)
  have hpow : 1 ≤ T ^ (4 / 5 : ℝ) := Real.one_le_rpow hT (by norm_num)
  calc
    1 ≤ T ^ (4 / 5 : ℝ) := hpow
    _ = (4 : ℝ) ^ (1 / 20 : ℝ) * T * (1 / (4 * T ^ 4)) ^ (1 / 20 : ℝ) := by
      rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 1) (by positivity : 0 ≤ 4 * T ^ 4),
        Real.one_rpow, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (by positivity : 0 ≤ T ^ 4),
        ← Real.rpow_natCast_mul ht₀.le]
      have hpow : T ^ (4 / 5 : ℝ) * T ^ ((4 : ℕ) * (1 / 20 : ℝ)) = T := by
        rw [← Real.rpow_add ht₀]
        norm_num
      field_simp [show ((4 : ℝ) ^ (1 / 20 : ℝ)) ≠ 0 by positivity,
        show T ^ ((4 : ℕ) * (1 / 20 : ℝ)) ≠ 0 by positivity]
      simpa only [div_eq_mul_inv, one_mul] using hpow
    _ ≤ _ := mul_le_mul_of_nonneg_left hsp (by positivity)

end FPPCurvature
