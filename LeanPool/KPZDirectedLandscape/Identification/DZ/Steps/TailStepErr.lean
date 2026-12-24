/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# The error profile of the shape theorem on the unit time window

For a duration `d ∈ (0, 1]` and a spatial size `u ≥ 0`,
`tailStepErr d u = d^{1/3} (log(8 + 2u) - log d)²`. On `[0, 1]`-times the error in the shape
theorem (DZ Proposition 2.5) at `(x, s; y, t)` is at most `R · tailStepErr (t - s) (|x| + |y|)`
(`TailStepShape.lean`). Here:
* `tailStepErr_le_lin`: the crude linear bound `tailStepErr d u ≤ 136 + 16 u`;
* `tailStepErr_le_fine`: `tailStepErr d u ≤ (log(8 + 2u) + 1)² (1 - log d)² d^{1/3}`, the form of
  DZ Lemma 3.10's threshold;
* monotonicity in `u`.
-/

public section

namespace KPZIdentification.DZ

/-- The shape-theorem error profile `d^{1/3} (log(8 + 2u) - log d)²`. -/
@[expose] noncomputable def tailStepErr (d u : ℝ) : ℝ :=
  d ^ ((1 : ℝ) / 3) * (Real.log (8 + 2 * u) - Real.log d) ^ 2

theorem tailStepErr_nonneg (d u : ℝ) (hd : 0 < d) : 0 ≤ tailStepErr d u :=
  mul_nonneg (Real.rpow_nonneg hd.le _) (sq_nonneg _)

theorem tailStep_log_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ Real.log (8 + 2 * u) :=
  Real.log_nonneg (by linarith)

/-- `log² y ≤ 4 y` for `y ≥ 1`. -/
theorem tailStep_log_sq_le {y : ℝ} (hy : 1 ≤ y) : Real.log y ^ 2 ≤ 4 * y := by
  have h0 : 0 ≤ Real.log y := Real.log_nonneg hy
  have h1 := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ y) (by norm_num : (0 : ℝ) < 1 / 2)
  have hs : (y ^ ((1 : ℝ) / 2)) ^ 2 = y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  calc Real.log y ^ 2 ≤ (y ^ ((1 : ℝ) / 2) / (1 / 2)) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = 4 * y := by rw [div_pow, hs]; ring

theorem tailStepErr_mono {d u v : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hu : 0 ≤ u) (huv : u ≤ v) :
    tailStepErr d u ≤ tailStepErr d v := by
  unfold tailStepErr
  have hl : Real.log d ≤ 0 := Real.log_nonpos hd.le hd1
  have h1 : Real.log (8 + 2 * u) ≤ Real.log (8 + 2 * v) :=
    Real.log_le_log (by linarith) (by linarith)
  have h0 := tailStep_log_nonneg hu
  gcongr
  · linarith

/-- The crude linear bound `tailStepErr d u ≤ 136 + 16 u` for `d ∈ (0, 1]`, `u ≥ 0`. -/
theorem tailStepErr_le_lin {d u : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hu : 0 ≤ u) :
    tailStepErr d u ≤ 136 + 16 * u := by
  unfold tailStepErr
  set A := Real.log (8 + 2 * u)
  have hA0 : 0 ≤ A := tailStep_log_nonneg hu
  have hA : A ^ 2 ≤ 4 * (8 + 2 * u) := tailStep_log_sq_le (by linarith)
  set c := d ^ ((1 : ℝ) / 3)
  have hc0 : 0 < c := Real.rpow_pos_of_pos hd _
  have hc1 : c ≤ 1 := Real.rpow_le_one hd.le hd1 (by norm_num)
  -- `log (1 / d) = 3 log (c⁻¹)` and `log² (c⁻¹) ≤ 4 c⁻¹`.
  have hcinv : 1 ≤ c⁻¹ := one_le_inv_iff₀.mpr ⟨hc0, hc1⟩
  have hlogd : -Real.log d = 3 * Real.log c⁻¹ := by
    rw [Real.log_inv, Real.log_rpow hd]
    ring
  have hB : Real.log c⁻¹ ^ 2 ≤ 4 * c⁻¹ := tailStep_log_sq_le hcinv
  have hcB : c * (-Real.log d) ^ 2 ≤ 36 := by
    rw [hlogd]
    have : c * (3 * Real.log c⁻¹) ^ 2 = 9 * (c * Real.log c⁻¹ ^ 2) := by ring
    rw [this]
    have h2 : c * Real.log c⁻¹ ^ 2 ≤ c * (4 * c⁻¹) := mul_le_mul_of_nonneg_left hB hc0.le
    rw [show c * (4 * c⁻¹) = 4 by field_simp] at h2
    linarith
  have hsq : (A - Real.log d) ^ 2 ≤ 2 * A ^ 2 + 2 * (-Real.log d) ^ 2 := by
    nlinarith [sq_nonneg (A + Real.log d)]
  calc c * (A - Real.log d) ^ 2 ≤ c * (2 * A ^ 2 + 2 * (-Real.log d) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq hc0.le
    _ = 2 * (c * A ^ 2) + 2 * (c * (-Real.log d) ^ 2) := by ring
    _ ≤ 2 * (4 * (8 + 2 * u)) + 2 * 36 := by
        have := (mul_le_of_le_one_left (sq_nonneg A) hc1).trans hA
        linarith
    _ = 136 + 16 * u := by ring

/-- The fine bound `tailStepErr d u ≤ (log(8 + 2u) + 1)² (1 - log d)² d^{1/3}`. -/
theorem tailStepErr_le_fine {d u : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hu : 0 ≤ u) :
    tailStepErr d u ≤
      (Real.log (8 + 2 * u) + 1) ^ 2 * ((1 - Real.log d) ^ 2 * d ^ ((1 : ℝ) / 3)) := by
  unfold tailStepErr
  have hA0 := tailStep_log_nonneg hu
  have hl : 0 ≤ -Real.log d := neg_nonneg.mpr (Real.log_nonpos hd.le hd1)
  have hle : Real.log (8 + 2 * u) - Real.log d ≤
      (Real.log (8 + 2 * u) + 1) * (1 - Real.log d) := by nlinarith
  have h0 : 0 ≤ Real.log (8 + 2 * u) - Real.log d := by linarith
  have := pow_le_pow_left₀ h0 hle 2
  have hc := Real.rpow_nonneg hd.le ((1 : ℝ) / 3)
  calc d ^ ((1 : ℝ) / 3) * (Real.log (8 + 2 * u) - Real.log d) ^ 2 ≤
      d ^ ((1 : ℝ) / 3) * ((Real.log (8 + 2 * u) + 1) * (1 - Real.log d)) ^ 2 :=
        mul_le_mul_of_nonneg_left this hc
    _ = _ := by ring

end KPZIdentification.DZ

end
