/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Pivot
public import LeanPool.LiebPermanentalDominance.LiebAll.Permanent.Tilt
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Evaluating the gain of a thinned Gaussian coordinate -/

public section

namespace Lieb.Scalar
open Filter Set MeasureTheory Topology Real Lieb.Frame

variable {u y : ℝ}

theorem radial_sq (g : ℝ → ℝ) :
    ∫ z, g (‖z‖ ^ 2) ∂stdComplexGaussianOne = ∫ x in Ioi (0:ℝ), g x * exp (-x) := by
  rw [integral_radial_stdComplexGaussianOne (fun r => g (r ^ 2)),
    ← integral_comp_rpow_Ioi (fun x => g x * Real.exp (-x)) (p := 2) (by norm_num),
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  simp only [Real.rpow_two, smul_eq_mul, abs_two]
  norm_num
  ring

theorem log_kernel_le (hu : 0 < u) {x : ℝ} (hx : 0 ≤ x) :
    ‖log (u+x) * exp (-x)‖ ≤ (u + |log u|)*exp (-x) + x * exp (-x) := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  have hl := log_le_sub_one_of_pos (add_pos_of_pos_of_nonneg hu hx)
  have hr := log_le_log hu (le_add_of_nonneg_right hx)
  exact abs_le.mpr ⟨by linarith [neg_le_abs (log u)],by linarith [abs_nonneg (log u)]⟩

theorem log_kernel_integrable (hu : 0 < u) :
    IntegrableOn (fun x => log (u+x) * exp (-x)) (Ioi 0) := by
  have h₀ : IntegrableOn (fun x : ℝ => exp (-x)) (Ioi 0) := by simpa using gamma_integrable 0
  have h₁ : IntegrableOn (fun x : ℝ => x * exp (-x)) (Ioi 0) := by simpa using gamma_integrable 1
  refine ((h₀.const_mul (u+|log u|)).add h₁).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact log_kernel_le hu (le_of_lt hx)

theorem log_kernel_tendsto (hu : 0 < u) :
    Tendsto (fun x => log (u+x) * exp (-x)) atTop (𝓝 0) := by
  have ht := ((tendsto_exp_neg_atTop_nhds_zero.const_mul (u+|log u|)).add
    (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds _ (Eventually.of_forall
    (fun _ => norm_nonneg _)) ((eventually_ge_atTop (0:ℝ)).mono fun _ hx => log_kernel_le hu hx)
  simpa using ht

theorem integral_log_kernel (hu : 0 < u) :
    (∫ x in Ioi (0:ℝ), log (u+x) * exp (-x)) = log u + integral 0 1 u := by
  have hd (x : ℝ) (hx : x ∈ Ici (0:ℝ)) :
      HasDerivAt (fun z => log (u+z) * exp (-z))
        (kernel 0 1 u x - log (u+x) * exp (-x)) x := by
    have hu' := add_pos_of_pos_of_nonneg hu (show 0 ≤ x from hx)
    convert ((((hasDerivAt_id' x).const_add u).log hu'.ne').mul
      (hasDerivAt_id' x).neg.exp) using 1
    simp [kernel, div_eq_mul_inv]
    ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd
    ((kernel_integrable 0 1 hu).sub (log_kernel_integrable hu)) (log_kernel_tendsto hu)
  rw [integral_sub (kernel_integrable 0 1 hu) (log_kernel_integrable hu)] at h
  simp only [add_zero, neg_zero, exp_zero, mul_one, zero_sub] at h
  unfold integral
  linarith

theorem gain_eq (hu : 0 < u) (hy : 0 < y) :
    gain (1 / (1+u*y)) y = log y + log u + integral 0 1 u - log (1+u*y) := by
  have hne : 1 / (1+u*y) ≠ 1 := ne_of_lt (by rw [div_lt_one (by positivity)]; nlinarith)
  have he (z : ℂ) : log (1 - 1 / (1+u*y) + 1 / (1+u*y) * y * ‖z‖^2) =
      log y - log (1+u*y) + log (u+‖z‖^2) := by
    rw [show 1 - 1 / (1+u*y) + 1 / (1+u*y) * y * ‖z‖^2 =
      y/(1+u*y)*(u+‖z‖^2) by field_simp; ring]
    rw [log_mul (by positivity) (by positivity), log_div hy.ne' (by positivity)]
  rw [gain, ite_eq_right hne, logGaussMoment]
  simp_rw [he]
  have hi : Integrable (fun z : ℂ => log (u+‖z‖^2)) stdComplexGaussianOne := by
    simpa using integrable_log_add_mul_normSq hu zero_le_one
  rw [integral_add (integrable_const _) hi, integral_const,
    radial_sq (fun x => log (u+x)), integral_log_kernel hu]
  simp
  ring

end Lieb.Scalar
