/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Airy.Vertical.Ai
public import LeanPool.KPZDirectedLandscape.Airy.Derivatives.GaussianMoments
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Differentiating the Airy integral

The unit-line integral extends to an entire function of the spectral variable.
Along the real axis the first derivative has a global exponential envelope.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Topology

namespace KPZDirectedLandscape.Airy

/-- The entire extension and its successive spectral derivatives as unit-line integrals. -/
noncomputable def airyMomentIntegral (k : ℕ) (w : ℂ) : ℂ :=
  ∫ t, airyUnitMoment k w t

theorem airy_moment_integral_zero_ofReal (x : ℝ) :
    airyMomentIntegral 0 (x : ℂ) = (airyAi x : ℂ) := by
  simpa only [airyMomentIntegral, airy_unit_moment_zero_ofReal] using
    airyAi_vertical ⟨1, zero_lt_one⟩ x

private theorem hasDerivAt_airyUnitMoment (k : ℕ) (w : ℂ) (t : ℝ) :
    HasDerivAt (fun v ↦ airyUnitMoment k v t) (airyUnitMoment (k + 1) w t) w := by
  let z := airyUnitPoint t
  have he : HasDerivAt (fun v : ℂ ↦ z ^ 3 / 3 - v * z) (-z) w := by
    simpa only [id_eq, one_mul, zero_sub] using ((hasDerivAt_id w).mul_const z).const_sub (z ^ 3 /
      3)
  have hd := (he.cexp.div_const (2 * (Real.pi : ℂ))).const_mul ((-z) ^ k)
  have hval : airyUnitMoment (k + 1) w t =
      (-z) ^ k * (Complex.exp (z ^ 3 / 3 - w * z) * -z / (2 * (Real.pi : ℂ))) := by
    change (-z) ^ (k + 1) * (Complex.exp (z ^ 3 / 3 - w * z) / (2 * (Real.pi : ℂ))) = _
    rw [pow_succ]
    ring
  rw [hval]
  exact hd

theorem hasDerivAt_airyMomentIntegral (k : ℕ) (w : ℂ) :
    HasDerivAt (airyMomentIntegral k) (airyMomentIntegral (k + 1) w) w := by
  let B : ℝ := ‖w‖ + 1
  let C : ℝ := Real.exp (1 / 3 + B + B ^ 2 / 2) / (2 * Real.pi)
  let bound : ℝ → ℝ := fun t ↦ C * ((1 + |t|) ^ (k + 1) * Real.exp (-(1 / 2) * t ^ 2))
  have hbound : Integrable bound volume :=
    (integrable_airy_gaussian_moment (k + 1) (by norm_num : (0 : ℝ) < 1 / 2)).const_mul C
  have hpoint : ∀ v ∈ Metric.ball w 1, ‖v‖ ≤ B := by
    intro v hv
    have hdist : ‖v - w‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hv
    calc
      ‖v‖ = ‖(v - w) + w‖ := by rw [sub_add_cancel]
      _ ≤ ‖v - w‖ + ‖w‖ := norm_add_le _ _
      _ ≤ B := by dsimp [B]; linarith
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := airyUnitMoment k) (F' := airyUnitMoment (k + 1)) (bound := bound)
    (Metric.ball_mem_nhds w one_pos)
    (Eventually.of_forall fun v ↦ (continuous_airyUnitMoment k v).aestronglyMeasurable)
    (integrable_airyUnitMoment k w)
    (continuous_airyUnitMoment (k + 1) w).aestronglyMeasurable
    (Eventually.of_forall fun t v hv ↦ airy_unit_moment_norm_le (k + 1) (hpoint v hv) t)
    hbound (Eventually.of_forall fun t v _ ↦ hasDerivAt_airyUnitMoment k v t)).2

private theorem airyAi_eq_re_moment (x : ℝ) :
    airyAi x = (airyMomentIntegral 0 (x : ℂ)).re := by
  rw [airy_moment_integral_zero_ofReal, Complex.ofReal_re]

private theorem hasDerivAt_airyAi_moment (x : ℝ) :
    HasDerivAt airyAi (airyMomentIntegral 1 (x : ℂ)).re x := by
  simpa only [← airyAi_eq_re_moment] using
    (hasDerivAt_airyMomentIntegral 0 (x : ℂ)).real_of_complex

theorem hasDerivAt_deriv_airyAi_moment (x : ℝ) :
    HasDerivAt (deriv airyAi) (airyMomentIntegral 2 (x : ℂ)).re x := by
  have heq : deriv airyAi = fun y : ℝ ↦ (airyMomentIntegral 1 (y : ℂ)).re :=
    funext fun y ↦ (hasDerivAt_airyAi_moment y).deriv
  rw [heq]
  exact (hasDerivAt_airyMomentIntegral 1 (x : ℂ)).real_of_complex

theorem analyticOnNhd_airyAi : AnalyticOnNhd ℝ airyAi Set.univ := by
  have hd : Differentiable ℂ (airyMomentIntegral 0) :=
    fun w ↦ (hasDerivAt_airyMomentIntegral 0 w).differentiableAt
  have hc : AnalyticOnNhd ℂ (airyMomentIntegral 0) univ := fun w _ ↦ hd.analyticAt w
  have hr : AnalyticOnNhd ℝ (airyMomentIntegral 0) univ := hc.restrictScalars
  intro x _
  have hi := (hr (x : ℂ) (mem_univ _)).comp (Complex.ofRealCLM.analyticAt x)
  have h := AnalyticAt.comp (f := fun y : ℝ ↦ airyMomentIntegral 0 (y : ℂ))
    (Complex.reCLM.analyticAt (airyMomentIntegral 0 (x : ℂ))) hi
  simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.reCLM_apply,
    ← airyAi_eq_re_moment] using h

theorem contDiff_airyAi : ContDiff ℝ ∞ airyAi :=
  analyticOnNhd_airyAi.contDiff

private theorem airy_unit_first_moment_norm_le (x t : ℝ) :
    ‖airyUnitMoment 1 (x : ℂ) t‖ ≤ (Real.exp (1 / 3) / (2 * Real.pi) * Real.exp (-x)) *
      ((1 + |t|) ^ (1 : ℕ) * Real.exp (-1 * t ^ 2)) := by
  rw [airy_unit_moment_norm, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have he : (1 / 3 : ℝ) - t ^ 2 - x = (1 / 3 + -x) + -1 * t ^ 2 := by ring
  rw [he, Real.exp_add, Real.exp_add]
  calc
    _ ≤ (1 + |t|) ^ (1 : ℕ) *
        (Real.exp (1 / 3) * Real.exp (-x) * Real.exp (-1 * t ^ 2) / (2 * Real.pi)) :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (airy_unit_point_norm_le t) _) (by positivity)
    _ = _ := by ring

theorem abs_deriv_airyAi_le_exp : ∃ C : ℝ, 0 < C ∧
    ∀ x : ℝ, |deriv airyAi x| ≤ C * Real.exp (-x) := by
  let g : ℝ → ℝ := fun t ↦ (1 + |t|) ^ (1 : ℕ) * Real.exp (-1 * t ^ 2)
  let A : ℝ := Real.exp (1 / 3) / (2 * Real.pi)
  have hg : Integrable g volume := integrable_airy_gaussian_moment 1 one_pos
  have hg_nonneg : 0 ≤ ∫ t, g t := integral_nonneg fun t ↦ by dsimp [g]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨1 + A * (∫ t, g t), by linarith [mul_nonneg hA hg_nonneg], fun x ↦ ?_⟩
  rw [(hasDerivAt_airyAi_moment x).deriv]
  calc
    _ ≤ ‖airyMomentIntegral 1 (x : ℂ)‖ := Complex.abs_re_le_norm _
    _ ≤ ∫ t, (A * Real.exp (-x)) * g t :=
      norm_integral_le_of_norm_le (hg.const_mul _) (Eventually.of_forall
        (airy_unit_first_moment_norm_le x))
    _ = (A * (∫ t, g t)) * Real.exp (-x) := by rw [integral_const_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

end KPZDirectedLandscape.Airy
