/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Arr.Defs
import LeanPool.FPPFluctuations.IsotropicVariance.Infra.TimeConstant.Limit
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The time-constant lower bound for the pressure sum -/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Filter Set Topology
open IsotropicVariance.Infra.TimeConstant
open scoped ENNReal

namespace FPPFluctuations.Arr

universe u

private theorem pressure_exp_mean_le (X : Setting.{u} 1) (t θ A : ℝ)
    (hθ : 0 ≤ θ) (hA : 0 < A) :
    ENNReal.ofReal (Real.exp (θ * ((t - 1 - X.mean t) / A))) ≤
      ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * ((t - 1 - X.TRV t ω) / A))) ∂X.P := by
  let Z (ω : X.Ω) := θ * ((t - 1 - X.TRV t ω) / A)
  have hZ : Integrable Z X.P := (((integrable_const (t - 1)).sub (integrable_TRV X t)).div_const
    A).const_mul θ
  have hZe : Integrable (Real.exp ∘ Z) X.P := by
    refine Integrable.mono' (integrable_const (Real.exp (θ * ((t - 1) / A))))
      (Real.continuous_exp.comp_aestronglyMeasurable hZ.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun ω => by
      rw [Function.comp_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (sub_le_self _ ENNReal.toReal_nonneg) hA.le) hθ)
  have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Eventually.of_forall (fun _ => mem_univ _)) hZ hZe
  change _ ≤ ∫⁻ ω, ENNReal.ofReal ((Real.exp ∘ Z) ω) ∂X.P
  rw [← ofReal_integral_eq_lintegral_ofReal hZe (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  apply ENNReal.ofReal_le_ofReal
  have he : (∫ ω, Z ω ∂X.P) = θ * ((t - 1 - X.mean t) / A) := by
    rw [show Z = fun ω => θ * ((t - 1 - X.TRV t ω) / A) from rfl, integral_const_mul,
      integral_div, integral_sub (integrable_const _) (integrable_TRV X t), integral_const]
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, Setting.mean]
  rwa [he] at hj

/-- If the exponential bound holds for every positive chain length, its base
is at least one, by Jensen and normalization at fixed step length. -/
theorem one_le_pressure_of_axial_lintegrals (X : Setting.{u} 1) (hnorm : X.IsNormalized)
    {a A θ : ℝ} (ha : 0 < a) (hA : 0 < A) (hθ : 0 < θ) (S : ℝ≥0∞)
    (hS : ∀ k : ℕ, 0 < k →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * ((((k : ℝ) * a) - 1 - X.TRV ((k : ℝ) * a) ω) / A)))
          ∂X.P ≤ S ^ k) :
    1 ≤ S := by
  by_contra! hlt
  have hfin : S ≠ ⊤ := ne_top_of_lt hlt
  have hSreal : S.toReal < 1 := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono (by simp : (1 : ℝ≥0∞) ≠ ⊤) hlt
  obtain ⟨q, hSq, hq₁⟩ := exists_between hSreal
  have hq : 0 < q := ENNReal.toReal_nonneg.trans_lt hSq
  have hSq' : S ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal hSq.le
  let f (k : ℕ) := θ * (a - (X.mean ((k : ℝ) * a) / ((k : ℝ) * a)) * a - (k : ℝ)⁻¹) / A
  have hb (k : ℕ) (hk : 0 < k) : f k ≤ Real.log q := by
    have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
    let t := (k : ℝ) * a
    have h := (pressure_exp_mean_le X t θ A hθ.le hA).trans
      ((hS k hk).trans (pow_le_pow_left₀ (zero_le (a := S)) hSq' k))
    rw [← ENNReal.ofReal_pow hq.le] at h
    have he := (ENNReal.ofReal_le_ofReal_iff (pow_nonneg hq.le k)).mp h
    rw [← Real.exp_log hq, ← Real.exp_natCast_mul] at he
    apply (mul_le_mul_iff_right₀ hkR).mp
    calc
      (k : ℝ) * f k = θ * ((t - 1 - X.mean t) / A) := by
        dsimp only [f, t]
        field_simp [hkR.ne', ha.ne', hA.ne']
        ring
      _ ≤ (k : ℝ) * Real.log q := Real.exp_le_exp.mp he
  have htime := hnorm.comp (tendsto_natCast_atTop_atTop.atTop_mul_const ha)
  have hinv : Tendsto (fun k : ℕ => (k : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hf : Tendsto f atTop (𝓝 0) := by
    have haT : Tendsto (fun _ : ℕ => a) atTop (𝓝 a) := tendsto_const_nhds
    have h := (((haT.sub (htime.mul haT)).sub hinv).const_mul θ).div_const A
    simpa only [f, Function.comp_apply, one_mul, sub_self, sub_zero, mul_zero, zero_div] using h
  have hlog : 0 ≤ Real.log q := le_of_tendsto hf ((eventually_gt_atTop 0).mono hb)
  exact (not_le_of_gt (Real.log_neg hq hq₁)) hlog

end FPPFluctuations.Arr
