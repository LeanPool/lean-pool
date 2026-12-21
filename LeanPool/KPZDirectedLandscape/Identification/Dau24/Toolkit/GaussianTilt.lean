/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance

/-!
# Dau24 toolkit: exponential tilts of Gaussian laws

Finite-dimensional input for the Cameron–Martin formula (`CameronMartinWiener`).

* `dau24_gaussianReal_withDensity_exp`: tilting `N(0, v)` by `exp (l - v / 2)` gives `N(v, v)`.
* `dau24_lintegral_tilt_indep`: if `L ~ N(0, v)` is independent of `R`, then tilting by
  `exp (L - v / 2)` shifts `L` by `v` inside any test `g (R + L • β)`.
* `dau24_covariance_eq_zero_of_variance_eq_zero`: a variable with zero variance is
  uncorrelated with every square-integrable variable.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace KPZIdentification.Dau24.Toolkit

/-- Tilting the centered Gaussian `N(0, v)` by `exp (l - v / 2)` gives `N(v, v)`. -/
theorem dau24_gaussianReal_withDensity_exp (v : ℝ≥0) :
    (gaussianReal 0 v).withDensity (fun l => ENNReal.ofReal (Real.exp (l - v / 2))) =
      gaussianReal v v := by
  by_cases hv : v = 0
  · subst hv
    rw [gaussianReal_zero_var, gaussianReal_zero_var, dirac_withDensity]
    simp
  have hv' : (0 : ℝ) < v := by positivity
  have hexp : Measurable (fun l : ℝ => ENNReal.ofReal (Real.exp (l - v / 2))) :=
    (Real.measurable_exp.comp (measurable_id.sub_const _)).ennreal_ofReal
  rw [gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ hv,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) hexp]
  congr 1
  funext l
  simp only [Pi.mul_apply, gaussianPDF_def, gaussianPDFReal_def]
  rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
  congr 3
  field_simp
  ring

/-- If `Var[Y] = 0` then `Y` is uncorrelated with every square-integrable `X`. -/
theorem dau24_covariance_eq_zero_of_variance_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ)
    (hY : MemLp Y 2 μ) (h : Var[Y; μ] = 0) : cov[X, Y; μ] = 0 := by
  -- `0 ≤ Var[X - t Y] = Var[X] - 2 t cov[X, Y]` for every real `t`.
  have hquad (t : ℝ) : 0 ≤ Var[X; μ] - 2 * t * cov[X, Y; μ] := by
    have hZ : MemLp (fun ω => X ω - t * Y ω) 2 μ := hX.sub (hY.const_mul t)
    have h0 := variance_nonneg (fun ω => X ω - t * Y ω) μ
    rw [← covariance_self hZ.aemeasurable,
      covariance_fun_sub_left hX (hY.const_mul t) hZ, covariance_const_mul_left,
      covariance_fun_sub_right hX hX (hY.const_mul t), covariance_const_mul_right,
      covariance_fun_sub_right hY hX (hY.const_mul t), covariance_const_mul_right,
      covariance_self hX.aemeasurable, covariance_self hY.aemeasurable, h,
      covariance_comm Y X] at h0
    linarith
  by_contra hc
  have := hquad ((Var[X; μ] + 1) / (2 * cov[X, Y; μ]))
  field_simp at this
  linarith

/-- An independent centered Gaussian coordinate `L ~ N(0, v)` is shifted by `v` under the tilt
`exp (L - v / 2)`, inside any nonnegative test of `R + L • β`. -/
theorem dau24_lintegral_tilt_indep {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    {P : Measure Ω} [IsProbabilityMeasure P] {R : Ω → S → ℝ} {L : Ω → ℝ}
    (hR : Measurable R) (hL : Measurable L) (hind : IndepFun R L P) (v : ℝ≥0)
    (hlaw : P.map L = gaussianReal 0 v) (β : S → ℝ)
    (g : (S → ℝ) → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ ω, g (R ω + L ω • β) * ENNReal.ofReal (Real.exp (L ω - v / 2)) ∂P) =
      ∫⁻ ω, g (R ω + (L ω + v) • β) ∂P := by
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hR.aemeasurable
    hL.aemeasurable).1 hind
  have mRL : Measurable (fun ω => (R ω, L ω)) := hR.prodMk hL
  let Φ : (S → ℝ) × ℝ → ℝ≥0∞ := fun p =>
    g (p.1 + p.2 • β) * ENNReal.ofReal (Real.exp (p.2 - v / 2))
  let Ψ : (S → ℝ) × ℝ → ℝ≥0∞ := fun p => g (p.1 + (p.2 + v) • β)
  have mΦ : Measurable Φ := (hg.comp (by fun_prop)).mul (by fun_prop)
  have mΨ : Measurable Ψ := hg.comp (by fun_prop)
  have hLHS : (∫⁻ ω, g (R ω + L ω • β) * ENNReal.ofReal (Real.exp (L ω - v / 2)) ∂P) =
      ∫⁻ p, Φ p ∂((P.map R).prod (P.map L)) := by
    rw [← hprod, lintegral_map mΦ mRL]
  have hRHS : (∫⁻ ω, g (R ω + (L ω + v) • β) ∂P) =
      ∫⁻ p, Ψ p ∂((P.map R).prod (P.map L)) := by
    rw [← hprod, lintegral_map mΨ mRL]
  rw [hLHS, hRHS, lintegral_prod _ mΦ.aemeasurable, lintegral_prod _ mΨ.aemeasurable]
  congr 1
  funext r
  rw [hlaw]
  -- Inside: tilt the Gaussian, then translate.
  have mg : Measurable (fun l : ℝ => g (r + l • β)) := hg.comp (by fun_prop)
  have hexp : Measurable (fun l : ℝ => ENNReal.ofReal (Real.exp (l - v / 2))) :=
    (Real.measurable_exp.comp (measurable_id.sub_const _)).ennreal_ofReal
  calc (∫⁻ l, Φ (r, l) ∂gaussianReal 0 v)
      = ∫⁻ l, g (r + l • β) ∂((gaussianReal 0 v).withDensity
          (fun l => ENNReal.ofReal (Real.exp (l - v / 2)))) := by
        rw [lintegral_withDensity_eq_lintegral_mul _ hexp mg]
        congr 1
        funext l
        exact mul_comm _ _
    _ = ∫⁻ l, g (r + l • β) ∂((gaussianReal 0 v).map (· + (v : ℝ))) := by
        rw [dau24_gaussianReal_withDensity_exp, gaussianReal_map_add_const, zero_add]
    _ = ∫⁻ l, Ψ (r, l) ∂gaussianReal 0 v := by
        rw [lintegral_map mg (measurable_add_const (v : ℝ))]

end KPZIdentification.Dau24.Toolkit
