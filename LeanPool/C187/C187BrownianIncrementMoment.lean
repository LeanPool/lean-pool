/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187BrownianCylinder
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Tactic

/-!
# Fourth moment of the scalar Brownian increment

Scaling from variance one supplies the finite fourth moment needed for
a summable bound on adjacent dyadic increments.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace C187

/-- The finite fourth absolute moment of the unit real Gaussian. -/
noncomputable def standardGaussianFourthMoment : ℝ≥0∞ :=
  ∫⁻ x : ℝ, ENNReal.ofReal (‖x‖ ^ (4 : ℕ)) ∂gaussianReal 0 1

theorem standardGaussianFourthMoment_lt_top : standardGaussianFourthMoment < ∞ := by
  have h : MemLp (id : ℝ → ℝ) 4 (gaussianReal 0 1) :=
    memLp_id_gaussianReal 4
  have hi := (integrable_norm_rpow_iff h.aestronglyMeasurable
    (by norm_num) (by norm_num)).2 h
  have hcast (x : ℝ) : ‖x‖ ^ (4 : ℝ) = ‖x‖ ^ (4 : ℕ) := by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast ‖x‖ 4
  have hi' : Integrable (fun x : ℝ => ‖x‖ ^ (4 : ℕ)) (gaussianReal 0 1) := by
    simpa only [id_eq, ENNReal.toReal_ofNat, hcast] using hi
  exact (hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall fun x : ℝ => pow_nonneg (norm_nonneg x) 4)).1
      hi'.hasFiniteIntegral

/-- Scaling the centered normal distribution multiplies its fourth moment by
the square of its variance. -/
theorem gaussianReal_fourthMoment_scale (v : ℝ≥0) :
    (∫⁻ x : ℝ, ENNReal.ofReal (‖x‖ ^ (4 : ℕ)) ∂gaussianReal 0 v) =
      ENNReal.ofReal ((v : ℝ) ^ 2) * standardGaussianFourthMoment := by
  have hvariance :
      NNReal.mk ((Real.sqrt (v : ℝ)) ^ 2) (sq_nonneg _) * 1 = v := by
    rw [mul_one]
    apply Subtype.ext
    exact Real.sq_sqrt v.coe_nonneg
  have hscale : HasLaw (fun x : ℝ => Real.sqrt (v : ℝ) * x)
      (gaussianReal 0 v) (gaussianReal 0 1) := by
    simpa only [mul_zero, hvariance, id_eq] using
      gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 1)) (Real.sqrt (v : ℝ))
  have hsqrt : (Real.sqrt (v : ℝ)) ^ 4 = (v : ℝ) ^ 2 := by
    calc
      _ = ((Real.sqrt (v : ℝ)) ^ 2) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt v.coe_nonneg]
  have hpush := hscale.lintegral_comp
    (f := fun x : ℝ => ENNReal.ofReal (‖x‖ ^ (4 : ℕ))) (by fun_prop)
  rw [← hpush]
  simp_rw [norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, hsqrt,
    ENNReal.ofReal_mul (sq_nonneg (v : ℝ))]
  exact lintegral_const_mul _ (by fun_prop)

/-- The Brownian fourth increment moment scales with the square of the time gap. -/
theorem brownianCoordinate_fourthIncrementMoment (s t : ℝ≥0) :
    (∫⁻ ω, ENNReal.ofReal (‖brownianCoordinate t ω - brownianCoordinate s ω‖ ^ (4 : ℕ))
      ∂brownianCylinderMeasure) =
      ENNReal.ofReal ((nndist (t : ℝ) (s : ℝ) : ℝ) ^ 2) *
        standardGaussianFourthMoment := by
  change (∫⁻ ω, ENNReal.ofReal (‖(brownianCoordinate t - brownianCoordinate s) ω‖ ^ (4 : ℕ))
    ∂brownianCylinderMeasure) = _
  rw [(brownianCoordinate_isPreBrownianReal.hasLaw_sub t s).lintegral_comp
    (f := fun x : ℝ => ENNReal.ofReal (‖x‖ ^ (4 : ℕ))) (by fun_prop)]
  exact gaussianReal_fourthMoment_scale _

end C187
