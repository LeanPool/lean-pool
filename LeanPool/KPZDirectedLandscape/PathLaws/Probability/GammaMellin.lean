/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Probability.Distributions.Gamma

/-! # Gamma mellin -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace PathLaws.GammaMellin

/-- The imaginary Mellin transform of a positive shape/rate Gamma variable.
This is the Gamma integral calculation used in Z, `cor:BLPP-Burke`.
The variable lies in the positive-real subtype, so its logarithm is in domain. -/
theorem imaginary_mellin (a rate t : ℝ) (ha : 0 < a) (hr : 0 < rate) :
    Integrable (fun g : {g : ℝ // 0 < g} =>
      Complex.exp (Complex.I * (t : ℂ) * (Real.log g.val : ℂ)))
      ((gammaMeasure a rate).comap Subtype.val) ∧
    (∫ g : {g : ℝ // 0 < g},
      Complex.exp (Complex.I * (t : ℂ) * (Real.log g.val : ℂ))
        ∂(gammaMeasure a rate).comap Subtype.val) =
      Complex.exp (-Complex.I * (t : ℂ) * (Real.log rate : ℂ)) *
        Complex.Gamma ((a : ℂ) + Complex.I * (t : ℂ)) /
          Complex.Gamma (a : ℂ) := by
  let : IsProbabilityMeasure (gammaMeasure a rate) :=
    isProbabilityMeasure_gammaMeasure ha hr
  -- The imaginary exponential has norm one, giving its integral domain.
  have hi : Integrable (fun g : ℝ =>
      Complex.exp (Complex.I * (t : ℂ) * (Real.log g : ℂ)))
      (gammaMeasure a rate) := by
    refine ⟨by fun_prop, .of_bounded (C := 1) (.of_forall (fun g => ?_))⟩
    simp only [Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      mul_zero, Real.exp_zero, le_refl]
  refine ⟨(integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mp hi.integrableOn, ?_⟩
  -- Restrict to positive variables and insert the Gamma density.
  trans ∫ g in Ioi (0 : ℝ),
    Complex.exp (Complex.I * (t : ℂ) * (Real.log g : ℂ)) ∂gammaMeasure a rate
  · exact integral_subtype_comap (s := Ioi (0 : ℝ)) measurableSet_Ioi
      (fun g : ℝ => Complex.exp (Complex.I * (t : ℂ) * (Real.log g : ℂ)))
  rw [gammaMeasure, restrict_withDensity measurableSet_Ioi]
  change (∫ g : ℝ, Complex.exp (Complex.I * (t : ℂ) * (Real.log g : ℂ))
    ∂(volume.restrict (Ioi 0)).withDensity
      (fun g => ENNReal.ofReal (gammaPDFReal a rate g))) = _
  rw [integral_withDensity_eq_integral_toReal_smul
      ((measurable_gammaPDFReal a rate).ennreal_ofReal)
      (by exact .of_forall (fun _ => ENNReal.ofReal_lt_top))]
  have hdensity : ∀ g ∈ Ioi (0 : ℝ),
      (ENNReal.ofReal (gammaPDFReal a rate g)).toReal •
        Complex.exp (Complex.I * (t : ℂ) * (Real.log g : ℂ)) =
      ((rate ^ a / Real.Gamma a : ℝ) : ℂ) *
        ((g : ℂ) ^ (((a : ℂ) + Complex.I * (t : ℂ)) - 1) *
          Complex.exp (-((rate : ℂ) * (g : ℂ)))) := by
    intro g hg
    have hg0 : 0 < g := hg
    have hpower : (g : ℂ) ^ (Complex.I * (t : ℂ)) =
        Complex.exp (Complex.I * (t : ℂ) * (Real.log g : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hg0.ne'),
        ← Complex.ofReal_log hg0.le]
      congr 1
      ring
    rw [ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr g),
      Complex.real_smul, gammaPDFReal, ite_eq_left hg0.le,
      Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_cpow hg0.le, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul]
    rw [show (a : ℂ) + Complex.I * (t : ℂ) - 1 =
      ((a : ℂ) - 1) + Complex.I * (t : ℂ) by ring,
      Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hg0.ne'), hpower]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hdensity, integral_const_mul]
  -- The standard Gamma integral evaluates the density-weighted power.
  have hshape : 0 < ((a : ℂ) + Complex.I * (t : ℂ)).re := by
    simpa only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero] using ha
  rw [Complex.integral_cpow_mul_exp_neg_mul_Ioi hshape hr]
  -- Separate the rate factor into its real normalization and imaginary power.
  have hrate : ((rate ^ a : ℝ) : ℂ) *
      (1 / (rate : ℂ)) ^ ((a : ℂ) + Complex.I * (t : ℂ)) =
      Complex.exp (-Complex.I * (t : ℂ) * (Real.log rate : ℂ)) := by
    rw [Real.rpow_def_of_pos hr, Complex.ofReal_exp, Complex.ofReal_mul,
      one_div, ← Complex.ofReal_inv,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero hr.ne')),
      ← Complex.ofReal_log (inv_nonneg.mpr hr.le), Real.log_inv,
      Complex.ofReal_neg, ← Complex.exp_add]
    congr 1
    ring
  rw [Complex.ofReal_div, ← Complex.Gamma_ofReal]
  calc
    _ = (((rate ^ a : ℝ) : ℂ) *
        (1 / (rate : ℂ)) ^ ((a : ℂ) + Complex.I * (t : ℂ))) *
          Complex.Gamma ((a : ℂ) + Complex.I * (t : ℂ)) /
            Complex.Gamma (a : ℂ) := by ring
    _ = _ := by rw [hrate]

end PathLaws.GammaMellin

end
