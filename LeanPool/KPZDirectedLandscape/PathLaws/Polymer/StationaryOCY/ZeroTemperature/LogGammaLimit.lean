/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.RZeroTemperatureLimit
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.ScaledLogGammaLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.Probability.GammaMellin

/-! # Log gamma limit -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace PathLaws.StationaryOCY

private theorem scaled_transform (r : ℝ) (β : PositiveReal) :
    Integrable (fun z : ℝ => Complex.exp (Complex.I * (r : ℂ) * z))
      (scaledLogGammaLaw β) ∧
    (∫ z : ℝ, Complex.exp (Complex.I * (r : ℂ) * z)
      ∂scaledLogGammaLaw β) =
      Complex.exp (2 * Complex.I * (r : ℂ) / (β.val : ℂ) *
        (Real.log β.val : ℂ)) *
      Complex.Gamma ((1 + Complex.I * (r : ℂ)) / (β.val : ℂ)) /
        Complex.Gamma ((β.val⁻¹ : ℝ) : ℂ) := by
  -- Apply the positive-subtype Mellin formula at the stationary parameters.
  obtain ⟨hi, heq⟩ := GammaMellin.imaginary_mellin β.val⁻¹ (β.val ^ 2)⁻¹
    (r / β.val) (inv_pos.mpr β.property) (inv_pos.mpr (sq_pos_of_pos β.property))
  have hm : Measurable (fun g : PositiveReal => β.val⁻¹ * Real.log g.val) := by
    fun_prop
  have ht : StronglyMeasurable (fun z : ℝ =>
      Complex.exp (Complex.I * (r : ℂ) * z)) := by fun_prop
  have hcomp : (fun g : PositiveReal =>
      Complex.exp (Complex.I * (r : ℂ) * (β.val⁻¹ * Real.log g.val : ℝ))) =
      (fun g : PositiveReal =>
        Complex.exp (Complex.I * ((r / β.val : ℝ) : ℂ) * (Real.log g.val : ℂ))) := by
    funext g
    congr 1
    simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_div]
    ring
  -- Push the transform through the guarded logarithmic map.
  constructor
  · change Integrable _ (((gammaMeasure β.val⁻¹ (β.val ^ 2)⁻¹).comap
      (Subtype.val : PositiveReal → ℝ)).map (fun g => β.val⁻¹ * Real.log g.val))
    apply (integrable_map_measure ht.aestronglyMeasurable hm.aemeasurable).mpr
    change Integrable (fun g : PositiveReal =>
      Complex.exp (Complex.I * (r : ℂ) * (β.val⁻¹ * Real.log g.val : ℝ))) _
    rw [hcomp]
    exact hi
  · change (∫ z : ℝ, Complex.exp (Complex.I * (r : ℂ) * z)
      ∂((gammaMeasure β.val⁻¹ (β.val ^ 2)⁻¹).comap
        (Subtype.val : PositiveReal → ℝ)).map (fun g => β.val⁻¹ * Real.log g.val)) = _
    rw [integral_map hm.aemeasurable ht.aestronglyMeasurable]
    change (∫ g : PositiveReal,
      Complex.exp (Complex.I * (r : ℂ) * (β.val⁻¹ * Real.log g.val : ℝ)) ∂_) = _
    rw [hcomp, heq]
    have hshape : ((β.val⁻¹ : ℝ) : ℂ) + Complex.I * ((r / β.val : ℝ) : ℂ) =
        (1 + Complex.I * (r : ℂ)) / (β.val : ℂ) := by
      simp only [Complex.ofReal_inv, Complex.ofReal_div]
      ring
    have hrate : -Complex.I * ((r / β.val : ℝ) : ℂ) *
        (Real.log ((β.val ^ 2)⁻¹) : ℂ) =
        2 * Complex.I * (r : ℂ) / (β.val : ℂ) * (Real.log β.val : ℂ) := by
      rw [Real.log_inv, Real.log_pow]
      push_cast
      ring
    rw [hshape, hrate]

/-- The scaled log-Gamma transform converges to that of a negative unit
exponential variable, as calculated in Z, `cor:BLPP-Burke`.
The transform is integrable at every positive temperature. -/
theorem scaled_log_gamma_transform_limit (r : ℝ) :
    (∀ β : PositiveReal,
      Integrable (fun z : ℝ =>
        Complex.exp (Complex.I * (r : ℂ) * z))
        (scaledLogGammaLaw β) ∧
      (∫ z : ℝ, Complex.exp (Complex.I * (r : ℂ) * z)
        ∂scaledLogGammaLaw β) =
        Complex.exp
          (2 * Complex.I * (r : ℂ) / (β.val : ℂ) *
            (Real.log β.val : ℂ)) *
          Complex.Gamma
            ((1 + Complex.I * (r : ℂ)) / (β.val : ℂ)) /
          Complex.Gamma ((β.val⁻¹ : ℝ) : ℂ)) ∧
    Filter.Tendsto
      (fun β : PositiveReal =>
        ∫ z : ℝ, Complex.exp (Complex.I * (r : ℂ) * z)
          ∂scaledLogGammaLaw β)
      R.zeroTemperatureLimit
      (𝓝 ((1 + Complex.I * (r : ℂ))⁻¹)) := by
  refine ⟨scaled_transform r, ?_⟩
  let c : ℂ := 1 + Complex.I * (r : ℂ)
  have hc : c ≠ 0 := by
    intro h
    have hreal := congrArg Complex.re h
    simp only [c, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero,
      sub_zero, add_zero, Complex.zero_re] at hreal
    exact one_ne_zero hreal
  have hβ : Tendsto (fun β : PositiveReal => β.val) R.zeroTemperatureLimit atTop :=
    tendsto_comap
  have hinv : Tendsto (fun β : PositiveReal => ((β.val⁻¹ : ℝ) : ℂ))
      R.zeroTemperatureLimit (𝓝 0) := by
    exact_mod_cast (tendsto_inv_atTop_zero.comp hβ).ofReal
  have hcinv : Tendsto (fun β : PositiveReal => c / (β.val : ℂ))
      R.zeroTemperatureLimit (𝓝 0) := by
    simpa only [div_eq_mul_inv, Complex.ofReal_inv, mul_zero] using hinv.const_mul c
  -- Both Gamma arguments approach zero through nonzero values.
  have harg : Tendsto (fun β : PositiveReal => c / (β.val : ℂ))
      R.zeroTemperatureLimit (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hcinv, .of_forall (fun β =>
      div_ne_zero hc (Complex.ofReal_ne_zero.mpr β.property.ne'))⟩
  have harg0 : Tendsto (fun β : PositiveReal => ((β.val⁻¹ : ℝ) : ℂ))
      R.zeroTemperatureLimit (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hinv, .of_forall (fun β =>
      Complex.ofReal_ne_zero.mpr (inv_ne_zero β.property.ne'))⟩
  have hgamma := Complex.tendsto_self_mul_Gamma_nhds_zero.comp harg
  have hgamma0 := Complex.tendsto_self_mul_Gamma_nhds_zero.comp harg0
  -- Dividing the two normalized Gamma functions leaves the factor 1/c.
  have hratio : Tendsto (fun β : PositiveReal =>
      Complex.Gamma (c / (β.val : ℂ)) / Complex.Gamma ((β.val⁻¹ : ℝ) : ℂ))
      R.zeroTemperatureLimit (𝓝 c⁻¹) := by
    have h := (hgamma.div hgamma0 one_ne_zero).const_mul c⁻¹
    simp only [div_self one_ne_zero, mul_one] at h
    convert h using 1
    funext β
    change Complex.Gamma (c / (β.val : ℂ)) / Complex.Gamma ((β.val⁻¹ : ℝ) : ℂ) =
      c⁻¹ * ((c / (β.val : ℂ) * Complex.Gamma (c / (β.val : ℂ))) /
        (((β.val⁻¹ : ℝ) : ℂ) * Complex.Gamma ((β.val⁻¹ : ℝ) : ℂ)))
    rw [Complex.ofReal_inv]
    field_simp [hc, Complex.ofReal_ne_zero.mpr β.property.ne']
  -- The remaining exponential tends to one because log β / β tends to zero.
  have hlog : Tendsto (fun β : PositiveReal => Real.log β.val / β.val)
      R.zeroTemperatureLimit (𝓝 0) := by
    simpa only [pow_one, one_mul, add_zero, Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hβ
  have hphase : Tendsto (fun β : PositiveReal =>
      2 * Complex.I * (r : ℂ) / (β.val : ℂ) * (Real.log β.val : ℂ))
      R.zeroTemperatureLimit (𝓝 0) := by
    convert hlog.ofReal.const_mul (2 * Complex.I * (r : ℂ)) using 1
    · funext β
      push_cast
      ring
    · simp only [Complex.ofReal_zero, mul_zero]
  have hexp := Complex.continuous_exp.continuousAt.tendsto.comp hphase
  have hlimit := hexp.mul hratio
  simp only [Complex.exp_zero, one_mul] at hlimit
  apply hlimit.congr
  intro β
  dsimp only [Function.comp_def, c]
  rw [(scaled_transform r β).2]
  ring

end PathLaws.StationaryOCY

end
