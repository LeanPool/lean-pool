/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! A uniform second-moment bound on a small event for exponentially localized radii. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace FPPLattice

private theorem powTransfer_fourth_moment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {Y : Ω → ℝ} (hm : Measurable Y)
    (hY : ∀ ω, 0 ≤ Y ω) {R c : ℝ} (hR : 0 < R) (hc : 0 < c)
    (htail : ∀ t : ℝ, 1 ≤ t → P {ω | t < Y ω} ≤ ENNReal.ofReal (R * Real.exp (-c * t))) :
    (∫⁻ ω, ENNReal.ofReal (Y ω ^ 4) ∂P) ≤
      ENNReal.ofReal (4 * (max R (Real.exp c) * ((1 / c) ^ (4 : ℝ) * Real.Gamma 4))) := by
  let Q := max R (Real.exp c)
  let g (t : ℝ) := Q * (Real.exp (-c * t) * t ^ (4 - 1 : ℝ))
  let f (t : ℝ) := Real.exp (-t) * t ^ (4 - 1 : ℝ)
  have hf : IntegrableOn f (Ioi 0) := Real.GammaIntegral_convergent (by norm_num)
  have hfc := (integrableOn_Ioi_comp_mul_left_iff f 0 hc).mpr (by simpa only [mul_zero] using hf)
  have hg : IntegrableOn g (Ioi 0) := by
    refine (hfc.const_mul (Q / c ^ (4 - 1 : ℝ))).congr ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have ht₀ : 0 ≤ t := (show 0 < t from ht).le
    dsimp only [f, g]
    rw [Real.mul_rpow hc.le ht₀, neg_mul]
    have hne := (Real.rpow_pos_of_pos hc (4 - 1 : ℝ)).ne'
    field_simp
  have hg₀ : 0 ≤ᵐ[volume.restrict (Ioi 0)] g := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    have hQ : 0 < Q := hR.trans_le (le_max_left _ _)
    dsimp only [g]
    positivity
  have hg_int : (∫ t in Ioi (0 : ℝ), g t) = Q * ((1 / c) ^ (4 : ℝ) * Real.Gamma 4) := by
    rw [show g = fun t => Q * (Real.exp (-c * t) * t ^ (4 - 1 : ℝ)) from rfl, integral_const_mul]
    congr 1
    simp_rw [neg_mul, mul_comm (Real.exp (-(c * _)))]
    exact Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 4) (by norm_num) hc
  have heq : (fun ω => ENNReal.ofReal (Y ω ^ 4)) =
      (fun ω => ENNReal.ofReal (Y ω ^ (4 : ℝ))) := by
    funext ω
    symm
    exact congrArg ENNReal.ofReal (Real.rpow_natCast (Y ω) 4)
  rw [heq, lintegral_rpow_eq_lintegral_meas_lt_mul P (Eventually.of_forall hY) hm.aemeasurable
      (by norm_num : (0 : ℝ) < 4), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ← hg_int,
    integral_eq_lintegral_of_nonneg_ae hg₀ hg.aestronglyMeasurable,
    ENNReal.ofReal_toReal ((hasFiniteIntegral_iff_ofReal hg₀).mp hg.hasFiniteIntegral).ne]
  refine mul_le_mul' le_rfl (lintegral_mono_ae ?_)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  have ht₀ : 0 < t := ht
  have hbound : P {ω | t < Y ω} ≤ ENNReal.ofReal (Q * Real.exp (-c * t)) := by
    by_cases h : 1 ≤ t
    · exact (htail t h).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (Real.exp_pos _).le))
    · have hq : (1 : ℝ) ≤ Real.exp c * Real.exp (-c * t) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith only [mul_nonneg hc.le (show 0 ≤ 1 - t by linarith)])
      exact (measure_mono (subset_univ _)).trans (by
        rw [measure_univ, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (hq.trans (mul_le_mul_of_nonneg_right
          (le_max_right _ _) (Real.exp_pos _).le)))
  change P {ω | t < Y ω} * ENNReal.ofReal (t ^ (4 - 1 : ℝ)) ≤ ENNReal.ofReal (g t)
  dsimp only [g]
  rw [← mul_assoc, ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' hbound le_rfl

theorem powTransfer_exists_restricted_second_moment (R c : ℝ) (hR : 0 < R) (hc : 0 < c) :
    ∃ B : ℝ, 0 < B ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {Y : Ω → ℝ}, Measurable Y →
    (∀ ω, 0 ≤ Y ω) →
    (∀ t : ℝ, 1 ≤ t → P {ω | t < Y ω} ≤ ENNReal.ofReal (R * Real.exp (-c * t))) →
    ∀ E : Set Ω, MeasurableSet E →
      (∫⁻ ω in E, ENNReal.ofReal (Y ω ^ 2) ∂P) ≤ ENNReal.ofReal B * (P E) ^ (1 / 2 : ℝ) := by
  let M := 4 * (max R (Real.exp c) * ((1 / c) ^ (4 : ℝ) * Real.Gamma 4))
  refine ⟨1 + |M| ^ (1 / 2 : ℝ), by positivity, ?_⟩
  intro Ω _ P _ Y hm hn htail E hE
  have h4 := powTransfer_fourth_moment P hm hn hR hc htail
  let U (ω : Ω) := ENNReal.ofReal (Y ω ^ 2)
  let V : Ω → ℝ≥0∞ := E.indicator (fun _ => 1)
  have hU : Measurable U := (hm.pow_const 2).ennreal_ofReal
  have hV : Measurable V := measurable_const.indicator hE
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have hUV := ENNReal.lintegral_mul_le_Lp_mul_Lq P hpq hU.aemeasurable hV.aemeasurable
  have hL : (fun ω => (U * V) ω) = E.indicator U := by
    funext ω
    by_cases h : ω ∈ E <;> simp [V, h]
  have hV₂ : (fun ω => V ω ^ (2 : ℝ)) = V := by
    funext ω
    by_cases h : ω ∈ E <;> simp [V, h]
  have hU₂ : (fun ω => U ω ^ (2 : ℝ)) = (fun ω => ENNReal.ofReal (Y ω ^ 4)) := by
    funext ω
    dsimp only [U]
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), Real.rpow_two, ← pow_mul]
  have hVi : (∫⁻ ω, V ω ∂P) = P E := by rw [lintegral_indicator_const hE, one_mul]
  rw [hL, lintegral_indicator hE, hU₂, hV₂, hVi] at hUV
  refine hUV.trans (mul_le_mul' ?_ le_rfl)
  have hM : ENNReal.ofReal M ≤ ENNReal.ofReal |M| := ENNReal.ofReal_le_ofReal (le_abs_self _)
  have hrad := ENNReal.rpow_le_rpow (h4.trans hM) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg M) (by norm_num)] at hrad
  exact hrad.trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left zero_le_one))

end FPPLattice
