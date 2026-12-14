/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! # First and second moments of the stretched-exponential tail -/

public section

namespace FPPLattice

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

private theorem powFluc_layer_cake {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hY : Measurable Y) (hY₀ : ∀ ω, 0 ≤ Y ω)
    (htail : ∀ x : ℝ, 1 ≤ x → P {ω | x < Y ω} ≤ ENNReal.ofReal (Real.exp (-x)))
    {q : ℝ} (hq : 0 < q) :
    (∫⁻ ω, ENNReal.ofReal (Y ω ^ q) ∂P) ≤
      ENNReal.ofReal (q * (Real.exp 1 * Real.Gamma q)) := by
  let g (t : ℝ) := Real.exp 1 * (Real.exp (-t) * t ^ (q - 1))
  have hg : IntegrableOn g (Ioi 0) := (Real.GammaIntegral_convergent hq).const_mul _
  have hg₀ : 0 ≤ᵐ[volume.restrict (Ioi 0)] g := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (le_of_lt ht) _))
  have hg_int : (∫ t in Ioi (0 : ℝ), g t) = Real.exp 1 * Real.Gamma q := by
    rw [show g = fun t => Real.exp 1 * (Real.exp (-t) * t ^ (q - 1)) from rfl,
      integral_const_mul, ← Real.Gamma_eq_integral hq]
  have hI : 0 ≤ Real.exp 1 * Real.Gamma q := hg_int ▸ integral_nonneg_of_ae hg₀
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul P (Eventually.of_forall hY₀) hY.aemeasurable hq,
    ENNReal.ofReal_mul hq.le, ← hg_int,
    integral_eq_lintegral_of_nonneg_ae hg₀ hg.aestronglyMeasurable,
    ENNReal.ofReal_toReal
      ((hasFiniteIntegral_iff_ofReal hg₀).mp hg.hasFiniteIntegral).ne]
  refine mul_le_mul' le_rfl (lintegral_mono_ae ?_)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  have ht₀ : 0 < t := ht
  have hbound : P {ω | t < Y ω} ≤ ENNReal.ofReal (Real.exp 1 * Real.exp (-t)) := by
    by_cases h : 1 ≤ t
    · exact (htail t h).trans (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left
        (Real.exp_pos _).le (Real.one_le_exp (by norm_num))))
    · calc
        P {ω | t < Y ω} ≤ P univ := measure_mono (subset_univ _)
        _ = ENNReal.ofReal 1 := by rw [measure_univ, ENNReal.ofReal_one]
        _ ≤ _ := by
          rw [← Real.exp_add]
          exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by linarith))
  change P {ω | t < Y ω} * ENNReal.ofReal (t ^ (q - 1)) ≤ ENNReal.ofReal (g t)
  dsimp only [g]
  rw [← mul_assoc, ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' hbound le_rfl

/-- A stretched-exponential tail for a real random variable controls its variance and
mean excess at the same scale, by integrating the centered first and second moments. -/
theorem powFluc_moments_of_tail {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {X : Ω → ℝ}, Measurable X → ∀ {a b : ℝ}, 0 < b →
      (∀ x : ℝ, 1 ≤ x →
        P {ω | b * x ^ 2 < |X ω - a|} ≤ ENNReal.ofReal (Real.exp (-x))) →
      evariance X P ≤ ENNReal.ofReal ((K * b) ^ 2) ∧ (∫ ω, X ω ∂P) - a ≤ K * b := by
  let M (q : ℝ) := q * (Real.exp 1 * Real.Gamma q)
  let K := 1 + |M 2| + |M 4|
  have hK : 1 ≤ K := by dsimp [K]; linarith only [abs_nonneg (M 2), abs_nonneg (M 4)]
  have hK₂ : M 2 ≤ K := by
    dsimp [K]
    linarith only [le_abs_self (M 2), abs_nonneg (M 4)]
  have hK₄ : M 4 ≤ K ^ 2 := by
    have h : M 4 ≤ K := by
      dsimp [K]
      linarith only [le_abs_self (M 4), abs_nonneg (M 2)]
    exact h.trans (by nlinarith only [hK, sq_nonneg (K - 1)])
  refine ⟨K, hK, ?_⟩
  intro X hX a b hb htail
  let Z (ω : Ω) := (X ω - a) / b
  let Y (ω : Ω) := Real.sqrt |Z ω|
  have hZ : Measurable Z := (hX.sub_const a).div_const b
  have hY : Measurable Y := Real.continuous_sqrt.measurable.comp (continuous_abs.measurable.comp hZ)
  have hY₂ (ω : Ω) : Y ω ^ 2 = |Z ω| := Real.sq_sqrt (abs_nonneg _)
  have hY₄ (ω : Ω) : Y ω ^ 4 = Z ω ^ 2 := by
    rw [show 4 = 2 * 2 by decide, pow_mul, hY₂, sq_abs]
  have hYtail (x : ℝ) (hx : 1 ≤ x) :
      P {ω | x < Y ω} ≤ ENNReal.ofReal (Real.exp (-x)) := by
    refine (measure_mono ?_).trans (htail x hx)
    intro ω hω
    change x < Y ω at hω
    have hsq := pow_lt_pow_left₀ hω (zero_le_one.trans hx) (by decide : 2 ≠ 0)
    rw [hY₂] at hsq
    change b * x ^ 2 < |X ω - a|
    change x ^ 2 < |(X ω - a) / b| at hsq
    rwa [abs_div, abs_of_pos hb, lt_div_iff₀ hb, mul_comm] at hsq
  have hmoment (q : ℝ) (hq : 0 < q) :=
    powFluc_layer_cake P hY (fun _ => Real.sqrt_nonneg _) hYtail hq
  have hfirst : (∫⁻ ω, ENNReal.ofReal |Z ω| ∂P) ≤ ENNReal.ofReal K := by
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal hK₂)
    have h := hmoment (↑(2 : ℕ)) (by norm_num)
    simp only [Real.rpow_natCast] at h
    simpa only [hY₂, Nat.cast_ofNat, M] using h
  have hsecond : (∫⁻ ω, ENNReal.ofReal (Z ω ^ 2) ∂P) ≤ ENNReal.ofReal (K ^ 2) := by
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal hK₄)
    have h := hmoment (↑(4 : ℕ)) (by norm_num)
    simp only [Real.rpow_natCast] at h
    simpa only [hY₄, Nat.cast_ofNat, M] using h
  have hZsq : Integrable (fun ω => Z ω ^ 2) P :=
    ⟨(hZ.pow_const _).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω => sq_nonneg (Z ω))).2
        (hsecond.trans_lt ENNReal.ofReal_lt_top)⟩
  have hZlp : MemLp Z 2 P := (memLp_two_iff_integrable_sq hZ.aestronglyMeasurable).2 hZsq
  have hZint := hZlp.integrable one_le_two
  have hrecover : X = fun ω => b * Z ω + a := by
    funext ω
    dsimp only [Z]
    rw [mul_div_cancel₀ _ hb.ne', sub_add_cancel]
  have hXlp : MemLp X 2 P := by
    rw [hrecover]
    exact (hZlp.const_mul b).add (memLp_const a)
  constructor
  · rw [← ofReal_variance hXlp]
    apply ENNReal.ofReal_le_ofReal
    have hvar : variance X P = b ^ 2 * variance Z P := by
      rw [hrecover, variance_add_const ((hZ.const_mul b).aestronglyMeasurable), variance_const_mul]
    rw [hvar, mul_comm K b, mul_pow]
    have hreal : (∫ ω, Z ω ^ 2 ∂P) ≤ K ^ 2 := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => sq_nonneg (Z ω))
        (hZ.pow_const _).aestronglyMeasurable]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsecond).trans_eq
        (ENNReal.toReal_ofReal (sq_nonneg _))
    exact mul_le_mul_of_nonneg_left
      ((variance_le_expectation_sq hZ.aestronglyMeasurable).trans hreal) (sq_nonneg _)
  · have hreal : (∫ ω, |Z ω| ∂P) ≤ K := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => abs_nonneg (Z ω))
        hZint.abs.aestronglyMeasurable]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hfirst).trans_eq
        (ENNReal.toReal_ofReal (zero_le_one.trans hK))
    have hmean : (∫ ω, Z ω ∂P) ≤ K :=
      (integral_mono hZint hZint.abs (fun _ => le_abs_self _)).trans hreal
    rw [hrecover, integral_add (hZint.const_mul b) (integrable_const a),
      integral_const_mul, integral_const, probReal_univ, one_smul, add_sub_cancel_right, mul_comm K
      b]
    exact mul_le_mul_of_nonneg_left hmean hb.le

end FPPLattice
