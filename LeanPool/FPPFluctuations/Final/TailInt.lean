/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Integrating the upper tail at exponent three halves -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace FPPFluctuations.Final

/-- Integration of a `ψ_{3/2}` tail (l.812, "Integration"), pure: the constant depends only on the
tail parameters. -/
theorem lintegral_exp_rpow_le_two_of_tail : ∀ c u₀ : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ) (S : ℝ),
      0 < S → AEMeasurable Y P →
      (∀ u : ℝ, u₀ ≤ u → P {ω | u * S < |Y ω|} ≤ ENNReal.ofReal (Real.exp (-(c * u ^ ((3 : ℝ) /
      2))))) →
      ∫⁻ ω, ENNReal.ofReal (Real.exp ((|Y ω| / (C * S)) ^ ((3 : ℝ) / 2))) ∂P ≤ 2 := by
  intro c u₀ hc
  let T := Real.log (3 / 2)
  have hT : 0 < T := Real.log_pos (by norm_num)
  let C := max 1 (max (u₀ / T ^ ((2 : ℝ) / 3)) (3 / c))
  have hC1 : 1 ≤ C := le_max_left _ _
  have hC : 0 < C := zero_lt_one.trans_le hC1
  have hCp : 3 ≤ c * C ^ ((3 : ℝ) / 2) := by
    have h := (div_le_iff₀ hc).mp ((le_max_right _ _).trans (le_max_right 1 _)
      : 3 / c ≤ C)
    have hCpow : C ≤ C ^ ((3 : ℝ) / 2) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hC1 (show (1 : ℝ) ≤ 3 / 2 by norm_num)
    calc
      3 ≤ c * C := by simpa only [mul_comm] using h
      _ ≤ _ := mul_le_mul_of_nonneg_left hCpow hc.le
  refine ⟨C, hC, ?_⟩
  intro Ω _ P _ Y S hS hY htail
  let Z : Ω → ℝ := fun ω => (|Y ω| / (C * S)) ^ ((3 : ℝ) / 2)
  have hCS : 0 < C * S := mul_pos hC hS
  have hZ : ∀ ω, 0 ≤ Z ω := fun ω =>
    Real.rpow_nonneg (div_nonneg (abs_nonneg _) hCS.le) _
  have hZm : AEMeasurable Z P :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 2)).measurable.comp_aemeasurable
      ((continuous_abs.measurable.comp_aemeasurable hY).div_const _)
  have hZtail (t : ℝ) (ht : T < t) : P {ω | t < Z ω} ≤ ENNReal.ofReal (Real.exp (-(3 * t))) := by
    have ht0 := hT.trans ht
    let u := C * t ^ ((2 : ℝ) / 3)
    have hu : u₀ ≤ u := by
      have h := (div_le_iff₀ (Real.rpow_pos_of_pos hT _)).mp
        ((le_max_left _ _).trans (le_max_right 1 _) : u₀ / T ^ ((2 : ℝ) / 3) ≤ C)
      exact h.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hT.le ht.le (by norm_num)) hC.le)
    have hpower : (t ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2) = t := by
      rw [← Real.rpow_mul ht0.le, show (2 : ℝ) / 3 * (3 / 2) = 1 by norm_num, Real.rpow_one]
    have hset : {ω | t < Z ω} = {ω | u * S < |Y ω|} := by
      ext ω
      change t < (|Y ω| / (C * S)) ^ ((3 : ℝ) / 2) ↔ u * S < |Y ω|
      conv_lhs => rw [← hpower]
      rw [Real.rpow_lt_rpow_iff (Real.rpow_nonneg ht0.le _)
        (div_nonneg (abs_nonneg _) hCS.le) (by norm_num), lt_div_iff₀ hCS]
      dsimp [u]
      rw [mul_left_comm, mul_assoc]
    have hupow : u ^ ((3 : ℝ) / 2) = C ^ ((3 : ℝ) / 2) * t := by
      dsimp [u]
      rw [Real.mul_rpow hC.le (Real.rpow_nonneg ht0.le _), hpower]
    rw [hset]
    refine (htail u hu).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    rw [hupow, ← mul_assoc, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right hCp ht0.le
  let f : ℝ → ℝ≥0∞ := fun t => P {ω | t < Z ω} * ENNReal.ofReal (Real.exp t)
  have hlayer : (∫⁻ ω, ENNReal.ofReal (Real.exp (Z ω) - 1) ∂P) =
      ∫⁻ t in Ioi (0 : ℝ), f t := by
    simpa only [integral_exp, Real.exp_zero] using
      (lintegral_comp_eq_lintegral_meas_lt_mul P (ae_of_all _ hZ) hZm
        (fun t _ => Real.continuous_exp.intervalIntegrable 0 t)
        (ae_of_all _ fun t => (Real.exp_pos t).le))
  have hsmall : (∫⁻ t in Ioc (0 : ℝ) T, f t) ≤ ENNReal.ofReal (1 / 2) := by
    calc
      _ ≤ ∫⁻ t in Ioc (0 : ℝ) T, ENNReal.ofReal (Real.exp t) := by
        apply lintegral_mono
        intro t
        exact mul_le_of_le_one_left' (by simpa only [measure_univ] using
          (measure_mono (subset_univ {ω | t < Z ω}) : P {ω | t < Z ω} ≤ P univ))
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal
          (Real.continuous_exp.intervalIntegrable 0 T).1 (ae_of_all _ fun t => (Real.exp_pos t).le),
          ← intervalIntegral.integral_of_le hT.le, integral_exp, Real.exp_zero,
          Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2)]
        norm_num
  have hlarge : (∫⁻ t in Ioi T, f t) ≤ ENNReal.ofReal (1 / 2) := by
    calc
      _ ≤ ∫⁻ t in Ioi T, ENNReal.ofReal (Real.exp (-2 * t)) := by
        apply setLIntegral_mono' measurableSet_Ioi
        intro t ht
        calc
          f t ≤ ENNReal.ofReal (Real.exp (-(3 * t))) * ENNReal.ofReal (Real.exp t) :=
            mul_le_mul_left (hZtail t ht) _
          _ = _ := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            congr 2
            ring
      _ = ENNReal.ofReal (Real.exp (-2 * T) / 2) := by
        rw [← ofReal_integral_eq_lintegral_ofReal
          (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) T)
          (ae_of_all _ fun t => (Real.exp_pos (-2 * t)).le),
          integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0)]
        congr 1
        ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
        (Real.exp_le_one_iff.mpr (by linarith only [hT])) (by norm_num))
  have hsplit : (Ioc (0 : ℝ) T) ∪ Ioi T = Ioi 0 := Ioc_union_Ioi_eq_Ioi hT.le
  change (∫⁻ ω, ENNReal.ofReal (Real.exp (Z ω)) ∂P) ≤ 2
  calc
    _ = (∫⁻ ω, ENNReal.ofReal (Real.exp (Z ω) - 1) ∂P) + 1 := by
      have hone : (∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P) = 1 := by
        rw [lintegral_const, measure_univ, mul_one]
      rw [← hone, ← lintegral_add_right _ (measurable_const : Measurable (fun _ : Ω => (1 : ℝ≥0∞)))]
      apply lintegral_congr
      intro ω
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add
        (sub_nonneg.mpr (Real.one_le_exp (hZ ω))) zero_le_one, sub_add_cancel]
    _ ≤ _ := by
      rw [hlayer, ← hsplit, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
      calc
        _ ≤ ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) + 1 :=
          add_le_add_left (add_le_add hsmall hlarge) _
        _ = 2 := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          norm_num

end FPPFluctuations.Final
