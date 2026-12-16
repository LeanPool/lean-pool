/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Second moments and exceptional-event estimates from the first-hit tails. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPLattice

private theorem regCancel_fourth_primitive (y : ℝ) :
    (∫ x in (0 : ℝ)..y, 4 * x ^ (3 : ℕ)) = y ^ (4 : ℕ) := by
  rw [intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  ring

/-- A stretched exponential tail at scale q controls the second moment at scale q². -/
theorem regCancel_moments {Ω : Type*} [MeasurableSpace Ω] (K : ℝ) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Ω → ℝ), Measurable X → ∀ q : ℝ, 0 < q →
      (∀ x : ℝ, 1 ≤ x → P {ω | q * x ^ 2 < |X ω|} ≤
        ENNReal.ofReal (K * Real.exp (-x))) →
      Integrable X P ∧ Integrable (fun ω => X ω ^ 2) P ∧
        (∫ ω, X ω ^ 2 ∂P) ≤ (C * q) ^ 2 ∧ |∫ ω, X ω ∂P| ≤ C * q := by
  let L := max K (Real.exp 1)
  let g (x : ℝ) := L * Real.exp (-x) * (4 * x ^ (3 : ℕ))
  have hg : IntegrableOn g (Ioi 0) := by
    have h := (Real.GammaIntegral_convergent (s := 4) (by norm_num)).const_mul (4 * L)
    rw [show g = (fun x : ℝ => (4 * L) * (Real.exp (-x) * x ^ ((4 : ℝ) - 1))) by
      ext x
      simp only [g, show (4 : ℝ) - 1 = 3 by norm_num, Real.rpow_ofNat]
      ring]
    exact h
  let D := ∫ x in Ioi (0 : ℝ), g x
  have hg₀ : 0 ≤ᵐ[volume.restrict (Ioi 0)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx₀ : 0 < x := hx
    dsimp [g, L]
    positivity
  have hD : 0 ≤ D := integral_nonneg_of_ae hg₀
  let C := Real.sqrt (D + 1)
  have hC : 0 < C := Real.sqrt_pos.mpr (by linarith)
  refine ⟨C, hC, ?_⟩
  intro P _ X hX q hq htail
  let Y (ω : Ω) := Real.sqrt (|X ω| / q)
  have hY : Measurable Y := ((continuous_abs.measurable.comp hX).div_const q).sqrt
  have hYY (ω : Ω) : Y ω ^ 4 = X ω ^ 2 / q ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul,
      Real.sq_sqrt (div_nonneg (abs_nonneg _) hq.le), div_pow, sq_abs]
  have hbound (x : ℝ) (hx : 0 < x) :
      P {ω | x < Y ω} ≤ ENNReal.ofReal (L * Real.exp (-x)) := by
    by_cases h : 1 ≤ x
    · have hset : {ω | x < Y ω} = {ω | q * x ^ 2 < |X ω|} := by
        ext ω
        change x < Y ω ↔ q * x ^ 2 < |X ω|
        rw [← sq_lt_sq₀ hx.le (Real.sqrt_nonneg _),
          Real.sq_sqrt (div_nonneg (abs_nonneg _) hq.le), lt_div_iff₀ hq, mul_comm]
      rw [hset]
      exact (htail x h).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)))
    · have hL : Real.exp 1 ≤ L := le_max_right _ _
      calc
        _ ≤ 1 := prob_le_one
        _ ≤ _ := by
          rw [← ENNReal.ofReal_one]
          apply ENNReal.ofReal_le_ofReal
          calc
            1 ≤ Real.exp (1 - x) := Real.one_le_exp_iff.mpr (by linarith)
            _ = Real.exp 1 * Real.exp (-x) := by rw [sub_eq_add_neg, Real.exp_add]
            _ ≤ _ := mul_le_mul_of_nonneg_right hL (Real.exp_nonneg _)
  let Z (ω : Ω) := X ω ^ 2 / q ^ 2
  have hZms : Measurable Z := (hX.pow_const 2).div_const _
  have hZ₀ : ∀ ω, 0 ≤ Z ω := fun _ => by dsimp [Z]; positivity
  have hZ : (∫⁻ ω, ENNReal.ofReal (Z ω) ∂P) ≤ ENNReal.ofReal D := by
    have he (ω : Ω) : Z ω = ∫ x in (0 : ℝ)..Y ω, 4 * x ^ (3 : ℕ) :=
      (hYY ω).symm.trans (regCancel_fourth_primitive _).symm
    simp_rw [he]
    rw [lintegral_comp_eq_lintegral_meas_lt_mul P
      (ae_of_all _ fun ω => Real.sqrt_nonneg (|X ω| / q)) hY.aemeasurable
      (fun x _ => (show Continuous (fun x : ℝ => 4 * x ^ (3 : ℕ)) by fun_prop).intervalIntegrable _
        _)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx₀ : 0 < x := hx
        positivity)]
    have hgfin := (lintegral_ofReal_ne_top_iff_integrable hg.aestronglyMeasurable hg₀).mpr hg
    dsimp only [D]
    rw [integral_eq_lintegral_of_nonneg_ae hg₀ hg.aestronglyMeasurable, ENNReal.ofReal_toReal hgfin]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx₀ : 0 < x := hx
    change P {ω | x < Y ω} * ENNReal.ofReal (4 * x ^ (3 : ℕ)) ≤
      ENNReal.ofReal ((L * Real.exp (-x)) * (4 * x ^ (3 : ℕ)))
    rw [ENNReal.ofReal_mul (show 0 ≤ L * Real.exp (-x) by dsimp [L]; positivity)]
    exact mul_le_mul' (hbound x hx₀) le_rfl
  have hZi : Integrable Z P :=
    (lintegral_ofReal_ne_top_iff_integrable hZms.aestronglyMeasurable
      (ae_of_all _ hZ₀)).mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hZ)
  have hZint : (∫ ω, Z ω ∂P) ≤ D := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hZ₀) hZms.aestronglyMeasurable]
    simpa only [ENNReal.toReal_ofReal hD] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hZ
  have hsq (ω : Ω) : X ω ^ 2 = q ^ 2 * Z ω := by dsimp [Z]; field_simp
  have hXi : Integrable (fun ω => X ω ^ 2) P := by
    simp_rw [hsq]
    exact hZi.const_mul _
  have hXp : MemLp X 2 P := (memLp_two_iff_integrable_sq hX.aestronglyMeasurable).mpr hXi
  have hCq : 0 ≤ C * q := mul_nonneg hC.le hq.le
  have hXbound : (∫ ω, X ω ^ 2 ∂P) ≤ (C * q) ^ 2 := by
    simp_rw [hsq]
    rw [integral_const_mul, mul_pow, Real.sq_sqrt (show 0 ≤ D + 1 by linarith), mul_comm (D + 1)]
    exact mul_le_mul_of_nonneg_left (hZint.trans (le_add_of_nonneg_right zero_le_one)) (sq_nonneg _)
  refine ⟨hXp.integrable (by norm_num), hXi, hXbound, (sq_le_sq₀ (abs_nonneg _) hCq).mp ?_⟩
  rw [sq_abs]
  exact (sub_nonneg.mp (variance_eq_sub hXp ▸ variance_nonneg X P)).trans hXbound

end FPPLattice
