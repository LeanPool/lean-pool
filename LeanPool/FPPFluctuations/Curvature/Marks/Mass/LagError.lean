/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import LeanPool.FPPFluctuations.Curvature.Identity.Tel.Window
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-! Controlling the lag-integral contribution on an exceptional event (pl:4372). -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace FPPCurvature

private theorem mass_setIntegral_abs_le_of_eLpNorm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {E : Set Ω} (hE : MeasurableSet E) {f : Ω → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (h : eLpNorm f 2 P ≤ ENNReal.ofReal M) :
    ∫ ω in E, |f ω| ∂P ≤ M * Real.sqrt (P.real E) := by
  let g : Ω → ℝ := E.indicator fun _ => 1
  let u : Ω → ℝ := E.indicator fun ω => |f ω|
  have hg : Measurable g := measurable_const.indicator hE
  have hu : Measurable u := hf.norm.indicator hE
  have hun (ω : Ω) : 0 ≤ u ω := Set.indicator_nonneg (fun _ _ => abs_nonneg _) _
  have hfn : AEStronglyMeasurable (fun ω => |f ω|) P := hf.norm.aestronglyMeasurable
  have hLp : MemLp f 2 P :=
    (memLp_iff_eLpNorm_of_ne_zero (by norm_num : (2 : ℝ≥0∞) ≠ 0)).2
      (h.trans_lt ENNReal.ofReal_lt_top)
  have hI : Integrable f P := hLp.integrable (by norm_num)
  have hiu : Integrable u P := hI.abs.indicator hE
  have hmul : u = g • (fun ω => |f ω|) := by
    funext ω
    by_cases hw : ω ∈ E <;> simp [u, g, hw]
  let : ENNReal.HolderTriple (2 : ℝ≥0∞) 2 1 := ⟨by simpa only [inv_one] using
    ENNReal.inv_two_add_inv_two⟩
  have hh := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) hg.aestronglyMeasurable hfn
  rw [← hmul, eLpNorm_one_eq_lintegral_eNorm hu.aestronglyMeasurable] at hh
  have hu' : ENNReal.ofReal (∫ ω in E, |f ω| ∂P) = ∫⁻ ω, ‖u ω‖ₑ ∂P := by
    rw [← integral_indicator hE, ofReal_integral_eq_lintegral_ofReal hiu (ae_of_all _ hun)]
    simp only [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hun _)]
  rw [← hu'] at hh
  have hg' : eLpNorm g 2 P = ENNReal.ofReal (Real.sqrt (P.real E)) := by
    dsimp only [g]
    rw [eLpNorm_indicator_const hE.nullMeasurableSet (by norm_num) (by norm_num), eNorm_one,
      one_mul]
    norm_num
    rw [Measure.real, Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by
      norm_num),
      ENNReal.ofReal_toReal (measure_ne_top P E)]
  rw [hg'] at hh
  simp only [← Real.norm_eq_abs, eLpNorm_norm f hf.aestronglyMeasurable] at hh
  have he' := hh.trans (mul_le_mul_right h _)
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (Real.sqrt_nonneg _) hM), mul_comm] at he'
  exact he'

/-- Integrating the exceptional lag contribution costs the window length times the L²
bound and the square root of the exceptional probability. -/
theorem mass_lag_setIntegral_abs_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {E : Set Ω} (hE : MeasurableSet E)
    {f : Ω × ℝ → ℝ} (hf : Measurable f) {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (h : ∀ b ∈ Ioc (-T) T, eLpNorm (fun ω => f (ω, b)) 2 P ≤ ENNReal.ofReal M) :
    (∫ ω in E, |∫ b in (-T)..T, f (ω, b)| ∂P) ≤ (2 * T) * (M * Real.sqrt (P.real E)) := by
  let ν := (volume : Measure ℝ).restrict (Ioc (-T) T)
  have he : ∀ b ∈ Ioc (-T) T, Integrable (fun ω => f (ω, b)) (P.restrict E) ∧
      ∫ ω in E, |f (ω, b)| ∂P ≤ M * Real.sqrt (P.real E) := by
    intro b hb
    have hm := hf.comp (measurable_id.prodMk (measurable_const (a := b)))
    have hl := h b hb
    have hLp : MemLp (fun ω => f (ω, b)) 2 P :=
      (memLp_iff_eLpNorm_of_ne_zero (by norm_num : (2 : ℝ≥0∞) ≠ 0)).2
        (hl.trans_lt ENNReal.ofReal_lt_top)
    refine ⟨(hLp.integrable (by norm_num)).integrableOn, ?_⟩
    exact mass_setIntegral_abs_le_of_eLpNorm hE hm hM hl
  have hprod := tel_integrable_prod_on_window (P := P.restrict E) hf he
  have hinner : Integrable (fun ω => ∫ b, |f (ω, b)| ∂ν) (P.restrict E) :=
  hprod.abs.integral_prod_left
  have hl : -T ≤ T := by linarith only [hT]
  simp only [intervalIntegral.integral_of_le hl]
  have hI : Integrable (fun ω => ∫ b, f (ω, b) ∂ν) (P.restrict E) := hprod.integral_prod_left
  calc
    _ ≤ ∫ ω in E, ∫ b, |f (ω, b)| ∂ν ∂P :=
      integral_mono hI.abs hinner (fun ω => abs_integral_le_integral_abs)
    _ = ∫ b, ∫ ω in E, |f (ω, b)| ∂P ∂ν := by
      exact (integral_prod _ hprod.abs).symm.trans (integral_prod_symm _ hprod.abs)
    _ ≤ ∫ _b, M * Real.sqrt (P.real E) ∂ν :=
      integral_mono_ae hprod.abs.integral_prod_right (integrable_const _) <|
        (ae_restrict_mem measurableSet_Ioc).mono fun b hb => (he b hb).2
    _ = _ := by
      rw [integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith only [hT]), smul_eq_mul]
      ring

end FPPCurvature
