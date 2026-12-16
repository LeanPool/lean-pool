/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.Total.Integration
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! The sum of the radii contributions and the exceptional-set contribution. -/

public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace FPPCurvature

theorem encounterMomentRoot_mono {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {p : ℝ} (hp : 0 < p) {V V' : Ω → ℝ≥0∞} (h : ∀ ω, V ω ≤ V' ω) :
    encounterMomentRoot P p V ≤ encounterMomentRoot P p V' :=
  ENNReal.rpow_le_rpow (lintegral_mono fun ω => ENNReal.rpow_le_rpow (h ω) hp.le)
    (one_div_nonneg.mpr hp.le)

theorem encounterMomentRoot_const_mul {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {p : ℝ} (hp : 0 < p) (V : Ω → ℝ≥0∞) (hV : Measurable V) (M : ℝ≥0∞) :
    encounterMomentRoot P p (fun ω => M * V ω) = M * encounterMomentRoot P p V := by
  unfold encounterMomentRoot
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  rw [lintegral_const_mul _ (hV.pow_const _), ENNReal.mul_rpow_of_nonneg _ _
    (one_div_nonneg.mpr hp.le), ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]

theorem encounterMomentRoot_exception {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {p : ℝ} (hp : 0 < p) (B : Set Ω) (hB : MeasurableSet B) (U : ℝ≥0∞) :
    encounterMomentRoot P p (B.indicator fun _ => U) = U * (P B) ^ (1 / p) := by
  have he : B.indicator (fun _ => U) = fun ω => U * B.indicator (fun _ => 1) ω := by
    funext ω
    by_cases h : ω ∈ B <;> simp [h]
  rw [he, encounterMomentRoot_const_mul P hp _ (Measurable.indicator measurable_const hB)]
  unfold encounterMomentRoot
  have he' : (fun ω => (B.indicator (fun _ => (1 : ℝ≥0∞)) ω) ^ p) = B.indicator (fun _ => 1) := by
    funext ω
    by_cases h : ω ∈ B <;> simp [h, ENNReal.zero_rpow_of_pos hp]
  rw [he', lintegral_indicator hB, lintegral_const, Measure.restrict_apply_univ, one_mul]

theorem encounterMomentRoot_add_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {p : ℝ} (hp : 1 ≤ p) {V U : Ω → ℝ≥0∞} (hV : Measurable V) (hU : Measurable U) :
    encounterMomentRoot P p (V + U) ≤ encounterMomentRoot P p V + encounterMomentRoot P p U :=
  ENNReal.lintegral_Lp_add_le hV.aemeasurable hU.aemeasurable hp

theorem lintegral_encounter_pow_le_of_root_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (V : Ω → ℝ≥0∞) {j : ℕ} (hj : 0 < j) {B : ℝ≥0∞}
    (h : encounterMomentRoot P j V ≤ B) :
    (∫⁻ ω, V ω ^ j ∂P) ≤ B ^ j := by
  have hp : (0 : ℝ) < j := by exact_mod_cast hj
  unfold encounterMomentRoot at h
  have hh := ENNReal.rpow_le_rpow h hp.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one] at hh
  simpa only [ENNReal.rpow_natCast] using hh

end FPPCurvature
