/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14CompactIntervalMomentUniqueness
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Eq14 Native Profile Moment Survival -/

public section
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace C181Broader

/-- Exact survival masses of two bounded profiles agree when their positive
power integrals on the physical depth interval agree. The common zeroth
moment is supplied by the same restricted Lebesgue measure, not an
extra equality assumption. -/
theorem eq14_profile_equal_survival_from_moments (B C : ℝ) (f g : ℝ → ℝ)
    (hf : Antitone f) (hg : Antitone g)
    (hF : ∀ t, f t ∈ Icc (0 : ℝ) B) (hG : ∀ t, g t ∈ Icc (0 : ℝ) B)
    (hMom : ∀ n : ℕ,
      (∫ t in Ioc (0 : ℝ) C, (f t)^(n + 1)) = ∫ t in Ioc (0 : ℝ) C, (g t)^(n + 1)) :
    ∀ u : ℝ, (volume.restrict (Ioc (0 : ℝ) C)) {t | u < f t} =
      (volume.restrict (Ioc (0 : ℝ) C)) {t | u < g t} := by
  let K := Icc (0 : ℝ) B
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) C)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact
    ENNReal.ofReal_ne_top)
  let f₀ (t : ℝ) : ↥K := ⟨f t, hF t⟩
  let g₀ (t : ℝ) : ↥K := ⟨g t, hG t⟩
  have hFmeas : Measurable f₀ := hf.measurable.subtype_mk
  have hGmeas : Measurable g₀ := hg.measurable.subtype_mk
  let : IsFiniteMeasure (μ.map f₀) := ⟨by
    rw [Measure.map_apply hFmeas MeasurableSet.univ, Set.preimage_univ]
    exact measure_lt_top μ _⟩
  let : IsFiniteMeasure (μ.map g₀) := ⟨by
    rw [Measure.map_apply hGmeas MeasurableSet.univ, Set.preimage_univ]
    exact measure_lt_top μ _⟩
  have hSame : μ.map f₀ = μ.map g₀ := by
    apply eq14_compact_interval_measure_eq_of_power_moments B
    intro k
    have hk : Continuous (fun y : ↥K => (y.val : ℝ)^k) := continuous_subtype_val.pow k
    rw [integral_map hFmeas.aemeasurable hk.measurable.aestronglyMeasurable,
      integral_map hGmeas.aemeasurable hk.measurable.aestronglyMeasurable]
    change (∫ t, (f t)^k ∂μ) = ∫ t, (g t)^k ∂μ
    cases k with
    | zero => simp only [pow_zero]
    | succ k => exact hMom k
  intro u
  let U : Set ↥K := {y | u < y.val}
  have hU : MeasurableSet U := measurableSet_lt measurable_const measurable_subtype_coe
  calc
    _ = μ.map f₀ U := (Measure.map_apply hFmeas hU).symm
    _ = μ.map g₀ U := congrFun (congrArg (fun ν : Measure ↥K => (ν : Set ↥K → ℝ≥0∞)) hSame) U
    _ = _ := Measure.map_apply hGmeas hU

end C181Broader
