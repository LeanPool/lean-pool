/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ResamplingVarianceAux

/-!
# Helpers for `resampling_variance_bound`: the resampling identity

For an i.i.d. sample `τ` of law `ν`, a bounded measurable `fn` and `g_i τ` the average of `fn` over
an independent low
draw at coordinate `i`, product integration in the `i`-th coordinate gives
`E[1_{τ_i > bHi} (g_i - fn)] = E[fn · ((p_H / p_L) 1_{τ_i ≤ ℓ} - 1_{τ_i > bHi})]` (`integral_term`).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.ResamplingVarianceAux

variable {ι : Type} [Fintype ι] [DecidableEq ι] (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (bHi ℓ :
  ℝ≥0)

/-- The average of `fn` over an independent low redraw of coordinate `i` (the inner integral of the
resampling
bound). -/
noncomputable def lowAvg (fn : (ι → ℝ≥0) → ℝ) (i : ι) (τ : ι → ℝ≥0) : ℝ :=
  ∫ u, fn (Function.update τ i u) ∂((ν (Set.Iic ℓ))⁻¹ • ν.restrict (Set.Iic ℓ))

variable {ν bHi ℓ} {fn : (ι → ℝ≥0) → ℝ}

omit [Fintype ι] [IsProbabilityMeasure ν] in
theorem lowAvg_eq (i : ι) (τ : ι → ℝ≥0) :
    lowAvg ν ℓ fn i τ = (ν (Set.Iic ℓ)).toReal⁻¹ * ∫ u in Set.Iic ℓ, fn (Function.update τ i u) ∂ν
    := by
  unfold lowAvg
  rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]

omit [Fintype ι] [IsProbabilityMeasure ν] in
theorem lowAvg_update (i : ι) (τ : ι → ℝ≥0) (u : ℝ≥0) :
    lowAvg ν ℓ fn i (Function.update τ i u) = lowAvg ν ℓ fn i τ := by
  simp [lowAvg]

omit [Fintype ι] in
theorem measurable_lowAvg (hfm : Measurable fn) (i : ι) : Measurable (lowAvg ν ℓ fn i) := by
  unfold lowAvg
  exact (StronglyMeasurable.integral_prod_right'
    (f := fun p : (ι → ℝ≥0) × ℝ≥0 => fn (Function.update p.1 i p.2))
    (hfm.comp measurable_update').stronglyMeasurable).measurable

omit [Fintype ι] in
theorem abs_lowAvg_le (hL : 0 < ν (Set.Iic ℓ)) {B : ℝ} (hB : ∀ τ, |fn τ| ≤ B) (i : ι) (τ : ι → ℝ≥0)
:
    |lowAvg ν ℓ fn i τ| ≤ B := by
  have : IsProbabilityMeasure ((ν (Set.Iic ℓ))⁻¹ • ν.restrict (Set.Iic ℓ)) :=
    ProbabilityTheory.cond_isProbabilityMeasure hL.ne'
  have h := norm_integral_le_of_norm_le_const (μ := (ν (Set.Iic ℓ))⁻¹ • ν.restrict (Set.Iic ℓ))
    (f := fun u => fn (Function.update τ i u)) (C := B)
    (Filter.Eventually.of_forall fun u => by simpa [Real.norm_eq_abs] using hB _)
  simpa [lowAvg, Real.norm_eq_abs] using h

/-- Product integration in the `i`-th coordinate: the resampling identity for one coordinate. -/
theorem integral_term (hfm : Measurable fn) {B : ℝ} (hB : ∀ τ, |fn τ| ≤ B) (hL : 0 < ν (Set.Iic ℓ))
(i : ι) :
    ∫ τ, Set.indicator {τ : ι → ℝ≥0 | bHi < τ i} (fun τ => lowAvg ν ℓ fn i τ - fn τ) τ
        ∂(Measure.pi fun _ : ι => ν) =
      ∫ τ, fn τ * weight ν bHi ℓ (τ i) ∂(Measure.pi fun _ : ι => ν) := by
  have hL' : (ν (Set.Iic ℓ)).toReal ≠ 0 := (ENNReal.toReal_pos hL.ne' (measure_ne_top _ _)).ne'
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB fun _ => 0)
  have hH : MeasurableSet {τ : ι → ℝ≥0 | bHi < τ i} :=
    measurableSet_lt measurable_const (measurable_pi_apply i)
  have hLm : MeasurableSet {τ : ι → ℝ≥0 | τ i ≤ ℓ} :=
    measurableSet_le (measurable_pi_apply i) measurable_const
  have hgm : Measurable (lowAvg ν ℓ fn i) := measurable_lowAvg hfm i
  have hIg : Integrable (Set.indicator {τ : ι → ℝ≥0 | bHi < τ i} (lowAvg ν ℓ fn i))
      (Measure.pi fun _ : ι => ν) :=
    integrable_of_abs_le (C := B) (hgm.indicator hH) fun τ => by
      by_cases h : τ ∈ {τ : ι → ℝ≥0 | bHi < τ i}
      · rw [Set.indicator_of_mem h]; exact abs_lowAvg_le hL hB i τ
      · rw [Set.indicator_of_notMem h]; simpa using hB0
  have hIH : Integrable (Set.indicator {τ : ι → ℝ≥0 | bHi < τ i} fn) (Measure.pi fun _ : ι => ν) :=
    integrable_of_abs_le (C := B) (hfm.indicator hH) fun τ => by
      by_cases h : τ ∈ {τ : ι → ℝ≥0 | bHi < τ i}
      · rw [Set.indicator_of_mem h]; exact hB τ
      · rw [Set.indicator_of_notMem h]; simpa using hB0
  have hIL : Integrable (Set.indicator {τ : ι → ℝ≥0 | τ i ≤ ℓ} fn) (Measure.pi fun _ : ι => ν) :=
    integrable_of_abs_le (C := B) (hfm.indicator hLm) fun τ => by
      by_cases h : τ ∈ {τ : ι → ℝ≥0 | τ i ≤ ℓ}
      · rw [Set.indicator_of_mem h]; exact hB τ
      · rw [Set.indicator_of_notMem h]; simpa using hB0
  have hgi : Integrable (lowAvg ν ℓ fn i) (Measure.pi fun _ : ι => ν) :=
    integrable_of_abs_le (C := B) hgm fun τ => abs_lowAvg_le hL hB i τ
  -- Step B: the high indicator factors off the coordinate.
  have stepB : ∫ τ, Set.indicator {τ : ι → ℝ≥0 | bHi < τ i} (lowAvg ν ℓ fn i) τ ∂(Measure.pi fun _ :
  ι => ν) =
      (ν (Set.Ioi bHi)).toReal * ∫ τ, lowAvg ν ℓ fn i τ ∂(Measure.pi fun _ : ι => ν) := by
    rw [integral_resample ν i hIg, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
    have : ∀ u : ℝ≥0, Set.indicator {τ : ι → ℝ≥0 | bHi < τ i} (lowAvg ν ℓ fn i) (Function.update τ i
    u) =
        Set.indicator (Set.Ioi bHi) (fun _ => lowAvg ν ℓ fn i τ) u := by
      intro u
      by_cases h : bHi < u
      · simp [Set.indicator_of_mem, h, lowAvg_update]
      · simp [h]
    simp_rw [this]
    rw [integral_indicator_const _ measurableSet_Ioi]
    simp [Measure.real]
  -- Step C: the low indicator against the conditional average.
  have stepC : ∫ τ, Set.indicator {τ : ι → ℝ≥0 | τ i ≤ ℓ} fn τ ∂(Measure.pi fun _ : ι => ν) =
      (ν (Set.Iic ℓ)).toReal * ∫ τ, lowAvg ν ℓ fn i τ ∂(Measure.pi fun _ : ι => ν) := by
    rw [integral_resample ν i hIL, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
    have : ∀ u : ℝ≥0, Set.indicator {τ : ι → ℝ≥0 | τ i ≤ ℓ} fn (Function.update τ i u) =
        Set.indicator (Set.Iic ℓ) (fun u => fn (Function.update τ i u)) u := by
      intro u
      by_cases h : u ≤ ℓ
      · simp [Set.indicator_of_mem, h]
      · simp [h]
    simp_rw [this]
    rw [integral_indicator measurableSet_Iic, lowAvg_eq, ← mul_assoc, mul_inv_cancel₀ hL', one_mul]
  -- Step D: the pointwise form of the weight.
  have stepD : ∀ τ : ι → ℝ≥0, fn τ * weight ν bHi ℓ (τ i) =
      (ν (Set.Ioi bHi)).toReal / (ν (Set.Iic ℓ)).toReal * Set.indicator {τ : ι → ℝ≥0 | τ i ≤ ℓ} fn τ
      -
        Set.indicator {τ : ι → ℝ≥0 | bHi < τ i} fn τ := by
    intro τ
    unfold weight
    by_cases h1 : τ i ≤ ℓ <;> by_cases h2 : bHi < τ i <;>
      simp [Set.indicator_of_mem, Set.indicator_of_notMem, h1, h2] <;> ring
  have hsub : ∀ τ : ι → ℝ≥0, Set.indicator {τ : ι → ℝ≥0 | bHi < τ i} (fun τ => lowAvg ν ℓ fn i τ -
  fn τ) τ =
      Set.indicator {τ : ι → ℝ≥0 | bHi < τ i} (lowAvg ν ℓ fn i) τ -
        Set.indicator {τ : ι → ℝ≥0 | bHi < τ i} fn τ := by
    intro τ
    by_cases h : τ ∈ {τ : ι → ℝ≥0 | bHi < τ i} <;> simp [Set.indicator_of_mem,
    Set.indicator_of_notMem, h]
  simp_rw [hsub, stepD]
  rw [integral_sub hIg hIH, integral_sub (hIL.const_mul _) hIH, integral_const_mul, stepB, stepC]
  field_simp

end AhlbergHoffman.Strict.Improvement.ResamplingVarianceAux
