/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.R413.WeightedBK.Quantile
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Topology.Order.Monotone

/-!
# Uniform quantiles without an atomlessness assumption

The value at and above one is irrelevant to the uniform law. On `[0,1)` the quantile is
monotone, including when the weight law has atoms.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology unitInterval
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.BK

open R413.WeightedBK

/-- A uniform variable regarded as a nonnegative real. -/
def uniformValue (u : I) : ℝ≥0 := ⟨u, u.property.1⟩

theorem measurable_uniformValue : Measurable uniformValue := by
  unfold uniformValue
  fun_prop

/-- The uniform law on the nonnegative interval `[0,1]`. -/
def uniformLaw : Measure ℝ≥0 := volume.map uniformValue

instance : IsProbabilityMeasure uniformLaw := by
  unfold uniformLaw
  exact (Measure.isProbabilityMeasure_map_iff measurable_uniformValue.aemeasurable).2 inferInstance

theorem uniformLaw_singleton (t : ℝ≥0) : uniformLaw {t} = 0 := by
  rw [uniformLaw, Measure.map_apply measurable_uniformValue (measurableSet_singleton t)]
  apply measure_mono_null (t := {u : I | (u : ℝ) = t})
  · intro u hu
    exact congrArg NNReal.toReal hu
  · by_cases ht : (t : ℝ) ≤ 1
    · have heq : {u : I | (u : ℝ) = t} = {⟨t, t.val_nonneg, ht⟩} := by
        ext u
        simp only [mem_ofPred_eq, mem_singleton_iff, Subtype.ext_iff]
      rw [heq, measure_singleton]
    · have heq : {u : I | (u : ℝ) = t} = ∅ := by
        ext u
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro hu
        exact ht (hu ▸ u.property.2)
      rw [heq, measure_empty]

theorem uniformLaw_ae_lt_one : ∀ᵐ u ∂uniformLaw, u < 1 := by
  unfold uniformLaw
  rw [ae_map_iff measurable_uniformValue.aemeasurable (measurableSet_Iio)]
  have hn : ∀ᵐ u : I, u ≠ 1 := by
    apply ae_iff.2
    simpa only [not_not, ofPred_eq_eq_singleton] using (measure_singleton (1 : I))
  filter_upwards [hn] with u hu
  exact lt_of_le_of_ne (show uniformValue u ≤ 1 from u.property.2)
    (fun h => hu (Subtype.ext (congrArg NNReal.toReal h)))

variable (F : Measure ℝ≥0)

/-- The generalized inverse of the distribution function, for parameters below one. -/
def quantile (u : ℝ≥0) : ℝ≥0 :=
  if u < 1 then sSup {t : ℝ≥0 | G F t < u} else 0

variable {F} [IsProbabilityMeasure F]

omit [IsProbabilityMeasure F] in
theorem bddAbove_quantileSet {u : ℝ≥0} (hu : u < 1) :
    BddAbove {t : ℝ≥0 | G F t < u} := by
  obtain ⟨T, hT⟩ := ((tendsto_cdf_atTop (lawR F)).eventually
    (lt_mem_nhds (show (u : ℝ) < 1 from hu))).exists_forall_of_atTop
  refine ⟨(max T 0).toNNReal, fun t ht => ?_⟩
  have hGT : (u : ℝ) < G F (max T 0) := hT _ (le_max_left _ _)
  by_contra h
  have hlt : (max T 0).toNNReal < t := lt_of_not_ge h
  have hle : max T 0 ≤ (t : ℝ) := by
    simpa only [Real.coe_toNNReal _ (le_max_right _ _)] using
      (show ((max T 0).toNNReal : ℝ) ≤ t from hlt.le)
  exact (not_lt_of_ge ((monotone_G F hle).trans' hGT.le)) ht

omit [IsProbabilityMeasure F] in
theorem quantile_le_iff {u t : ℝ≥0} (hu : u < 1) :
    quantile F u ≤ t ↔ (u : ℝ) ≤ G F t := by
  rw [quantile, ite_eq_left hu]
  constructor
  · intro ht
    have hc : Tendsto (fun y : ℝ≥0 => G F y) (𝓝[>] t) (𝓝 (G F t)) := by
      have hright := continuousWithinAt_Ioi_iff_Ici.mpr ((cdf (lawR F)).right_continuous t)
      exact hright.comp (by fun_prop) (fun y hy => hy)
    apply ge_of_tendsto hc
    filter_upwards [self_mem_nhdsWithin] with y hy
    by_contra h
    have hmem : y ∈ {s : ℝ≥0 | G F s < u} := lt_of_not_ge h
    exact (not_le_of_gt hy) ((le_csSup (bddAbove_quantileSet hu) hmem).trans ht)
  · intro ht
    apply csSup_le'
    intro y hy
    by_contra h
    exact (not_lt_of_ge (ht.trans (monotone_G F
      (show (t : ℝ) ≤ y from (lt_of_not_ge h).le)))) hy

omit [IsProbabilityMeasure F] in
theorem monotoneOn_quantile : MonotoneOn (quantile F) (Iio 1) := by
  intro u hu v hv huv
  change u < 1 at hu
  change v < 1 at hv
  rw [quantile, ite_eq_left hu, quantile, ite_eq_left hv]
  exact csSup_le_csSup' (bddAbove_quantileSet hv)
    (fun _ ht => ht.trans_le (show (u : ℝ) ≤ v from huv))

omit [IsProbabilityMeasure F] in
theorem measurable_quantile : Measurable (quantile F) := by
  apply measurable_of_Iic
  intro t
  have heq : quantile F ⁻¹' Iic t =
      {u : ℝ≥0 | (u : ℝ) ≤ G F t} ∩ Iio 1 ∪ Ici 1 := by
    ext u
    by_cases hu : u < 1
    · simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_ofPred_eq, mem_Iio,
        mem_Ici, hu, not_le_of_gt hu, and_true, or_false, quantile_le_iff hu]
    · simp [quantile, hu, le_of_not_gt hu]
  rw [heq]
  exact ((measurableSet_le measurable_coe_nnreal_real measurable_const).inter
    measurableSet_Iio).union measurableSet_Ici

/-- The quantile pushes the uniform law to the original law, with atoms allowed. -/
theorem map_quantile_uniformLaw : uniformLaw.map (quantile F) = F := by
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply measurable_quantile measurableSet_Iic]
  have heq : quantile F ⁻¹' Iic t =ᵐ[uniformLaw]
      {u : ℝ≥0 | (u : ℝ) ≤ G F t} := by
    filter_upwards [uniformLaw_ae_lt_one] with u hu
    exact quantile_le_iff hu
  rw [measure_congr heq, uniformLaw, Measure.map_apply measurable_uniformValue
    (measurableSet_le measurable_coe_nnreal_real measurable_const)]
  have heq' : uniformValue ⁻¹' {u : ℝ≥0 | (u : ℝ) ≤ G F t} =
      Iic (⟨G F t, G_nonneg F t, G_le_one F t⟩ : I) := rfl
  rw [heq', unitInterval.volume_Iic, ofReal_G]

omit [IsProbabilityMeasure F] in
/-- The quantile is continuous at almost every uniform parameter. -/
theorem ae_continuousAt_quantile : ∀ᵐ u ∂uniformLaw, ContinuousAt (quantile F) u := by
  have hcount := (monotoneOn_quantile (F := F)).countable_not_continuousWithinAt
  have hnull : uniformLaw {u ∈ Iio 1 | ¬ ContinuousWithinAt (quantile F) (Iio 1) u} = 0 := by
    let : NullSingletonClass uniformLaw := ⟨uniformLaw_singleton⟩
    exact hcount.measure_zero _
  have hgood : ∀ᵐ u ∂uniformLaw,
      u ∉ {u ∈ Iio 1 | ¬ ContinuousWithinAt (quantile F) (Iio 1) u} :=
    ae_iff.2 (by simpa only [not_not, mem_ofPred_eq] using hnull)
  filter_upwards [uniformLaw_ae_lt_one, hgood] with u hu hgood
  exact (not_not.mp (fun hn => hgood ⟨hu, hn⟩)).continuousAt
    (isOpen_Iio.mem_nhds hu)

end AhlbergHoffman.Strict.BK
