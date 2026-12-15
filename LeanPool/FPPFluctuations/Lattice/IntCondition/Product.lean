/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntCondition.Quantile

/-! Extending an ordered coupling by a single coordinate using a fresh uniform. -/

@[expose] public noncomputable section

open MeasureTheory Set Function
open scoped NNReal ENNReal

namespace FPPLattice

open AhlbergHoffman.Strict.BK

variable {α : Type*} [MeasurableSpace α]
variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
variable {g : α × ℝ≥0 → ℝ≥0∞}

/-- The density of the weighted product after discarding its final coordinate. -/
def intPrefixDensity (F : Measure ℝ≥0) (g : α × ℝ≥0 → ℝ≥0∞) (x : α) : ℝ≥0∞ :=
  ∫⁻ v, g (x, v) ∂F

theorem int_measurable_prefix_density (hg : Measurable g) :
    Measurable (intPrefixDensity F g) :=
  hg.lintegral_prod_right'

omit [MeasurableSpace α] in
theorem int_prefix_density_le_one (hb : ∀ p, g p ≤ 1) (x : α) :
    intPrefixDensity F g x ≤ 1 :=
  int_lintegral_le_one F (fun v => hb (x, v))

omit [MeasurableSpace α] [IsProbabilityMeasure F] in
theorem int_prefix_density_antitone [Preorder α] (ha : Antitone g) :
    Antitone (intPrefixDensity F g) :=
  fun _ _ hxy => lintegral_mono (fun _ => ha ⟨hxy, le_rfl⟩)

theorem int_prefix_density_mass (μ : Measure α) (hg : Measurable g) :
    (∫⁻ p, g p ∂μ.prod F) = ∫⁻ x, intPrefixDensity F g x ∂μ :=
  lintegral_prod g hg.aemeasurable

private def sampleStep (F : Measure ℝ≥0) (g : α × ℝ≥0 → ℝ≥0∞)
    (p : α × ℝ≥0) : α × ℝ≥0 :=
  (p.1, intNextSample F g p)

private theorem measurable_sampleStep (hg : Measurable g) (hb : ∀ p, g p ≤ 1) :
    Measurable (sampleStep F g) :=
  measurable_fst.prodMk (int_measurable_next_sample hg hb)

omit [MeasurableSpace α] in
private theorem prefix_mul_nextLaw_apply (hb : ∀ p, g p ≤ 1)
    (x : α) {s : Set ℝ≥0} (hs : MeasurableSet s) :
    intPrefixDensity F g x * intNextLaw F g x s = ∫⁻ v in s, g (x, v) ∂F := by
  let m := intPrefixDensity F g x
  change m * (if m = 0 then F else intDensityLaw F (fun v => g (x, v))) s = _
  split_ifs with h
  · have hzero : (∫⁻ v in s, g (x, v) ∂F) = 0 :=
      le_antisymm ((setLIntegral_le_lintegral s _).trans_eq h) bot_le
    rw [h, zero_mul, hzero]
  · have hfin : m ≠ ∞ := ((int_prefix_density_le_one (F := F) hb x).trans_lt
      ENNReal.one_lt_top).ne
    change m * (m⁻¹ • F.withDensity (fun v => g (x, v))) s = _
    rw [smul_apply, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel h hfin,
      one_mul, withDensity_apply _ hs]

private theorem uniform_section_sampleStep (hb : ∀ p, g p ≤ 1)
    {s : Set (α × ℝ≥0)} (hs : MeasurableSet s) (x : α) :
    uniformLaw (Prod.mk x ⁻¹' (sampleStep F g ⁻¹' s)) =
      intNextLaw F g x (Prod.mk x ⁻¹' s) := by
  have hmap := int_next_sample_map (F := F) hb x
  have hfiber : MeasurableSet (Prod.mk x ⁻¹' s) :=
    measurable_prodMk_left hs
  rw [← hmap, Measure.map_apply (by
    change Measurable (quantile (intNextLaw F g x))
    exact measurable_quantile) hfiber]
  rfl

private theorem map_sampleStep (μ : Measure α) (hg : Measurable g) (hb : ∀ p, g p ≤ 1) :
    ((intDensityLaw μ (intPrefixDensity F g)).prod uniformLaw).map (sampleStep F g) =
      intDensityLaw (μ.prod F) g := by
  ext s hs
  have hm := measurable_sampleStep (F := F) hg hb
  have hsec : Measurable fun x => uniformLaw (Prod.mk x ⁻¹' (sampleStep F g ⁻¹' s)) :=
    measurable_measure_prodMk_left (hm hs)
  rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs),
    intDensityLaw, lintegral_smul_measure,
    lintegral_withDensity_eq_lintegral_mul _ (int_measurable_prefix_density hg) hsec,
    intDensityLaw, smul_apply, smul_eq_mul, int_prefix_density_mass μ hg,
    withDensity_apply _ hs, ← lintegral_indicator hs,
    lintegral_prod _ (hg.indicator hs).aemeasurable]
  congr 1
  apply lintegral_congr
  intro x
  rw [Pi.mul_apply, uniform_section_sampleStep hb hs, prefix_mul_nextLaw_apply hb x
      (measurable_prodMk_left hs), ← lintegral_indicator (measurable_prodMk_left hs)]
  rfl

theorem int_extend_density_coupling [Preorder α]
    (horder : MeasurableSet {z : α × α | z.2 ≤ z.1})
    (μ : Measure α) (hg : Measurable g) (hb : ∀ p, g p ≤ 1) (ha : Antitone g)
    (J : Measure (α × α)) [IsProbabilityMeasure J]
    (hfst : J.map Prod.fst = μ)
    (hsnd : J.map Prod.snd = intDensityLaw μ (intPrefixDensity F g))
    (hord : ∀ᵐ z ∂J, z.2 ≤ z.1) :
    ∃ K : Measure ((α × ℝ≥0) × (α × ℝ≥0)), IsProbabilityMeasure K ∧
      K.map Prod.fst = μ.prod F ∧
      K.map Prod.snd = intDensityLaw (μ.prod F) g ∧
      (∀ᵐ z ∂K, z.2 ≤ z.1) := by
  let step : (α × α) × ℝ≥0 → (α × ℝ≥0) × (α × ℝ≥0) :=
    fun p => ((p.1.1, quantile F p.2), sampleStep F g (p.1.2, p.2))
  have hstep : Measurable step :=
    (measurable_fst.fst.prodMk (measurable_quantile.comp measurable_snd)).prodMk
      ((measurable_sampleStep hg hb).comp (measurable_fst.snd.prodMk measurable_snd))
  let K := (J.prod uniformLaw).map step
  have hK : IsProbabilityMeasure K :=
    (Measure.isProbabilityMeasure_map_iff hstep.aemeasurable).2 inferInstance
  refine ⟨K, hK, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hstep]
    change (J.prod uniformLaw).map (Prod.map Prod.fst (quantile F)) = _
    rw [← Measure.map_prod_map J uniformLaw measurable_fst measurable_quantile, hfst,
      map_quantile_uniformLaw]
  · rw [Measure.map_map measurable_snd hstep]
    change (J.prod uniformLaw).map (sampleStep F g ∘ Prod.map Prod.snd id) = _
    rw [← Measure.map_map (measurable_sampleStep hg hb) (measurable_snd.prodMap measurable_id),
      ← Measure.map_prod_map J uniformLaw measurable_snd measurable_id, hsnd, Measure.map_id,
      map_sampleStep μ hg hb]
  · have hs : MeasurableSet {z : (α × ℝ≥0) × (α × ℝ≥0) | z.2 ≤ z.1} :=
      ((measurable_fst.fst.prodMk measurable_snd.fst) horder).inter
        (measurableSet_le (α := ℝ≥0) measurable_snd.snd measurable_fst.snd)
    rw [ae_map_iff hstep.aemeasurable hs]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hord,
      Measure.quasiMeasurePreserving_snd.ae uniformLaw_ae_lt_one] with p hp hu
    exact ⟨hp, int_next_sample_le hg hb ha _ hu⟩

end FPPLattice
