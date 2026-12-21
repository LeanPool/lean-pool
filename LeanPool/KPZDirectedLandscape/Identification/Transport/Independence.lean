/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.Transport.Slab
public import Mathlib.Probability.Independence.Basic

/-!
# Independence transported by `dovToField`

Mutual independence of measurable readouts is preserved and reflected by a measurable
pushforward. In particular host slices are independent under `dovFieldLaw P` exactly when
the corresponding DOV slabs are independent under `P`.
-/

public section

open MeasureTheory ProbabilityTheory

namespace KPZIdentification.Transport

open KPZDirectedLandscape PathLaws.DL PathLaws.DL.Draft

/-- Mutual independence under a pushforward measure is mutual independence of the
composites under the original measure. -/
theorem transport_iIndepFun_map_iff {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {φ : Ω → Ω'} (hφ : Measurable φ) {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] {f : ∀ i, Ω' → β i} (hf : ∀ i, Measurable (f i)) :
    iIndepFun f (μ.map φ) ↔ iIndepFun (fun i => f i ∘ φ) μ := by
  simp only [iIndepFun_iff_measure_inter_preimage_eq_mul]
  refine forall_congr' fun S => forall_congr' fun A => forall_congr' fun hA => ?_
  have hpre : ∀ i ∈ S, MeasurableSet (f i ⁻¹' A i) := fun i hi => hf i (hA i hi)
  have hinter : φ ⁻¹' (⋂ i ∈ S, f i ⁻¹' A i) = ⋂ i ∈ S, (f i ∘ φ) ⁻¹' A i := by
    ext ω
    simp
  rw [Measure.map_apply hφ (Finset.measurableSet_biInter S hpre), hinter]
  rw [Finset.prod_congr rfl fun i hi => Measure.map_apply hφ (hpre i hi)]
  rfl

/-- Host slices are independent under `dovFieldLaw P` exactly when the DOV slabs with the
same time pairs are independent under `P`. -/
theorem iIndepFun_fieldSlab_dovFieldLaw_iff
    (P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)) {ι : Type*} (s t : ι → ℝ)
    (hst : ∀ i, s i < t i) :
    iIndepFun (fun i => fieldSlab (s i) (t i) (hst i)) (dovFieldLaw P : Measure Field) ↔
      iIndepFun (fun i => continuumLandscapeSlab (s i) (t i) (hst i))
        (P : Measure C(DirectedLandscapeDomain, ℝ)) :=
  transport_iIndepFun_map_iff measurableEmbedding_dovToField.measurable
    fun i => measurable_fieldSlab (s i) (t i) (hst i)

end KPZIdentification.Transport

end
