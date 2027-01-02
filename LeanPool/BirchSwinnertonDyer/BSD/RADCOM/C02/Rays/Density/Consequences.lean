/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Fan.Base
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Rays.Density
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Rays.DensityProof

/-! # Consequences of `Density` -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Fan
open Set MeasureTheory
open OAI.NumberTheory.RankCircuits.Momentum
open scoped ENNReal RealInnerProductSpace

lemma measurePreserving_r (ι : Tilt) :
    MeasurePreserving (fun q => ⟪r ι, q⟫) (Λ Base) dR :=
  measurePreserving_fst.comp (Density.mp ι)

lemma Ap.wedge_band (A : Ap) (ι : Tilt) {s : Set ℝ} (hs : MeasurableSet s)
    (h : s ⊆ Ioi 0) {f : ℝ → ℝ} (hf : IntegrableOn f s dR) :
    IntegrableOn (fun q => f ⟪r ι, q⟫) (A.wedge ι ∩ {q | ⟪r ι, q⟫ ∈ s}) (Λ Base) ∧
      (∫ q in (A.wedge ι ∩ {q | ⟪r ι, q⟫ ∈ s}), f ⟪r ι, q⟫ ∂(Λ Base)) =
        slope.real (Ioo A.left A.right) * ∫ x in s, f x ∂dR := by
  let t := Ioo A.left A.right
  let ρ := fun q : Base => ⟪r ι, q⟫
  let μ := (Λ Base).restrict (ang ι ⁻¹' (s ×ˢ t))
  have sub : A.wedge ι ∩ {q | ⟪r ι, q⟫ ∈ s} = ang ι ⁻¹' (s ×ˢ t) := by
    ext q; rw [mem_inter_iff, A.wedge_iff]
    exact ⟨fun ⟨⟨_, hx⟩, e⟩ => ⟨e,hx⟩, fun ⟨e,hx⟩ => ⟨⟨h e,hx⟩,e⟩⟩
  have hw := (Density.mp ι).restrict_preimage
    (hs.prod (show MeasurableSet t from measurableSet_Ioo))
  have he : μ.map ρ = slope t • (dR.restrict s) := by
    change Measure.map (Prod.fst ∘ (ang ι)) _ = _
    rw [← Measure.map_map measurable_fst hw.measurable, hw.map_eq, ← Measure.prod_restrict,
      Measure.map_fst_prod, Measure.restrict_apply_univ]
  have hi : Integrable f (μ.map ρ) := he.symm ▸ hf.smul_measure (measure_ne_top _ _)
  have hm : Measurable ρ := (measurePreserving_r ι).measurable
  rw [sub]
  refine ⟨hi.comp_measurable hm, ?_⟩
  rw [← integral_map hm.aemeasurable hi.aestronglyMeasurable, he, integral_smul_measure]
  rfl

end OAI.NumberTheory.BSD.RADCOM.Fan
