/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.OccupationExponential.Basic
public import LeanPool.KPZDirectedLandscape.PathLaws.Independence.MeasurePreserving

/-! Restriction to a full event of continuous paths in [BI-4.2]. -/

@[expose] public section

namespace PathLaws.OccupationExponential

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

/-- Pulling back both sigma-algebras along a measure-preserving map
preserves independence. This transports deterministic-time conditioning
when restricting to the full continuous-path event in [BI-4.2]. -/
theorem indep_comap_measurePreserving
    {Ω Ω' : Type*} {m₁ m₂ mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {Q : Measure Ω'} {f : Ω' → Ω}
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hf : MeasurePreserving f Q P)
    (hi : Indep m₁ m₂ P) :
    Indep (m₁.comap f) (m₂.comap f) Q :=
  PathLaws.indep_comap_measurePreserving hm₁ hm₂ hf hi

/-- Restricting a Brownian motion to a measurable full event changes
neither its laws nor its independence from the pulled-back filtration.
This permits working on continuous paths everywhere in [BI-4.2]. -/
theorem brownian_on_full_event
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {a : Matrix ι ι ℝ} {T : ℝ≥0} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Iic T → Ω → EuclideanSpace ℝ ι} {P : Measure Ω}
    (hB : IsBrownianVectorOn ℱ a T B P) (S : Set Ω) (hS : MeasurableSet S)
    (hfull : ∀ᵐ ω ∂P, ω ∈ S) :
    ∃ F : Filtration ℝ≥0 (inferInstance : MeasurableSpace S),
      (∀ t, F t = (ℱ t).comap (Subtype.val : S → Ω)) ∧
      MeasurePreserving (Subtype.val : S → Ω) (P.comap Subtype.val) P ∧
      IsBrownianVectorOn F a T (fun u (ω : S) => B u ω) (P.comap Subtype.val) := by
  let := hB.probability
  let F : Filtration ℝ≥0 (inferInstance : MeasurableSpace S) :=
    ⟨fun t => (ℱ t).comap Subtype.val,
      fun _ _ h => MeasurableSpace.comap_mono (ℱ.mono h),
      fun t => MeasurableSpace.comap_mono (ℱ.le t)⟩
  have he := MeasurableEmbedding.subtype_coe hS
  have hmp : MeasurePreserving (Subtype.val : S → Ω) (P.comap Subtype.val) P := by
    refine ⟨measurable_subtype_coe, ?_⟩
    rw [he.map_comap, Subtype.range_coe, Measure.restrict_eq_self_of_ae_mem hfull]
  have hprob : IsProbabilityMeasure (P.comap (Subtype.val : S → Ω)) :=
    he.isProbabilityMeasure_comap (by simpa only [Subtype.range_coe] using hfull)
  refine ⟨F, fun _ => rfl, hmp, hprob, hB.posSemidef,
    hmp.quasiMeasurePreserving.ae hB.zero, ?_,
    hmp.quasiMeasurePreserving.ae hB.continuous, ?_, ?_⟩
  · intro u
    exact (hB.adapted u).comp (Measurable.of_comap_le le_rfl)
  · intro s t hst
    exact (hB.hasLaw_sub s t hst).comp hmp.hasLaw
  · intro s t hst
    have hm : Measurable (fun ω => B t ω - B s ω) :=
      ((hB.adapted t).mono (ℱ.le _) le_rfl).sub ((hB.adapted s).mono (ℱ.le _) le_rfl)
    have hi := indep_comap_measurePreserving hm.comap_le (ℱ.le s.1) hmp
      (hB.indep_past s t hst)
    rw [MeasurableSpace.comap_comp] at hi
    exact hi

end PathLaws.OccupationExponential
