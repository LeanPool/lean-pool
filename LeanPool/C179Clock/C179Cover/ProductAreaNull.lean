/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Analytic.QuotientPortPairDescent
public import LeanPool.C179Clock.C179Cover.ActualHostGround

/-! Transport of a coordinate null set to every lift of the actual quotient port pair. -/

@[expose] public section

namespace C179Cover

open Set MeasureTheory MeasureTheory.Measure
open C179Analytic.DeckPairNullSaturation C179Analytic.MeasuredLiftHyperbolicArea
open C179Analytic.QuotientPortPairDescent
open scoped MatrixGroups MeasureTheory UpperHalfPlane

attribute [local instance] upperBorel surfaceBorel

/-- The quotient product area's independent deck saturation avoids any native null set. -/
theorem product_area_all_lifts_avoid_native_null (Γ : Subgroup PGL(2, ℝ))
    [ProperlyDiscontinuousSMul Γ ℍ] (D₁ D₂ : Set ℍ) (N : Set (Fin 4 → ℝ))
    (hN : (volume : Measure (Fin 4 → ℝ)) N = 0) :
    ∀ᵐ q ∂((restrictedPortArea Γ D₁).prod (restrictedPortArea Γ D₂)),
      ∀ u v : ℍ, project Γ u = q.1 → project Γ v = q.2 → liftCoord (u, v) ∉ N := by
  let : Countable Γ := actual_deck_countable Γ
  let : ContinuousConstSMul Γ ℍ := A62U5.Deck.surfaceCont Γ
  let : SecondCountableTopology (Surface Γ) :=
    ContinuousConstSMul.secondCountableTopology (Γ := Γ) (T := ℍ)
  let : BorelSpace ℍ := ⟨borel_comap.symm⟩
  let : BorelSpace (Surface Γ) := ⟨rfl⟩
  let : SFinite portArea := by
    have hEmbedding : MeasurableEmbedding UpperHalfPlane.coe :=
      UpperHalfPlane.isOpenEmbedding_coe.measurableEmbedding
    have : IsFiniteMeasureOnCompacts (volume.comap UpperHalfPlane.coe) :=
      .comap' _ UpperHalfPlane.continuous_coe hEmbedding
    have : IsLocallyFiniteMeasure (volume.comap UpperHalfPlane.coe) := inferInstance
    unfold portArea
    infer_instance
  obtain ⟨S, _, hS, hSat⟩ := saturated_hull Γ (volume : Measure (Fin 4 → ℝ)) hN
  have hGood : ∀ᵐ p ∂(portArea.prod portArea), liftCoord p ∉ S :=
    (native_hyperbolic_pair_lift_quasi volume).ae (compl_mem_ae_iff.mpr hS)
  have hContinuous : Continuous (project Γ) := continuous_quotient_mk' (s := MulAction.orbitRel Γ ℍ)
  unfold restrictedPortArea
  rw [map_prod_map _ _ hContinuous.measurable hContinuous.measurable]
  apply ae_push_continuous _ _ (hContinuous.prodMap hContinuous)
  rw [Measure.prod_restrict]
  apply ae_restrict_of_ae
  filter_upwards [hGood] with p hp
  intro u v hu hv
  obtain ⟨a, ha⟩ : ∃ a : Γ, a • p.1 = u :=
    MulAction.orbitRel_apply.mp (@Quotient.exact ℍ (MulAction.orbitRel Γ ℍ) u p.1 hu)
  obtain ⟨b, hb⟩ : ∃ b : Γ, b • p.2 = v :=
    MulAction.orbitRel_apply.mp (@Quotient.exact ℍ (MulAction.orbitRel Γ ℍ) v p.2 hv)
  simpa only [ha, hb] using hSat p hp a b

end C179Cover
