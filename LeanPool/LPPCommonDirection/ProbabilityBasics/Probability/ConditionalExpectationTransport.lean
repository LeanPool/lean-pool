/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Transporting conditional expectations

Measure-preserving maps transport conditional expectations to the corresponding conditioning
sigma algebras. These routine transport identities support the conditional-cocycle projection
introduced between (4.20) and (4.21) of arXiv:1810.03580v3.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityBasics

/-- A measure-preserving equivalence which preserves the conditioning sigma algebra
commutes with conditional expectation. This routine identity supports the conditional-cocycle
projection introduced between (4.20) and (4.21) of arXiv:1810.03580v3. -/
theorem condExp_comp_measurePreserving {α : Type*} [m₀ : MeasurableSpace α]
    {m : MeasurableSpace α} (hm : m ≤ m₀) (μ : Measure[m₀] α) [IsFiniteMeasure μ]
    (e : @MeasurableEquiv α α m₀ m₀) (he : @MeasurePreserving α α m₀ m₀
      (@MeasurableEquiv.toEquiv α α m₀ m₀ e) μ μ)
    (he_m : MeasurableSpace.comap (@MeasurableEquiv.toEquiv α α m₀ m₀ e) m = m) (f : α → ℝ)
      (hf : Integrable f μ) :
    μ[f ∘ (@MeasurableEquiv.toEquiv α α m₀ m₀ e) | m] =ᵐ[μ] (μ[f | m]) ∘
      (@MeasurableEquiv.toEquiv α α m₀ m₀ e) := by
  let : MeasurableSpace α := m₀
  have he_meas : @Measurable α α m m (@MeasurableEquiv.toEquiv α α m₀ m₀ e) :=
    measurable_iff_comap_le.mpr (le_of_eq he_m)
  have he_symm_m : @Measurable α α m m (@MeasurableEquiv.toEquiv α α m₀ m₀ e).symm := by
    apply measurable_iff_comap_le.mpr
    apply le_of_eq
    calc
      MeasurableSpace.comap (@MeasurableEquiv.toEquiv α α m₀ m₀ e).symm m =
          MeasurableSpace.comap (@MeasurableEquiv.toEquiv α α m₀ m₀ e).symm (MeasurableSpace.comap
            (@MeasurableEquiv.toEquiv α α m₀ m₀ e) m) := congrArg (MeasurableSpace.comap
              (@MeasurableEquiv.toEquiv α α m₀ m₀ e).symm) he_m.symm
      _ = m := by
        rw [MeasurableSpace.comap_comp]
        have hfun : (@MeasurableEquiv.toEquiv α α m₀ m₀ e) ∘ (@MeasurableEquiv.toEquiv α α m₀ m₀
          e).symm = id := by
          funext x
          exact (@MeasurableEquiv.toEquiv α α m₀ m₀ e).apply_symm_apply x
        rw [hfun, MeasurableSpace.comap_id]
  have hcomp_int : Integrable (f ∘ (@MeasurableEquiv.toEquiv α α m₀ m₀ e)) μ :=
    he.integrable_comp_of_integrable hf
  have hcond_int : Integrable ((μ[f | m]) ∘ (@MeasurableEquiv.toEquiv α α m₀ m₀ e)) μ :=
    he.integrable_comp_of_integrable integrable_condExp
  apply (ae_eq_condExp_of_forall_setIntegral_eq hm hcomp_int
    (fun _ _ _ => hcond_int.integrableOn) ?_ ?_).symm
  · intro s hs _
    let t : Set α := (@MeasurableEquiv.toEquiv α α m₀ m₀ e).symm ⁻¹' s
    have ht : MeasurableSet[m] t := he_symm_m hs
    have hpre : (@MeasurableEquiv.toEquiv α α m₀ m₀ e) ⁻¹' t = s := by
      ext x
      simp only [t, Set.mem_preimage, Equiv.symm_apply_apply]
    calc
      ∫ x in s, (μ[f | m]) ((@MeasurableEquiv.toEquiv α α m₀ m₀ e) x) ∂μ = ∫ x in t,
        (μ[f | m]) x ∂μ := by
        simpa only [hpre] using he.setIntegral_preimage_emb e.measurableEmbedding (μ[f | m]) t
      _ = ∫ x in t, f x ∂μ := setIntegral_condExp hm hf ht
      _ = ∫ x in s, f ((@MeasurableEquiv.toEquiv α α m₀ m₀ e) x) ∂μ := by
        simpa only [hpre] using (he.setIntegral_preimage_emb e.measurableEmbedding f t).symm
  · exact (stronglyMeasurable_condExp.comp_measurable he_meas).aestronglyMeasurable

/-- A forward measure-preserving map pulls conditional expectation back to the preimage
sigma algebra. The source and target conditioning fields may differ. -/
theorem condExp_comp_measurePreserving_comap {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ν : Measure Ω)
    (T : Ω → Ω) (hT : MeasurePreserving T μ ν)
    (m : MeasurableSpace Ω) (hm : m ≤ m₀)
    (F : Ω → ℝ) (hF : Integrable F ν) :
    MeasureTheory.condExp (m₀ := m₀) (MeasurableSpace.comap T m) μ (F ∘ T) =ᵐ[μ]
      (MeasureTheory.condExp (m₀ := m₀) m ν F) ∘ T := by
  let : MeasurableSpace Ω := m₀
  let : IsFiniteMeasure ν := by
    rw [← hT.map_eq]
    exact Measure.isFiniteMeasure_map μ T
  have hTcomap : MeasurableSpace.comap T m₀ ≤ m₀ :=
    measurable_iff_comap_le.mp hT.measurable
  have hcomap_le : MeasurableSpace.comap T m ≤ m₀ :=
    (MeasurableSpace.comap_mono hm).trans hTcomap
  have hT_m : @Measurable Ω Ω (MeasurableSpace.comap T m) m T :=
    measurable_iff_comap_le.mpr le_rfl
  let G : Ω → ℝ := MeasureTheory.condExp (m₀ := m₀) m ν F
  have hGInt : Integrable G ν := by
    dsimp only [G]
    exact integrable_condExp
  have hcomp_int : Integrable (F ∘ T) μ :=
    hT.integrable_comp_of_integrable hF
  have hcond_int : Integrable (G ∘ T) μ :=
    hT.integrable_comp_of_integrable hGInt
  have hGMap : AEStronglyMeasurable G (Measure.map T μ) := by
    rw [hT.map_eq]
    dsimp only [G]
    exact (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable
  have hFMap : AEStronglyMeasurable F (Measure.map T μ) := by
    rw [hT.map_eq]
    exact hF.aestronglyMeasurable
  apply (ae_eq_condExp_of_forall_setIntegral_eq hcomap_le hcomp_int
    (fun _ _ _ => hcond_int.integrableOn) ?_ ?_).symm
  · intro s hs _
    obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
    have htAmbient : MeasurableSet[m₀] t := hm t ht
    calc
      ∫ x in T ⁻¹' t, (G ∘ T) x ∂μ = ∫ y in t, G y ∂ν := by
        rw [← hT.map_eq]
        exact (setIntegral_map htAmbient hGMap hT.measurable.aemeasurable).symm
      _ = ∫ y in t, F y ∂ν := by
        dsimp only [G]
        exact setIntegral_condExp hm hF ht
      _ = ∫ x in T ⁻¹' t, (F ∘ T) x ∂μ := by
        rw [← hT.map_eq]
        exact setIntegral_map htAmbient hFMap hT.measurable.aemeasurable
  · exact (stronglyMeasurable_condExp.comp_measurable hT_m).aestronglyMeasurable

end ProbabilityBasics
