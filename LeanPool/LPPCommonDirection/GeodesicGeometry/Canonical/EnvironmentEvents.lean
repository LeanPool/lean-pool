/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.GeodesicGeometry.Probability.InvariantFullEvents
public import LeanPool.LPPCommonDirection.LPP_Foundations.Statements.WeightMoments
import Mathlib.MeasureTheory.Measure.NullMeasurable

/-!
# Invariant events on the environment space

An almost-sure environment property contains a measurable subset of full measure invariant under
all lattice shifts. This gives the common environment events used in Theorem A.4 of
arXiv:1908.09040v3.
-/

@[expose] public section

open MeasureTheory Set
open LPPDifferentiability LPPStatements LPP.Busemann

namespace LPP.GeodesicGeometry.Canonical

/-- Restrict an almost-sure environment event to a measurable, full, shift-invariant
subset while preserving containment. This supports the invariant events in
Theorem A.4 of arXiv:1908.09040v3. -/
theorem exists_invariant_full_subset
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (S : Set Environment) (hS : ∀ᵐ ω ∂environmentLaw μ, ω ∈ S) :
    ∃ C : Set Environment, MeasurableSet C ∧ environmentLaw μ C = 1 ∧
      (∀ (z : Lattice) (ω : Environment),
        ω ∈ C → environmentTranslationEquiv z ω ∈ C) ∧ C ⊆ S := by
  -- Choose a measurable full subset before forming the invariant core.
  have hNull : environmentLaw μ Sᶜ = 0 := (mem_ae_iff).mp hS
  have hNullMeas : NullMeasurableSet S (environmentLaw μ) := by
    simpa only [compl_compl] using (NullMeasurableSet.of_null hNull).compl
  obtain ⟨M, hMS, hMMeas, hMEq⟩ := hNullMeas.exists_measurable_subset_ae_eq
  have hMae : ∀ᵐ ω ∂environmentLaw μ, ω ∈ M :=
    (ae_eq_univ).mp (hMEq.trans ((ae_eq_univ).mpr hNull))
  let e : Environment → ProcessSample := fun ω => (ω, 0)
  let P : Measure ProcessSample := (environmentLaw μ).map e
  have he : Measurable e := measurable_id.prodMk measurable_const
  let : IsProbabilityMeasure P := by dsimp only [P]; infer_instance
  let A : Set ProcessSample := processEnvironment ⁻¹' M
  have hA : MeasurableSet A := hMMeas.preimage measurable_fst
  have hAFull : P A = 1 := by
    rw [show P A = environmentLaw μ M from Measure.map_apply he hA]
    exact (mem_ae_iff_prob_eq_one hMMeas).mp hMae
  -- The zero-array lift commutes with shifts, so the process core applies.
  have hShift (z : Lattice) : MeasurePreserving (processShift z) P P := by
    refine ⟨measurable_processShift z, ?_⟩
    have hCommute : processShift z ∘ e = e ∘ environmentTranslationEquiv z := rfl
    change ((environmentLaw μ).map e).map (processShift z) = (environmentLaw μ).map e
    rw [Measure.map_map (measurable_processShift z) he, hCommute,
      ← Measure.map_map he (environmentTranslationEquiv z).measurable,
      (measurePreserving_environmentTranslationEquiv μ z).map_eq]
  let C : Set Environment := e ⁻¹' processShiftInvariantCore A
  have hCoreMeas := measurableSet_processShiftInvariantCore A hA
  refine ⟨C, hCoreMeas.preimage he, ?_, ?_, ?_⟩
  · have hFull := measure_processShiftInvariantCore_eq_one P A hA hAFull hShift
    rw [Measure.map_apply he hCoreMeas] at hFull
    exact hFull
  · intro z ω hω
    change e (environmentTranslationEquiv z ω) ∈ processShiftInvariantCore A
    change processShift z (e ω) ∈ processShiftInvariantCore A
    exact (processShiftInvariantCore_shift_iff A z (e ω)).mpr hω
  · intro ω hω
    exact hMS (processShiftInvariantCore_subset A hω)

end LPP.GeodesicGeometry.Canonical
