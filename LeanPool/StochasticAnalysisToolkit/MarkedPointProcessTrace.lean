/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Basic

/-!
# Trace σ-algebras for marked point processes

Observations on a measurable event are represented by `comapOn id`. Measurable
functions on the trace can be cut off to zero outside the event.
-/

@[expose] public section

open MeasureTheory Set

namespace ProbabilityTheory.MarkedPointProcess

variable {Ω β : Type*} [MeasurableSpace β]

/-- The σ-algebra of the sets `F` that agree on `D` with `Y⁻¹(C)` for a measurable `C`. -/
@[instance_reducible]
def comapOn (Y : Ω → β) (D : Set Ω) : MeasurableSpace Ω where
  MeasurableSet' F := ∃ C, MeasurableSet C ∧ F ∩ D = Y ⁻¹' C ∩ D
  measurableSet_empty := ⟨∅, MeasurableSet.empty, by simp⟩
  measurableSet_compl F := by
    rintro ⟨C, hC, hFC⟩
    refine ⟨Cᶜ, hC.compl, ?_⟩
    ext ω
    have h := Set.ext_iff.1 hFC ω
    simp only [mem_inter_iff, mem_compl_iff, mem_preimage] at h ⊢
    tauto
  measurableSet_iUnion f hf := by
    choose C hC hfC using hf
    refine ⟨⋃ i, C i, MeasurableSet.iUnion hC, ?_⟩
    rw [iUnion_inter, preimage_iUnion, iUnion_inter]
    exact iUnion_congr hfC

theorem le_comapOn_id (m : MeasurableSpace Ω) (D : Set Ω) : m ≤ @comapOn Ω Ω m id D :=
  fun F hF => ⟨F, hF, rfl⟩

theorem comapOn_mono {β : Type*} [MeasurableSpace β] (Y : Ω → β) {D D' : Set Ω}
    (h : D' ⊆ D) : comapOn Y D ≤ comapOn Y D' := by
  rintro F ⟨C, hC, hFC⟩
  refine ⟨C, hC, ?_⟩
  rw [← inter_eq_right.2 h, ← inter_assoc, hFC, inter_assoc]

theorem measurableSet_inter_of_comapOn_id {m : MeasurableSpace Ω} {D F : Set Ω}
    (hD : MeasurableSet[m] D) (hF : MeasurableSet[@comapOn Ω Ω m id D] F) :
    MeasurableSet[m] (F ∩ D) := by
  obtain ⟨C, hC, h⟩ := hF
  rw [h, preimage_id]
  exact hC.inter hD

/-- On a measurable domain, the trace under the identity records the measurable intersections. -/
theorem measurableSet_comapOn_id_iff {m : MeasurableSpace Ω} {D F : Set Ω}
    (hD : MeasurableSet[m] D) : MeasurableSet[@comapOn Ω Ω m id D] F ↔
      MeasurableSet[m] (D ∩ F) := by
  constructor
  · intro hF
    simpa only [inter_comm] using measurableSet_inter_of_comapOn_id hD hF
  · intro hF
    refine ⟨D ∩ F, hF, ?_⟩
    rw [preimage_id]
    ext ω
    simp only [mem_inter_iff]
    tauto

/-- A trace-measurable function cut off to zero outside the domain is measurable. -/
theorem measurable_indicator_of_comapOn_id {m : MeasurableSpace Ω} {D : Set Ω}
    (hD : MeasurableSet[m] D) [Zero β] {f : Ω → β}
    (hf : Measurable[@comapOn Ω Ω m id D] f) : Measurable[m] (D.indicator f) := by
  intro U hU
  rw [indicator_preimage]
  refine (measurableSet_inter_of_comapOn_id hD (hf hU)).union ?_
  exact ((@measurable_const β Ω _ m 0) hU).diff hD

end ProbabilityTheory.MarkedPointProcess
