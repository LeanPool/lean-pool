/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeOffDiagonalRootHilbert

/-! # The exact native observed path law gives the original time-zero Gibbs readout -/
@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped NNReal

namespace C173.Call47
open Pathwise

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}

/-- Evaluation of the actual unweighted native readout at date zero. -/
def nativeZeroObservation (H : ℝ≥0) : C(Horizon H, ℝ) → ℝ :=
  fun y ↦ y ⟨0, le_rfl, H.coe_nonneg⟩

/-- The observed endpoint test is measurable on the original path space. -/
theorem measurable_nativeZeroObservation (H : ℝ≥0) : Measurable (nativeZeroObservation H) :=
  ContinuousMap.measurable_eval _

/-- Projecting the literal original observed target path law to date zero
gives exactly the native initial Gibbs scalar readout, for every physical
target constructor, not just the harmonic reference. -/
theorem nativeObservedPath_zero_marginal {K : ι → ι → ℝ} {g h : ι → ℝ} {T : ℝ}
    (path : GibbsQuarticPath P K g h T) {H : ℝ≥0} (hH : 0 < H) :
    let obs : StatePath ι H → C(Horizon H, ℝ) := fun p ↦ unweightedReadout.comp p
    (((P.map (path.stateSegment H)).map obs).map (nativeZeroObservation H)) =
      (gibbsMeasure g h K T).map unweightedReadout := by
  let obs : StatePath ι H → C(Horizon H, ℝ) := fun p ↦ unweightedReadout.comp p
  let E := nativeZeroObservation H
  let e : Horizon H := ⟨0, le_rfl, H.coe_nonneg⟩
  have hObs : Measurable obs := (ContinuousMap.continuous_postcomp unweightedReadout).measurable
  have hE : Measurable E := measurable_nativeZeroObservation H
  have hH' : 0 < (H : ℝ) := NNReal.coe_pos.mpr hH
  change ((P.map (path.stateSegment H)).map obs).map E = _
  rw [Measure.map_map hE hObs,
    AEMeasurable.map_map_of_aemeasurable (hE.comp hObs).aemeasurable
      (path.stateSegment_aemeasurable hH'),
    ← path.state_initial.map_eq,
    AEMeasurable.map_map_of_aemeasurable unweightedReadout.continuous.measurable.aemeasurable
      path.state_initial.aemeasurable]
  apply Measure.map_congr
  filter_upwards [path.stateSegment_ae_extend hH'] with w hw
  have hs : (0 : ℝ) ∈ Icc 0 (H : ℝ) := e.property
  have he := hw 0 hs
  rw [extendPath, projIcc_of_mem H.coe_nonneg hs] at he
  exact congrArg unweightedReadout he

end C173.Call47
