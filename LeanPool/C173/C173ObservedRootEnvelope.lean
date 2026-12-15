/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeHarmonicClockEnvelope
public import LeanPool.C173.C173ObservedDensity

/-! # Carry the full-path majorant through the physical unweighted observation -/
@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace C173.Call47
open Pathwise

/-- A full-state integrable majorant remains integrable after applying the
same fixed conditional kernel as the native B5 likelihood. -/
theorem integrable_observed_root_majorant {ι : Type*} [Fintype ι] {H : ℝ}
    (μ : Measure (StatePath ι H)) [IsFiniteMeasure μ]
    (E : StatePath ι H → ℝ) (hE : Measurable E) (hInt : Integrable E μ) :
    let obs : StatePath ι H → C(Horizon H, ℝ) := fun p ↦ unweightedReadout.comp p
    Integrable (fun y ↦ ∫ p, E p ∂condDistrib id obs μ y) (μ.map obs) := by
  let obs : StatePath ι H → C(Horizon H, ℝ) := fun p ↦ unweightedReadout.comp p
  have hobs : Measurable obs := (ContinuousMap.continuous_postcomp unweightedReadout).measurable
  let : CompleteSpace (StatePath ι H) :=
    (ContinuousMap.isometryEquivBoundedOfCompact (Horizon H) (ι → ℝ)).completeSpace
  let : PolishSpace (StatePath ι H) := inferInstance
  have hpair : Measurable (fun p : StatePath ι H ↦ (obs p, id p)) :=
    hobs.prodMk measurable_id
  have hprod : Integrable (fun z : C(Horizon H, ℝ) × StatePath ι H ↦ E z.2)
      (μ.map (fun p ↦ (obs p, id p))) :=
    (integrable_map_measure (hE.comp measurable_snd).aestronglyMeasurable
      hpair.aemeasurable).2 hInt
  exact hprod.integral_condDistrib_map hobs.aemeasurable aemeasurable_id

end C173.Call47
