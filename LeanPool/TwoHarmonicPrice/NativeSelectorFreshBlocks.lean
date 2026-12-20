/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeSelectorWienerCut

/-! # Native Selector Fresh Blocks -/

@[expose] public section

noncomputable section

open MeasureTheory Measure ProbabilityTheory Set Filter Metric
open scoped NNReal ENNReal BoundedContinuousFunction Topology ContDiff

namespace C201.AppendixB.Selector.Common
open SpeedChange.OneSided _root_.C201.AppendixB.Selector.Cells
variable {ι : Type} [Fintype ι]
namespace Restart
open _root_.C201.AppendixB.Path

/-- A bank of two scalar Brownian paths for each cell. -/
abbrev Bank (ι : Type) :=
  BlockNoise ι (Fin 2)
/-- The selector noise together with the bank of cell noises. -/
abbrev Tail (ι : Type) :=
  Noise × Bank ι
/-- The product law of a fresh selector Brownian path and fresh cell paths. -/
abbrev fresh (ι : Type) [Fintype ι] : Measure (Tail ι) :=
  W.prod blockNoiseLaw

/-- Stops each path in the noise bank at its assigned cell clock. -/
def keepB (c : ι → ℝ≥0) (x : Bank ι) : Bank ι := fun i => retain (c i.1) (x i)
/-- Reads each cell’s future increments relative to its assigned clock. -/
def shiftB (c : ι → ℝ≥0) (x : Bank ι) : Bank ι := fun i =>
  halfLineIncrementShift (c i.1) (x i)

omit [Fintype ι] in
theorem keepB_cont : Continuous (Function.uncurry (keepB (ι := ι))) :=
  continuous_pi fun i =>
    retain_cont.comp (f := fun a : (ι → ℝ≥0) × Bank ι => (a.1 i.1, a.2 i))
      (((continuous_apply i.1).comp continuous_fst).prodMk
        ((continuous_apply i).comp continuous_snd))
omit [Fintype ι] in
theorem shiftB_cont : Continuous (Function.uncurry (shiftB (ι := ι))) :=
  continuous_pi fun i =>
    continuous_halfLineIncrementShift.comp (f := fun a : (ι → ℝ≥0) × Bank ι =>
      (a.1 i.1, a.2 i))
      (((continuous_apply i.1).comp continuous_fst).prodMk
        ((continuous_apply i).comp continuous_snd))

theorem split_B (c : ι → ℝ≥0) :
    MeasurePreserving (fun x : Bank ι => (keepB c x, shiftB c x)) blockNoiseLaw
      ((blockNoiseLaw.map (keepB c)).prod blockNoiseLaw) := by
  let μ := fun i : ι × Fin 2 => W.map (retain (c i.1))
  let ν := fun _ : ι × Fin 2 => W
  have hm (i : ι × Fin 2) : MeasurePreserving (retain (c i.1)) W (μ i) := ⟨retain_m _, rfl⟩
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i =>
    ⟨by
      rw [← (hm i).map_eq, Measure.map_apply (hm i).measurable MeasurableSet.univ,
        preimage_univ, measure_univ]⟩
  have H : MeasurePreserving (keepB c) blockNoiseLaw (Measure.pi μ) :=
    measurePreserving_pi ν μ (fun i => hm i)
  rw [H.map_eq]
  let u (x : (ι × Fin 2 → Noise × Noise)) : Bank ι × Bank ι :=
    (fun i => (x i).1, fun i => (x i).2)
  have m : Measurable u :=
    (Measurable.of_eval (fun i => measurable_fst.comp (measurable_pi_apply i))).prodMk
      (Measurable.of_eval (fun i => measurable_snd.comp (measurable_pi_apply i)))
  have p := pair_pi μ ν
  have q :
    MeasurePreserving u (Measure.pi fun i => (μ i).prod (ν i))
      ((Measure.pi μ).prod (Measure.pi ν)) := by
    refine ⟨m, ?_⟩
    rw [← p.map_eq, Measure.map_map m p.measurable]
    exact Measure.map_id
  exact q.comp (measurePreserving_pi ν _ fun i => split_W (c i.1))

theorem split_integral {A E B : Type*} [MeasurableSpace A] [MeasurableSpace E]
    [MeasurableSpace B] {μ : Measure A} {ν : Measure B} [IsProbabilityMeasure ν] {r : A → E}
    {g : A → B} (h : MeasurePreserving (fun x => (r x, g x)) μ ((μ.map r).prod ν))
    (f : E → B → ℝ≥0∞) (hf : Measurable (Function.uncurry f)) :
    (∫⁻ x, f (r x) (g x) ∂μ) = ∫⁻ x, ∫⁻ y, f (r x) y ∂ν ∂μ := by
  have hr : Measurable r := measurable_fst.comp h.measurable
  have e := h.lintegral_comp hf
  rw [lintegral_prod _ hf.aemeasurable] at e
  exact e.trans (lintegral_map (f := fun a => ∫⁻ y, f a y ∂ν) hf.lintegral_prod_right' hr)
end Restart
end C201.AppendixB.Selector.Common
