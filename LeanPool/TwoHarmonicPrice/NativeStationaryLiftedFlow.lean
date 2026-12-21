/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.MidpointLiftedPaths
public import Mathlib.Dynamics.Flow
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.MetricSpace.ProperSpace.Real
public import Mathlib.Topology.UniformSpace.CompactConvergence

import Mathlib.Tactic.Abel

/-! # Physical shifts of a complete nonnegative-time lift -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace C201.AppendixB

/-- Complete increments, in compact-open topology, with the origin fixed. -/
abbrev BasedContinuousPath (S E : Type*) [TopologicalSpace S] [Zero S] [TopologicalSpace E]
    [Zero E] :=
  { g : C(S, E) // g 0 = 0 }

/-- Gives the continuous paths on nonnegative time that start at zero. -/
abbrev HalfLinePath (E : Type*) [TopologicalSpace E] [Zero E] :=
  BasedContinuousPath ℝ≥0 E

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E]

/-- Recenter the entire half-line path at physical time `s`. -/
def halfLineIncrementShift (s : ℝ≥0) (g : HalfLinePath E) : HalfLinePath E :=
  ⟨⟨fun t => g.1 (s + t) - g.1 s,
      (g.1.continuous.comp (continuous_const.add continuous_id)).sub continuous_const⟩,
    by change g.1 (s + 0) - g.1 s = 0; simp⟩

@[simp]
theorem halfLineIncrementShift_eval (s t : ℝ≥0) (g : HalfLinePath E) :
    (halfLineIncrementShift s g).1 t = g.1 (s + t) - g.1 s :=
  rfl

private theorem continuous_path_eval {S X : Type*} [TopologicalSpace S] [Zero S]
    [LocallyCompactSpace S] [TopologicalSpace X] {u : X → BasedContinuousPath S E} {v : X → S}
    (hu : Continuous u) (hv : Continuous v) : Continuous fun x => (u x).1 (v x) :=
  continuous_eval.comp ((continuous_subtype_val.comp hu).prodMk hv)

@[fun_prop]
theorem continuous_halfLineIncrementShift :
    Continuous (Function.uncurry (halfLineIncrementShift (E := E))) := by
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  change
    Continuous fun p : (ℝ≥0 × HalfLinePath E) × ℝ≥0 => p.1.2.1 (p.1.1 + p.2) - p.1.2.1 p.1.1
  exact
    (continuous_path_eval (continuous_snd.comp continuous_fst)
          ((continuous_fst.comp continuous_fst).add continuous_snd)).sub
      (continuous_path_eval (continuous_snd.comp continuous_fst)
        (continuous_fst.comp continuous_fst))

@[fun_prop]
theorem continuous_halfLineIncrementShift_fixed (s : ℝ≥0) :
    Continuous (halfLineIncrementShift (E := E) s) :=
  continuous_halfLineIncrementShift.comp (continuous_const.prodMk continuous_id)

variable {T : Type*} [TopologicalSpace T] [AddCommGroup T] [IsTopologicalAddGroup T]

/-- The full physical shift updates the torus position and retains all lifted increments. -/
def halfLinePhysicalFlow (q : E →+ T) (hq : Continuous q) : Flow ℝ≥0 (T × HalfLinePath E)
    where
  toFun s x := (x.1 + q (x.2.1 s), halfLineIncrementShift s x.2)
  cont' := by
    refine (continuous_fst.comp continuous_snd |>.add (hq.comp ?_)).prodMk ?_
    · exact continuous_path_eval (continuous_snd.comp continuous_snd) continuous_fst
    · exact
        continuous_halfLineIncrementShift.comp
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  map_add' s t
    x := by
    apply Prod.ext
    · change x.1 + q (x.2.1 (s + t)) = x.1 + q (x.2.1 t) + q (x.2.1 (t + s) - x.2.1 t)
      rw [map_sub, add_comm s t]
      abel
    · apply Subtype.ext
      apply ContinuousMap.ext
      intro u
      simp only [halfLineIncrementShift_eval, add_comm s t]
      rw [add_assoc t s u]
      abel
  map_zero'
    x := by
    apply Prod.ext
    · change x.1 + q (x.2.1 0) = x.1
      simp [x.2.2]
    · apply Subtype.ext
      apply ContinuousMap.ext
      intro t
      simp [x.2.2]

@[simp]
theorem halfLinePhysicalFlow_start (q : E →+ T) (hq : Continuous q) (s : ℝ≥0)
    (x : T × HalfLinePath E) : (halfLinePhysicalFlow q hq s x).1 = x.1 + q (x.2.1 s) :=
  rfl

@[simp]
theorem halfLinePhysicalFlow_increment (q : E →+ T) (hq : Continuous q) (s t : ℝ≥0)
    (x : T × HalfLinePath E) :
    (halfLinePhysicalFlow q hq s x).2.1 t = x.2.1 (s + t) - x.2.1 s :=
  rfl

/-- A translation selected by the entire noise path still preserves independent Haar start. -/
theorem measurePreserving_independentHaarTranslate {W : Type*} [MeasurableSpace W]
    [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T] (η : Measure T)
    [IsProbabilityMeasure η] [η.IsAddRightInvariant] (ν : Measure W) [IsProbabilityMeasure ν]
    {f : W → T} (hf : Measurable f) :
    MeasurePreserving (fun x : T × W => (x.1 + f x.2, x.2)) (η.prod ν) (η.prod ν) := by
  have h : Measurable (fun x : T × W => (x.1 + f x.2, x.2)) :=
    (measurable_fst.add (hf.comp measurable_snd)).prodMk measurable_snd
  refine ⟨h, Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply h hA, Measure.prod_apply_symm (h hA), Measure.prod_apply_symm hA]
  apply lintegral_congr
  intro w
  have hsec : MeasurableSet ((fun y : T => (y, w)) ⁻¹' A) :=
    (measurable_id.prodMk measurable_const) hA
  exact (measurePreserving_add_right η (f w)).measure_preimage hsec.nullMeasurableSet

end C201.AppendixB
