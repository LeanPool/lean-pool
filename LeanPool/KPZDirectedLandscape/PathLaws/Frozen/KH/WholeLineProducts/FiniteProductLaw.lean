/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Finite product law -/

@[expose] public section

open MeasureTheory Set
open scoped Topology

namespace PathLaws.WholeLine

/-- The finite product of the coordinate laws of continuous paths. -/
noncomputable def finiteProductLaw {ι : Type*} [Fintype ι]
    (P : ι → ProbabilityMeasure C(ℝ, ℝ)) : ProbabilityMeasure (ι → C(ℝ, ℝ)) :=
  ⟨Measure.pi (fun i => (P i : Measure C(ℝ, ℝ))), inferInstance⟩

end PathLaws.WholeLine

end
