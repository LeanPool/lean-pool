/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! # Is continuous finite variation process -/

@[expose] public section

namespace PathLaws

open MeasureTheory Set
open scoped NNReal ENNReal

/-- The condition that the process has continuous paths of finite variation. -/
def IsContinuousFiniteVariationProcess
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {T : ℝ≥0}
    (A : Set.Iic T → Ω → EuclideanSpace ℝ ι) (P : Measure Ω) : Prop :=
  (∀ u, Measurable (A u)) ∧
  (∀ᵐ ω ∂P, Continuous (fun u => A u ω)) ∧
  (∀ᵐ ω ∂P, BoundedVariationOn (fun u => A u ω) Set.univ)

end PathLaws

end
