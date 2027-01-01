/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Geometry.Manifold.Algebra.Structures
public import LeanPool.LiYau.Lie.MassDerivative
public import LeanPool.LiYau.Vector.Graph

/-! # The horizontal Sobolev graph as a closed subspace of a finite L² sum -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X]
  {v : GroupLieAlgebra I X} [Fintype ι] {V : ι → GroupLieAlgebra I X}
  {f g : X → ℝ} {x : X}
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
namespace Horizontal

/-- The product L² space of a function and its derivative components. -/
abbrev Ambient (μ : Measure X) (ι : Type*) := TangentGraph.Ambient μ ι

/-- Select the function itself or one of its directional derivatives. -/
def component (V : ι → GroupLieAlgebra I X) (f : X → ℝ) : Option ι → X → ℝ :=
  TangentGraph.component (fun i => mulInvariantVectorField (V i)) f

omit [LieGroup I ∞ X] [BorelSpace X] [MeasurableSpace X] [Fintype ι] in
theorem component_add (V : ι → GroupLieAlgebra I X) (c : CMDiff ∞ f) (d : CMDiff ∞ g)
    (j : Option ι) (x : X) :
    component V (f+g) j x = component V f j x + component V g j x :=
  TangentGraph.component_add (fun i => mulInvariantVectorField (V i)) c d j x

omit [LieGroup I ∞ X] [BorelSpace X] [MeasurableSpace X] [Fintype ι] in
theorem component_smul (V : ι → GroupLieAlgebra I X) (c : CMDiff ∞ f) (r : ℝ)
    (j : Option ι) (x : X) :
    component V (r • f) j x = r * component V f j x :=
  TangentGraph.component_smul (fun i => mulInvariantVectorField (V i)) c r j x

/-- The derivative graph of compactly supported smooth functions. -/
def core (μ : Measure X) (V : ι → GroupLieAlgebra I X) : Submodule ℝ (Ambient μ ι) :=
  TangentGraph.core μ (fun i => mulInvariantVectorField (V i))

/-- The closure of the smooth derivative graph. -/
abbrev graph (μ : Measure X) (V : ι → GroupLieAlgebra I X) :=
  TangentGraph.graph μ (fun i => mulInvariantVectorField (V i))

/-- The normed space of function and derivative tuples in the closed graph. -/
abbrev Space (μ : Measure X) (V : ι → GroupLieAlgebra I X) :=
  TangentGraph.Space μ (fun i => mulInvariantVectorField (V i))

instance (μ : Measure X) (V : ι → GroupLieAlgebra I X) : CompleteSpace (Space μ V) :=
  inferInstanceAs (CompleteSpace (TangentGraph.Space μ (fun i => mulInvariantVectorField (V i))))

/-- Project a graph element onto the function itself or a derivative component. -/
def read (μ : Measure X) (V : ι → GroupLieAlgebra I X) (j : Option ι) :
    Space μ V →L[ℝ] Lp ℝ 2 μ :=
  TangentGraph.read μ (fun i => mulInvariantVectorField (V i)) j

end Horizontal
end
end LiYau
