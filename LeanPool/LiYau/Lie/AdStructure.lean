/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.AdCompactQuotient
public import LeanPool.LiYau.Growth.Quotient

/-! # A nilpotent ideal and relatively compact quotient action -/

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
namespace Horizontal
variable [I.Boundaryless] [FiniteDimensional ℝ E]
open FormData.IsDirichlet
local notation "T" => tangentSpaceCastModel I (1:X)

open Growth

theorem lowering_compact (I : ModelWithCorners ℝ E H) (X : Type*) [MetricSpace X]
    [ChartedSpace H X] [Group X] [LieGroup I ∞ X] [I.Boundaryless] :
    IsCompact (closure (range (quotient (lowering_stable (I:=I) (X:=X))))) :=
  compact_quotient _ (lowering_bounded I X)

omit [I.Boundaryless] in
theorem lowering_product {l : List E} (h : ∀ v ∈ l, v ∈ lowering I X)
    {w : E} (p : w ∈ adFlag I X l.length) :
    (l.map (adjointDerivative I X)).prod w = 0 := by
  induction l using List.reverseRecOn generalizing w with
  | nil =>
    change w ∈ (⊥ : Submodule ℝ E) at p
    exact p
  | append_singleton l v ih =>
    rw [List.length_append,List.length_singleton] at p
    rw [List.map_append,List.prod_append,List.map_singleton,List.prod_singleton]
    exact ih (fun y hy => h y (by simp [hy])) (h v (by simp) _ w p)

variable [MeasurableSpace X] [BorelSpace X]
  [IsTopologicalGroup X] [LocallyCompactSpace X] [SecondCountableTopology X]

theorem Hormander.polynomial_structure [PreconnectedSpace X] (h : Hormander V) (μ : Measure X)
    [μ.IsHaarMeasure] :
    let : MetricSpace X := h.generates.metric
    PolynomialGrowth μ 1 →
      IsCompact (closure (range (quotient (lowering_stable (I:=I) (X:=X))))) ∧
      ∀ l : List E, l.length = Module.finrank ℝ E → (∀ v ∈ l, v ∈ lowering I X) →
        (l.map (adjointDerivative I X)).prod = 0 := by
  have a := h.polynomial_flag μ
  intro _ p
  refine ⟨lowering_compact I X,fun l hl b => ?_⟩
  ext w
  exact lowering_product b (w:=w) (by rw [hl,a p]; trivial)

end Horizontal
end
end LiYau
