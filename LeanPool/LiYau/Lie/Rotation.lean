/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Rotation.Lower
public import LeanPool.LiYau.Lie.AdStructure

/-! # The rotational and strictly lowering pieces of the infinitesimal adjoint action -/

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

open Rotation Growth

theorem ad_flow (I : ModelWithCorners ℝ E H) (X : Type*) [MetricSpace X]
    [ChartedSpace H X] [Group X] [LieGroup I ∞ X] [I.Boundaryless] (v : E) (t : ℝ) :
    ∃ x : X, NormedSpace.exp (t • adjointDerivative I X v) = adjointHom I X x := by
  obtain ⟨γ,h⟩ := Large.line_exists ((tangentSpaceCastModel I (1:X)).symm v)
  exact ⟨γ t,(h.ad_exp t).symm⟩

theorem ad_split (h : adFlag I X (Module.finrank ℝ E) = ⊤) (v : E) :
    ∃ S D, Split (adjointDerivative I X v) S D ∧
      (∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, ‖NormedSpace.exp (t • S)‖ ≤ B) ∧
      ∀ n : ℕ, ∀ w ∈ adFlag I X (n+1), D w ∈ adFlag I X n := by
  obtain ⟨S,D,z⟩ := Rotation.split (adjointDerivative I X v)
  obtain ⟨B,p,b⟩ := z.uniform (ad_flow I X v) h
  refine ⟨S,D,z,⟨B,p,b⟩,fun n => ?_⟩
  obtain ⟨K,_,k⟩ := block_bound (adjointHom I X) n
  apply z.lower (fun _ => adFlag_deriv n v) (fun _ => adFlag_deriv (n+1) v) b (K:=K)
  intro t
  obtain ⟨x,e⟩ := ad_flow I X v t
  rw [e]
  exact k x

variable [MeasurableSpace X] [BorelSpace X]
  [IsTopologicalGroup X] [LocallyCompactSpace X] [SecondCountableTopology X]

theorem Hormander.polynomial_rotation [PreconnectedSpace X] (h : Hormander V) (μ : Measure X)
    [μ.IsHaarMeasure] :
    let : MetricSpace X := h.generates.metric
    PolynomialGrowth μ 1 →
      ∀ v : E, ∃ S D, Split (adjointDerivative I X v) S D ∧
        (∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, ‖NormedSpace.exp (t • S)‖ ≤ B) ∧
        ∀ n : ℕ, ∀ w ∈ adFlag I X (n+1), D w ∈ adFlag I X n := by
  have a := h.polynomial_flag μ
  intro _ p
  exact ad_split (a p)

end Horizontal
end
end LiYau
