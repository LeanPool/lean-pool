/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Algebra.Lie.Solvable
public import LeanPool.LiYau.Lie.RotationDerivation

/-! # The bounded adjoint quotient of a solvable group is abelian -/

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
omit [Fintype ι]
local notation "T" => tangentSpaceCastModel I (1:X)
local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
local instance : LieGroup I (minSmoothness ℝ 3) X := LieGroup.of_le (n:=∞) (by simp)
local notation "𝔤" => GroupLieAlgebra I X
open LieAlgebra Rotation

theorem lowering_square {v w : E}
    (j : adjointDerivative I X v (adjointDerivative I X v w) ∈ lowering I X) :
    adjointDerivative I X v w ∈ lowering I X := by
  apply nil_bounded (D:=adjointDerivative I X v) (fun _ => lowering_ideal v) w _ j
  obtain ⟨C,c⟩ := lowering_bounded I X w
  refine ⟨C,fun t => ?_⟩
  obtain ⟨x,e⟩ := ad_flow I X v t
  rw [e]
  exact c x

omit [I.Boundaryless] in
theorem ad_cast (x y : GroupLieAlgebra I X) :
    adjointDerivative I X (T x) (T y) = T ⁅x,y⁆ := by
  change bracketOp ((T).symm (T x)) (T y) = _
  rw [ContinuousLinearEquiv.symm_apply_apply,bracketOp_eq]

theorem lowering_solvable [LieAlgebra.IsSolvable (GroupLieAlgebra I X)]
    (x y : GroupLieAlgebra I X) :
    T ⁅x,y⁆ ∈ lowering I X := by
  obtain ⟨k,h⟩ := LieAlgebra.IsSolvable.solvable ℝ 𝔤
  have b (n : ℕ) (u : n ≤ k) (v w : 𝔤) (i : v ∈ derivedSeries ℝ 𝔤 n) :
      T ⁅v,w⁆ ∈ lowering I X := by
    induction u using Nat.decreasingInduction generalizing v w with
    | self =>
      rw [h] at i
      have j : v = 0 := i
      simp [j]
    | of_succ n _ ih =>
      have j : ⁅v,w⁆ ∈ derivedSeries ℝ 𝔤 n := by
        rw [← lie_skew v w]
        exact (derivedSeries ℝ 𝔤 n).neg_mem ((derivedSeries ℝ 𝔤 n).lie_mem i)
      have m : ⁅v,⁅v,w⁆⁆ ∈ derivedSeries ℝ 𝔤 (n+1) := by
        rw [derivedSeries_def,derivedSeriesOfIdeal_succ]
        exact LieSubmodule.lie_mem_lie i j
      have l := ih _ v m
      rw [← ad_cast]
      apply lowering_square
      apply lowering_square
      rw [ad_cast,ad_cast,ad_cast]
      rw [← lie_skew v ⁅v,⁅v,w⁆⁆,map_neg]
      exact (lowering I X).neg_mem l
  exact b 0 (Nat.zero_le _) x y (by rw [derivedSeries_def,derivedSeriesOfIdeal_zero];trivial)

end Horizontal
end
end LiYau
