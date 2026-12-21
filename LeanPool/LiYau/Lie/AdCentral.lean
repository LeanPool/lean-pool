/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.AdNaturality

/-! # Controlling brackets through the quotient by the centre -/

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

local instance actionComplete : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
local instance actionGroup : LieGroup I (minSmoothness ℝ 3) X := LieGroup.of_le (n:=∞) (by simp)

omit [I.Boundaryless] in
theorem adjoint_skew (I : ModelWithCorners ℝ E H) (X : Type*) [MetricSpace X]
    [ChartedSpace H X] [Group X] [LieGroup I ∞ X] (v w : E) :
    adjointDerivative I X v w = -adjointDerivative I X w v := by
  let T₀ := tangentSpaceCastModel I (1:X)
  obtain ⟨a,rfl⟩ := T₀.surjective v
  obtain ⟨b,rfl⟩ := T₀.surjective w
  change bracketOp (T₀.symm (T₀ a)) (T₀ b) = -bracketOp (T₀.symm (T₀ b)) (T₀ a)
  rw [ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply,
    bracketOp_eq,bracketOp_eq,← map_neg]
  exact congrArg T₀ (lie_skew (L:=GroupLieAlgebra I X) a b).symm

omit [I.Boundaryless] in
theorem adjoint_product (I : ModelWithCorners ℝ E H) (X : Type*) [MetricSpace X]
    [ChartedSpace H X] [Group X] [LieGroup I ∞ X] :
    ∃ K : ℝ, 0 < K ∧ ∀ v w : E, ‖adjointDerivative I X v w‖ ≤
      ‖adjointDerivative I X v‖ * (K * ‖adjointDerivative I X w‖) := by
  let D := (adjointDerivative I X).toLinearMap
  obtain ⟨S,h⟩ := D.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict D)
  let P := S.toContinuousLinearMap
  refine ⟨‖P‖+1,by positivity,fun v w => ?_⟩
  let y := D.rangeRestrict w
  have e : adjointDerivative I X (P y) = adjointDerivative I X w := by
    exact congrArg Subtype.val (DFunLike.congr_fun h y)
  have f : adjointDerivative I X v w = adjointDerivative I X v (P y) := by
    rw [adjoint_skew I X v w,adjoint_skew I X v (P y),e]
  rw [f]
  exact ((adjointDerivative I X v).le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((P.le_opNorm y).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (norm_nonneg y))) (norm_nonneg _))

end Horizontal
end
end LiYau
