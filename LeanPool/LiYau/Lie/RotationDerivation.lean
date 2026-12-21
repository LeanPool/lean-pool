/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Rotation.Derivation
public import LeanPool.LiYau.Lie.Rotation

/-! # The adjoint rotations preserve brackets and centralize nilpotent directions -/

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

open Rotation

omit [I.Boundaryless] in
theorem ad_derivation (I : ModelWithCorners ℝ E H) (X : Type*) [MetricSpace X]
    [ChartedSpace H X] [Group X] [LieGroup I ∞ X] (v : E) :
    Derivation (adjointDerivative I X) (adjointDerivative I X v) := by
  let T₀ := tangentSpaceCastModel I (1:X)
  intro w u
  obtain ⟨x,rfl⟩ := T₀.surjective v
  obtain ⟨y,rfl⟩ := T₀.surjective w
  have a (v : GroupLieAlgebra I X) : adjointDerivative I X (T₀ v) = bracketOp v := by
    change bracketOp (T₀.symm (T₀ v)) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [a,a,bracketOp_eq,a,bracket_comm,sub_add_cancel]

omit [I.Boundaryless] in
theorem rotation_centralizes {v w : E} {S D : E →L[ℝ] E}
    (h : Split (adjointDerivative I X v) S D)
    {n : ℕ} (e : (adjointDerivative I X v ^ n) w = 0) :
    Commute S (adjointDerivative I X w) :=
  (h.derivation (ad_derivation I X v)).1.commutes (h.kernel w e)

end Horizontal
end
end LiYau
