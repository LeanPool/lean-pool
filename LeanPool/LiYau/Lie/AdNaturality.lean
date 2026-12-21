/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.AdPolynomial

/-! # Naturality of the infinitesimal adjoint representation -/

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

local instance centralComplete : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
local instance centralGroup : LieGroup I (minSmoothness ℝ 3) X := LieGroup.of_le (n:=∞) (by simp)

omit [I.Boundaryless] in
/-- The derivative at the identity of the adjoint action in model-space coordinates. -/
def adjointDerivative (I : ModelWithCorners ℝ E H) (X : Type*) [MetricSpace X]
    [ChartedSpace H X] [Group X] [LieGroup I ∞ X] :
    E →L[ℝ] E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => bracketOp ((tangentSpaceCastModel I (1:X)).symm v)
    map_add' := by
      intro v w
      ext z
      obtain ⟨a,rfl⟩ := (tangentSpaceCastModel I (1:X)).surjective z
      change bracketOp _ _ = bracketOp _ ((tangentSpaceCastModel I (1:X)) a) + bracketOp _
        ((tangentSpaceCastModel I (1:X)) a)
      rw [map_add,bracketOp_eq,bracketOp_eq,bracketOp_eq,← map_add]
      exact congrArg (tangentSpaceCastModel I (1:X)) (add_lie (L:=GroupLieAlgebra I X)
        (M:=GroupLieAlgebra I X) _ _ a)
    map_smul' := by
      intro r v
      ext z
      obtain ⟨a,rfl⟩ := (tangentSpaceCastModel I (1:X)).surjective z
      change bracketOp _ _ = r • bracketOp _ ((tangentSpaceCastModel I (1:X)) a)
      rw [map_smul,bracketOp_eq,bracketOp_eq]
      exact (congrArg (tangentSpaceCastModel I (1:X)) (smul_lie (L:=GroupLieAlgebra I X)
        (M:=GroupLieAlgebra I X) r _ a)).trans (map_smul _ _ _) }

theorem adjoint_natural (x : X) (v : E) :
    adjointDerivative I X (Ad I x v) = Ad I x * adjointDerivative I X v * Ad I x⁻¹ := by
  obtain ⟨u,rfl⟩ := (T).surjective v
  ext w
  let f := fun y : X => Ad I y w
  let g := fun y : X => Ad I y (Ad I x⁻¹ w)
  have a : MDifferentiableAt I 𝓘(ℝ,E) f (conjugate x 1) :=
    ((smooth_action w) _).mdifferentiableAt (by simp)
  have b : MDifferentiableAt I 𝓘(ℝ,E) g 1 :=
    ((smooth_action (Ad I x⁻¹ w)) _).mdifferentiableAt (by simp)
  have l := mvfderiv_comp_apply (1:X) a
    (((conjugate_diff (I:=I) x) 1).mdifferentiableAt one_ne_zero) u
  have e : f ∘ conjugate x = (Ad I x) ∘ g := by
    ext y; simp only [Function.comp_apply,f,g,conjugate,Ad_mul]
  have d := (Ad I x).hasFDerivAt (x:=g 1)
  rw [e,mvfderiv_comp_apply _ d.differentiableAt.mdifferentiableAt b,
    mvfderiv_eq_fderiv,d.fderiv] at l
  change bracketOp ((T).symm (Ad I x (T u))) w =
    Ad I x (bracketOp ((T).symm (T u)) (Ad I x⁻¹ w))
  rw [Ad_apply,ContinuousLinearEquiv.symm_apply_apply,bracketOp_apply,bracketOp_apply]
  refine Eq.trans ?_ l.symm
  unfold adjoint infinitesimal
  have hy : conjugate x 1 = 1 := by simp [conjugate]
  generalize mfderiv I I (conjugate x) 1 u = z
  revert z
  rw [hy]
  intro z
  rw [ContinuousLinearEquiv.symm_apply_apply]

end Horizontal
end
end LiYau
