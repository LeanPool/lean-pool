/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.AdSpan

/-! # The adjoint representation and the span of short conjugates -/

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
variable {y z : X} {r s t : ℝ} {γ : ℝ → X} {a : ι → ℝ}


omit [Fintype ι]

/-- The derivative of conjugation at the identity, expressed in model-space coordinates. -/
def Ad (I : ModelWithCorners ℝ E H) {X : Type*} [MetricSpace X] [ChartedSpace H X]
    [Group X] (x : X) : E →L[ℝ] E :=
  (tangentSpaceCastModel I (conjugate x 1)).toContinuousLinearMap.comp
    ((mfderiv I I (conjugate x) 1).comp
      (tangentSpaceCastModel I (1:X)).symm.toContinuousLinearMap)

omit [LieGroup I ∞ X] in
theorem Ad_apply (x : X) (v : GroupLieAlgebra I X) :
    Ad I x (tangentSpaceCastModel I (1:X) v) = adjoint x v := by
  simp [Ad,adjoint]

omit [LieGroup I ∞ X] in
theorem Ad_one (I : ModelWithCorners ℝ E H) (X : Type*) [MetricSpace X] [ChartedSpace H X]
  [Group X] :
    Ad I (1:X) = ContinuousLinearMap.id ℝ E := by
  unfold Ad
  rw [show conjugate (1:X) = id by ext; simp [conjugate],mfderiv_id]
  ext v
  simp

theorem Ad_mul (x y : X) (w : E) : Ad I (x*y) w = Ad I x (Ad I y w) := by
  let v := (tangentSpaceCastModel I (1:X)).symm w
  have e : conjugate (x*y) = conjugate x ∘ conjugate y := by
    ext; simp [conjugate,mul_assoc]
  have j := mfderiv_comp_apply_of_eq (1:X)
    (((conjugate_diff (I:=I) x) 1).mdifferentiableAt one_ne_zero)
    (((conjugate_diff (I:=I) y) 1).mdifferentiableAt one_ne_zero)
    (by simp [conjugate] : conjugate y 1 = 1) v
  unfold Ad
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe]
  rw [← e] at j
  exact congrArg (tangentSpaceCastModel I (conjugate x 1)) j

end Horizontal
end
end LiYau
