/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.AdDerivative
public import LeanPool.LiYau.Vector.Control

/-! # Smooth adjoint action and its differential at the identity -/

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



omit [Fintype ι] in
theorem smooth_Ad (I : ModelWithCorners ℝ E H) {X : Type*} [MetricSpace X] [ChartedSpace H X]
    [Group X] [LieGroup I ∞ X] : ContMDiff I 𝓘(ℝ,E →L[ℝ] E) ∞ (Ad I (X:=X)) := by
  intro x
  have c : ContMDiff (I.prod I) I ∞ (Function.uncurry (conjugate (X:=X))) :=
    (contMDiff_fst.mul contMDiff_snd).mul contMDiff_fst.inv
  have k := (c (x,1)).mfderiv conjugate (fun _ => (1:X))
    (contMDiffAt_const (n:=∞)) (by simp)
  apply k.congr_of_eventuallyEq
  filter_upwards with y
  symm
  rw [inTangentCoordinates_eq _ _ _ (by simp) (by simp [conjugate])]
  ext w
  let D : E →L[ℝ] E := mfderiv I I (conjugate y) 1
  change (tangentBundleCore I X).coordChange
    (achart H (conjugate y 1)) (achart H (conjugate x 1)) (conjugate y 1)
    (D ((tangentBundleCore I X).coordChange (achart H 1) (achart H 1) 1 w)) = Ad I y w
  have a (z : X) (w : E) :
      (tangentBundleCore I X).coordChange (achart H z) (achart H z) z w = w :=
    (tangentBundleCore I X).coordChange_self _ _ (mem_chart_source _ _) _
  rw [a (1 : X) w]
  have b : achart H (conjugate x 1) = achart H (conjugate y 1) := by simp [conjugate]
  rw [b, a (conjugate y 1) (D w)]
  rfl

/-- Apply the derivative of the adjoint action in the specified Lie algebra direction. -/
def infinitesimal (v : GroupLieAlgebra I X) (w : E) :=
  mvfderiv I (fun x : X => Ad I x w) 1 v

omit [Fintype ι] in
theorem smooth_action (w : E) :
    ContMDiff I 𝓘(ℝ,E) ∞ (fun x : X => Ad I x w) :=
  (smooth_Ad I).clm_apply contMDiff_const

theorem flow_action (w : E) (j : γ 0 = 1) (h : Velocity V γ 0 a) :
    HasDerivAt (fun t => Ad I (γ t) w) (infinitesimal (∑ i, a i • V i) w) 0 := by
  have derivative := VectorForm.hasDerivAt_comp_of_hasMFDerivAt h
    ((smooth_action (I := I) w (γ 0)).mdifferentiableAt (by simp))
  change HasDerivAt (fun t => Ad I (γ t) w)
    (mvfderiv I (fun x : X => Ad I x w) (γ 0) (mulInvariantVectorField (∑ i, a i • V i) (γ 0)))
    0 at derivative
  rw [j] at derivative
  unfold mulInvariantVectorField at derivative
  rw [show (fun y : X => 1 * y) = id by ext; simp, mfderiv_id] at derivative
  exact derivative

end Horizontal
end
end LiYau
