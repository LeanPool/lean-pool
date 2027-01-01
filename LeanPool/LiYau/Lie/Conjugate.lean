/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.Frame
public import LeanPool.LiYau.Lie.GradedAccess

/-! # Horizontal motion in directions obtained by conjugation -/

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



/-- Conjugation by the group element `x`. -/
def conjugate (x : X) : X → X := fun y => x*y*x⁻¹

/-- Adjoint action in the model space at the identity. -/
def adjoint (x : X) (v : GroupLieAlgebra I X) : E :=
  tangentSpaceCastModel I (conjugate x 1) (mfderiv I I (conjugate x) 1 v)

theorem conjugate_diff (x : X) : CMDiff 1 (conjugate x) :=
  (contMDiff_const.mul contMDiff_id).mul contMDiff_const

theorem initial_conjugate (x : X) (h : Velocity V γ 0 a) (j : γ 0 = 1) :
    initial I (conjugate x ∘ γ) = adjoint x (∑ i, a i • V i) := by
  have k := (((conjugate_diff (I:=I) x) (γ 0)).mdifferentiableAt one_ne_zero).hasMFDerivAt
  rw [initial_eq (k.comp 0 h) (by simp [conjugate,j])]
  change tangentSpaceCastModel I (conjugate x (γ 0)) (mfderiv I I (conjugate x) (γ 0)
    ((1:ℝ) • mulInvariantVectorField (∑ i, a i • V i) (γ 0))) = _
  rw [one_smul,j]
  unfold mulInvariantVectorField
  rw [show (fun y : X => 1*y) = id by ext; simp,mfderiv_id]
  rfl

theorem Travel.inverse (k : Travel V 1 x s) : Travel V 1 x⁻¹ s := by
  simpa using k.reverse.shift x⁻¹

theorem Travel.conjugate (k : Travel V 1 x s) (l : Travel V 1 y t) :
    Travel V 1 (Horizontal.conjugate x y) (s+t+s) :=
  path_product (path_product k l) k.inverse

variable [I.Boundaryless] [FiniteDimensional ℝ E]
theorem conjugate_arc (k : Travel V 1 x s) (i : ι) (p : 2 * s < r) :
    ∃ γ, ArcBudget V γ r ∧ initial I γ = adjoint x (V i) := by
  classical
  let b := fun j => if i = j then (1:ℝ) else 0
  have l : ∑ j, b j ^ 2 ≤ 1 := by simp [b,ite_pow]
  obtain ⟨γ,j,h⟩ := curve V b 1
  refine ⟨conjugate x ∘ γ,⟨by simp [conjugate,j],
    ((conjugate_diff (I:=I) x) _).comp 0 (regular_arc h),?_⟩,?_⟩
  · filter_upwards [arc_budget h l (show 0 < r-2*s by linarith)] with t ht
    obtain ⟨q,u,v⟩ := ht
    rw [j] at v
    exact ⟨_,by linarith,k.conjugate v⟩
  rw [initial_conjugate x h.self_of_nhds j]
  simp [b,ite_smul]

end Horizontal
end
end LiYau
