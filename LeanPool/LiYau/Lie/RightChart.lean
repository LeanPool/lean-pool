/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.LeftChart

/-! # Conjugation relates the partial derivatives of multiplication -/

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


open VectorField
namespace Bracket
variable [I.Boundaryless]
omit [Fintype ι]
local notation "φ" => extChartAt I (1:X)
local notation "o" => (extChartAt I (1:X)) 1
local notation "ι₁" => tangentSpaceCastModel I (1:X)

omit [I.Boundaryless] in
theorem right_action (x : X) (v : GroupLieAlgebra I X)
    (k : MDifferentiableAt I 𝓘(ℝ, E) φ x) :
    mvfderiv I (φ ∘ (· * x)) 1 ((ι₁).symm (Ad I x (ι₁ v))) =
      mvfderiv I (φ ∘ (x * ·)) 1 v := by
  let f := φ ∘ (· * x)
  have e : f ∘ conjugate x = φ ∘ (x * ·) := by
    ext z
    simp [f,conjugate,mul_assoc]
  have j : MDifferentiableAt I I (· * x) 1 :=
    (contMDiff_mul_right (n:=∞)).contMDiffAt.mdifferentiableAt (by simp)
  have b : MDifferentiableAt I 𝓘(ℝ,E) f (conjugate x 1) := by
    rw [show conjugate x 1 = 1 by simp [conjugate]]
    exact (show MDifferentiableAt I 𝓘(ℝ,E) φ (1*x) by rwa [one_mul]).comp 1 j
  have m := mvfderiv_comp_apply _ b
    (((conjugate_diff (I:=I) x) 1).mdifferentiableAt one_ne_zero) v
  rw [e] at m
  rw [m,Ad_apply]
  unfold adjoint
  generalize mfderiv I I (conjugate x) 1 v = w
  revert w
  rw [show conjugate x 1 = 1 by simp [conjugate]]
  simp [f]

theorem right_left (v : GroupLieAlgebra I X) :
    (fun z => fderiv ℝ (product I X) (o,z) (Ad I ((φ).symm z) (ι₁ v),0)) =ᶠ[𝓝 o]
      fun z => fderiv ℝ (product I X) (z,o) (0,ι₁ v) := by
  filter_upwards [near_deriv (I:=I) (X:=X)] with z hz
  let x := (φ).symm z
  have k : MDifferentiableAt I 𝓘(ℝ,E) φ x :=
    (contMDiffAt_extChartAt' (n := ∞)
      (by simpa [x] using (φ).map_target hz.1)).mdifferentiableAt (by simp)
  have l : MDifferentiableAt I 𝓘(ℝ,E) (φ ∘ (x * ·)) 1 :=
    (show MDifferentiableAt I 𝓘(ℝ,E) φ (x*1) by rwa [mul_one]).comp 1
      ((contMDiff_mul_left (n:=∞)).contMDiffAt.mdifferentiableAt (by simp))
  have r : MDifferentiableAt I 𝓘(ℝ,E) (φ ∘ (· * x)) 1 :=
    (show MDifferentiableAt I 𝓘(ℝ,E) φ (1*x) by rwa [one_mul]).comp 1
      ((contMDiff_mul_right (n:=∞)).contMDiffAt.mdifferentiableAt (by simp))
  rw [partial_right hz.2.1,partial_left hz.2.2,derivative l v]
  have a := derivative r ((ι₁).symm (Ad I x (ι₁ v)))
  rw [ContinuousLinearEquiv.apply_symm_apply,right_action _ _ k] at a
  exact a

theorem right_id (w : E) : fderiv ℝ (product I X) (o,o) (w,0) = w := by
  rw [partial_right ((product_smooth (I:=I) (X:=X)).differentiableAt (by simp)),
    (φ).left_inv (mem_extChartAt_source _)]
  have l : ((φ ∘ (· * (1:X))) ∘ (φ).symm) =ᶠ[𝓝 o] id := by
    filter_upwards [extChartAt_target_mem_nhds (I:=I) (1:X)] with z i
    simp only [Function.comp_apply,mul_one,(φ).right_inv i,id_eq]
  rw [l.fderiv_eq,fderiv_id]
  rfl

end Bracket
end Horizontal
end
end LiYau
