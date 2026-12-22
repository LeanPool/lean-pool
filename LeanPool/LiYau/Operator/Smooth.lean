/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import LeanPool.LiYau.Operator.Jet

/-! # Smooth operator families from smooth evaluation on every input -/

@[expose] public section

open Set Filter Topology Metric
open scoped ContDiff
namespace LiYau.OperatorSmooth
noncomputable section
universe u v
variable {E : Type u} {F : Type*} {G : Type (max u v)} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {s : Set E} {x : E}
  {f : E → F →L[ℝ] G} (o : IsOpen s) (h : ∀ v, ContDiffOn ℝ ∞ (fun x => f x v) s)
include o h

theorem differentiate {D : E → F →L[ℝ] E →L[ℝ] G}
    (a : ∀ y ∈ s, ∀ v, D y v = fderiv ℝ (fun z => f z v) y)
    (b : ∀ v, ContDiffOn ℝ ∞ (fun y => D y v) s) (i : x ∈ s) :
    HasFDerivAt f (D x).flip x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε e
  obtain ⟨r,j,k⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (o.mem_nhds i) ((continuous o b i).preimage_mem_nhds (ball_mem_nhds _ e)))
  filter_upwards [ball_mem_nhds (0:E) j] with z hz
  have y : x + z ∈ ball x r := by simpa [mem_ball,dist_eq_norm] using hz
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have m : ∀ u ∈ ball x r, DifferentiableAt ℝ (fun t => f t v) u :=
    fun u hu => ((h v).differentiableOn (by simp)).differentiableAt (o.mem_nhds (k hu).1)
  have n : ∀ u ∈ ball x r, ‖fderiv ℝ (fun t => f t v) u - D x v‖ ≤ ε * ‖v‖ := by
    intro u hu
    rw [← a _ (k hu).1]
    refine ((D u - D x).le_opNorm v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (dist_eq_norm (D u) (D x)) ▸ (mem_ball.mp (k hu).2).le
  have l := (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le' m n
    (mem_ball_self j) y
  rw [add_sub_cancel_left,mul_right_comm ε] at l
  exact l

theorem smooth_nat (n : ℕ) : ContDiffOn ℝ n f s := by
  induction n generalizing G with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun x i => (continuous o h i).continuousWithinAt
  | succ n ih =>
    obtain ⟨D,a,b⟩ := jets o h
    have d := fun x (i : x ∈ s) => differentiate o h a b i
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen o]
    refine ⟨fun x i => (d x i).differentiableAt.differentiableWithinAt,by simp,?_⟩
    have l : ContDiffOn ℝ n (fun z => (D z).flip) s := by
      let a : (F →L[ℝ] E →L[ℝ] G) →L[ℝ] E →L[ℝ] F →L[ℝ] G :=
        (ContinuousLinearMap.flipₗᵢ ℝ F E G).toContinuousLinearEquiv.toContinuousLinearMap
      have c : ContDiff ℝ n a := ContinuousLinearMap.contDiff _
      exact c.comp_contDiffOn (ih b)
    exact l.congr fun x i => (d x i).fderiv

theorem smooth_large : ContDiffOn ℝ ∞ f s :=
  contDiffOn_infty.mpr (smooth_nat o h)

omit o h in
theorem smooth {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : E → F →L[ℝ] Y} (a : IsOpen s)
    (b : ∀ w, ContDiffOn ℝ ∞ (fun z => g z w) s) :
    ContDiffOn ℝ ∞ g s := by
  let e : ULift.{u} Y ≃ₗᵢ[ℝ] Y := LinearIsometryEquiv.ulift ℝ Y
  let l := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let r := e.toContinuousLinearEquiv.toContinuousLinearMap
  have d : ContDiffOn ℝ ∞ (fun z => l.comp (g z)) s :=
    smooth_large a (fun w => l.contDiff.comp_contDiffOn (b w))
  exact (contDiffOn_const (c:=r) |>.clm_comp d).congr fun z _ => by
    ext w
    exact (e.apply_symm_apply _).symm

end
end LiYau.OperatorSmooth
