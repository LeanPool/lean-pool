/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Tactic.Monotonicity.Lemmas

/-! # A uniform mixed remainder estimate in product coordinates -/

@[expose] public section

open Set Filter Topology Metric
namespace LiYau
noncomputable section
namespace Balanced
variable {X : Type*} [MetricSpace X] [Group X] [IsTopologicalGroup X]

open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem mixed (F : E × E × E → E) (c : ContDiffAt ℝ ∞ F 0)
    (a : ∀ᶠ p : E × E in 𝓝 0, F (p.1, p.2, p.1) = 0 ∧ F (p.1, p.1, p.2) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p : E × E × E in 𝓝 0,
      ‖F p‖ ≤ C * ‖p.2.1-p.1‖ * ‖p.2.2-p.1‖ := by
  obtain ⟨K,S,hS,k⟩ := (c.fderiv_right (m:=1) (by simp)).exists_lipschitzOnWith
  obtain ⟨r,hr,l⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hS ((c.of_le (m:=1) (by simp)).eventually (by simp)))
  obtain ⟨s,hs,h⟩ := Metric.mem_nhds_iff.mp a
  let δ := min r s
  have d : 0 < δ := lt_min hr hs
  have j {v w : E} (i : v ∈ ball 0 δ) (o : w ∈ ball 0 δ) :
      F (v,w,v) = 0 ∧ F (v,v,w) = 0 :=
    h (show (v,w) ∈ ball 0 s from by
      rw [mem_ball,Prod.dist_eq,max_lt_iff]
      exact ⟨(mem_ball.mp i).trans_le (min_le_right _ _),(mem_ball.mp o).trans_le (min_le_right _
        _)⟩)
  have m {v w z : E} (i : v ∈ ball 0 δ) (o : w ∈ ball 0 δ) (g : z ∈ ball 0 δ) :
      (v,w,z) ∈ S ∧ DifferentiableAt ℝ F (v,w,z) := by
    have e := l (show (v,w,z) ∈ ball 0 r from by
      rw [mem_ball,Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff]
      exact ⟨(mem_ball.mp i).trans_le (min_le_left _ _),(mem_ball.mp o).trans_le
        (min_le_left _ _),(mem_ball.mp g).trans_le (min_le_left _ _)⟩)
    exact ⟨e.1,e.2.differentiableAt one_ne_zero⟩
  refine ⟨K,K.coe_nonneg,?_⟩
  filter_upwards [ball_mem_nhds (0:E × E × E) d] with ⟨v,w,z⟩ hz
  rw [mem_ball,Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff] at hz
  obtain ⟨iv,iw,iz⟩ := hz
  let g := fun t => F (v,w,t) - F (v,v,t)
  let L := fun t => fderiv ℝ F (v,w,t) - fderiv ℝ F (v,v,t)
  let M := (0 : E →L[ℝ] E).prod ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E))
  have b (t) (ht : t ∈ ball 0 δ) : HasFDerivAt g ((L t).comp M) t := by
    have u (x : E) : HasFDerivAt (fun y => (v,x,y)) M t :=
      (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
    exact (((m iv iw ht).2.hasFDerivAt.comp t (u w)).sub
      ((m iv iv ht).2.hasFDerivAt.comp t (u v)))
  have o (t) (ht : t ∈ ball 0 δ) : ‖(L t).comp M‖ ≤ K*‖w-v‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    have y := k.dist_le_mul _ (m iv iw ht).1 _ (m iv iv ht).1
    rw [dist_eq_norm,Prod.dist_eq,Prod.dist_eq,dist_self,dist_self,
      max_eq_left dist_nonneg,max_eq_right dist_nonneg,dist_eq_norm] at y
    refine ((L t).le_opNorm (M x)).trans ?_
    have e : ‖M x‖ = ‖x‖ := by
      change ‖((0:E),(0:E),x)‖ = _
      simp [Prod.norm_def]
    rw [e]
    exact mul_le_mul_of_nonneg_right y (norm_nonneg _)
  have y := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun t ht => (b t ht).hasFDerivWithinAt) o (convex_ball _ _) iv iz
  simpa only [g,(j iv iz).2,(j iv iw).1,(j iv iv).1,sub_zero] using y

end Balanced
end
end LiYau
