/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Graph.Arms

/-! # The exact star metric on small graph balls -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
namespace LiYau
noncomputable section
namespace MetricGraph
variable {X : Type*} [MetricSpace X] {x y z u v : X} {r s : ℝ}

variable {ι : Type*} {a b c d : ℝ}
namespace Network
variable (G : Network ι X) {i j : ι}

variable {G}
/-- The edge, exit parameter and orientation identifying an arm. -/
def Arm.label (a : G.Arm x y) := (a.idx,a.tip,decide (a.tip ≤ a.pt))

theorem same_label (a : G.Arm x y) (b : G.Arm x z) (e : a.label = b.label) :
    dist y z = |dist y x - dist z x| := by
  apply le_antisymm _ (abs_dist_sub_le _ _ _)
  simp only [Arm.label,Prod.mk.injEq,decide_eq_decide] at e
  have t := (G.edge a.idx).bound a.pt b.pt
  rw [a.val,e.1,b.val] at t
  rw [← a.radius,← b.radius,e.2.1]
  have h := e.2.2
  rw [e.2.1] at h
  rcases le_or_gt b.tip a.pt with i|i
  · rw [abs_of_nonneg (sub_nonneg.mpr i),abs_of_nonneg (sub_nonneg.mpr (h.mp i)),
      sub_sub_sub_cancel_right]
    exact t
  rw [abs_of_nonpos (sub_nonpos.mpr i.le),
    abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge (mt h.mpr i.not_ge))),
    show -(a.pt-b.tip) - -(b.pt-b.tip) = b.pt-a.pt by ring,abs_sub_comm]
  exact t

theorem Small.short (h : G.Small x r) (p : y ∈ ball x r) (q : z ∈ ball x r)
    (a : G.Arm x y) (b : G.Arm x z) (l : dist y z < dist y x + dist z x) :
    a.label = b.label := by
  have n : z ≠ x := by intro e; simp [e] at l
  obtain ⟨t,⟨d,w⟩,k⟩ := G.exit a.onEdge z
  rw [a.val] at k
  have p₁ := mem_ball.mp p
  have q₁ := mem_ball.mp q
  have e : (G.edge a.idx).γ t = z := by
    rcases w with j|j
    · exact j
    have u := h.unique a.idx t ⟨d,.inr j⟩ (by
      linarith [dist_triangle ((G.edge a.idx).γ t) z x,abs_nonneg (a.pt-t),h.pos])
    have v := (G.edge a.idx).bound a.pt t
    rw [a.val,u] at v
    rw [u,dist_comm x z] at k
    linarith
  obtain ⟨j,o⟩ := G.glue (h.internal q n d e) b.onEdge (e.trans b.val.symm)
  rw [e,dist_self,add_zero,o] at k
  have m : b.tip ∈ G.exits a.idx x := by rw [j]; exact b.origin
  have t₁ := h.apart _ _ a.origin _ m (by
    linarith [abs_sub_le a.tip a.pt b.tip,abs_sub_le a.pt b.pt b.tip,
      abs_sub_comm a.tip a.pt,a.radius,b.radius])
  simp only [Arm.label,j,t₁,Prod.mk.injEq,true_and,decide_eq_decide]
  rw [← k,← a.radius,← b.radius,t₁] at l
  constructor
  · intro i
    by_contra! w
    rw [abs_of_nonneg (by linarith : 0 ≤ a.pt-b.pt),abs_of_nonneg (sub_nonneg.mpr i),
      abs_of_nonpos (sub_nonpos.mpr w.le)] at l
    linarith
  intro i
  by_contra! w
  rw [abs_of_nonpos (by linarith : a.pt-b.pt ≤ 0),abs_of_nonpos (sub_nonpos.mpr w.le),
    abs_of_nonneg (sub_nonneg.mpr i)] at l
  linarith

end Network
end MetricGraph
end
end LiYau
