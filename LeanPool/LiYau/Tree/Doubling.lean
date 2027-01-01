/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Tree.Length
public import LeanPool.LiYau.Form.UniformLY

/-! # Choosing a segment at an arbitrary scale and comparing the endpoint volume -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
namespace LiYau
noncomputable section
namespace Tree
variable {X : Type*} [MetricSpace X] {x y z u v : X} {r s : ℝ}


open FormData.IsDirichlet

theorem select [GeodesicSpace X] [Nontrivial X] [ProperSpace X] (x : X) (hr : 0 < r) :
    ∃ y, 0 < dist x y ∧ dist x y ≤ r ∧ ball x (2*r) ⊆ ball x (2*dist x y) := by
  by_cases a : ∃ v, r ≤ dist x v
  · obtain ⟨v,hv⟩ := a
    obtain ⟨y,e,_⟩ := exists_dist hr.le hv
    exact ⟨y,e.symm ▸ hr,e.le,by rw [e]⟩
  push Not at a
  obtain ⟨y,_,k⟩ := (isCompact_closedBall x r).exists_isMaxOn
    ⟨x,mem_closedBall_self hr.le⟩ (continuous_const.dist continuous_id).continuousOn
  have b (v) : dist x v ≤ dist x y := k (show v ∈ closedBall x r by
    rw [mem_closedBall,dist_comm]; exact (a v).le)
  obtain ⟨u,i⟩ := exists_ne x
  have p := (dist_pos.mpr i.symm).trans_le (b u)
  exact ⟨y,p,(a y).le,fun v _ => mem_ball.mpr (by rw [dist_comm]; linarith [b v])⟩

variable [MeasurableSpace X] {μ : Measure X} {R C : ℝ}

theorem four_doubles (Dbl : VolumeBound μ R C) (k : 0 < r) (l : 2 * r ≤ R) (x : X) :
    μ (ball x (4*r)) ≤ ENNReal.ofReal C ^ 4 * μ (ball x (r/4)) := by
  have a := Dbl x (2*r) (by positivity) l
  have b := Dbl x r k (by linarith)
  have c := Dbl x (r/2) (by positivity) (by linarith)
  have d := Dbl x (r/4) (by positivity) (by linarith)
  rw [show 2*(2*r) = 4*r by ring] at a
  rw [show 2*(r/2) = r by ring] at c
  rw [show 2*(r/4) = r/2 by ring] at d
  refine a.trans ?_
  grw [b,c,d]
  exact le_of_eq (by ring)

end Tree
end
end LiYau
