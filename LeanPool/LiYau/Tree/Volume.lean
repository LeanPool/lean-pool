/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Tree.Converse

/-! # Doubling and the lower Ahlfors bound from arclength -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
namespace LiYau
noncomputable section
namespace Tree
variable {X : Type*} [MetricSpace X] {x y z u v : X} {r s : ℝ}


open FormData.IsDirichlet
variable [GeodesicSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} {R K : ℝ}

theorem volume_doubling (a : μ = μH[1]) (b : LinearGrowth μ R K) :
    VolumeBound μ R (max 1 (2*K)) := by
  intro x r hr l
  rcases le_total 0 K with k|k
  · by_cases s : ∃ y, r ≤ dist x y
    · obtain ⟨y,e⟩ := s
      have m : ENNReal.ofReal r ≤ μ (ball x r) := a.symm ▸ ball_length_le e
      refine (b x _ (by positivity) (show 2*r ≤ 2*R by linarith)).trans ?_
      rw [show K*(2*r) = 2*K*r by ring,ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) m
    push Not at s
    have j : ball x (2*r) ⊆ ball x r := fun y _ => by
      rw [mem_ball,dist_comm]; exact s y
    exact (measure_mono j).trans (le_mul_of_one_le_left zero_le
      (ENNReal.one_le_ofReal.mpr (le_max_left _ _)))
  refine (b x _ (by positivity) (show 2*r ≤ 2*R by linarith)).trans ?_
  rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg k (by positivity))]
  exact zero_le

theorem lower [ProperSpace X] (x : X) (hr : 0 < r)
    (j : ENNReal.ofReal r ≤ ediam (univ : Set X)) :
    ENNReal.ofReal (r/2) ≤ μH[1] (ball x r) := by
  suffices ∃ y, r/2 ≤ dist x y by
    obtain ⟨y,i⟩ := this
    exact (ball_length_le i).trans (measure_mono (ball_subset_ball (by linarith)))
  by_contra! h
  obtain ⟨y,_,k⟩ := (isCompact_closedBall x r).exists_isMaxOn
    ⟨x,mem_closedBall_self hr.le⟩ (continuous_const.dist continuous_id).continuousOn
  have b (v) : dist x v ≤ dist x y := k (show v ∈ closedBall x r by
    rw [mem_closedBall,dist_comm]; linarith [h v])
  have t := j.trans (Metric.ediam_le_of_forall_dist_le (C := 2*dist x y)
    (fun u _ v _ => by linarith [b u,b v,dist_triangle u x v,dist_comm u x]))
  exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr (show 2*dist x y < r by linarith [h y]) |>.not_ge t

end Tree
end
end LiYau
