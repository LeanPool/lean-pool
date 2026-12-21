/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Tree.Gamma
public import LeanPool.LiYau.Tree.Patch

/-! # Local resistance of the arclength form -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
namespace LiYau
noncomputable section
namespace Tree
variable {X : Type*} [MetricSpace X] {x y z u v : X} {r s : ℝ}

namespace Atlas
variable {T : Atlas X} [MeasurableSpace X] [BorelSpace X]
  {f g : X → ℝ} {K L : ℝ≥0}
local notation "ℓ" => (μH[1] : Measure X)
variable [Nontrivial X] [ProperSpace X] [GeodesicSpace X]
  [IsLocallyFiniteMeasure (μH[1] : Measure X)]

omit [Nontrivial X] [ProperSpace X] [GeodesicSpace X] [MeasurableSpace X] [BorelSpace X]
  [IsLocallyFiniteMeasure (μH[1] : Measure X)] in
theorem carrier_ball (A : Segment X) (h : A.len < r) : A.carrier ⊆ ball (A.γ 0) r := by
  rintro z ⟨t,i,rfl⟩
  rw [mem_ball,dist_comm,A.unit le_rfl i.1 i.2,sub_zero]
  exact i.2.trans_lt h

theorem radial (T : Atlas X) : Radial T.dirichlet T.dominant := by
  intro a
  obtain ⟨f,c,j,p⟩ := version a
  refine ⟨f,c,j,?_⟩
  intro x y r i
  by_cases e : x = y
  · simp [e]
  obtain ⟨A,b,d⟩ := Segment.join e
  have t := A.ends
  rw [b,d] at t
  have q := p.bound A
  rw [b,d,sub_sq_comm,A.pull_sq] at q
  rw [t]
  refine q.trans (mul_le_mul_of_nonneg_left ?_ A.pos.le)
  rw [integral_congr_ae (ae_restrict_of_ae (local_gamma j))]
  have l := carrier_ball A (t ▸ i)
  rw [b] at l
  exact setIntegral_mono_set (Lp.memLp (T.slopeL a)).integrable_sq.integrableOn
    (ae_of_all _ fun _ => sq_nonneg _) (Eventually.of_forall fun _ h => l h)

theorem unit_lip (T : Atlas X) (w : LipschitzWith 1 f) (k : HasCompactSupport f) :
    T.dirichlet.Admissible T.dominant f := by
  obtain ⟨a,j,q⟩ := T.lip_mem w k
  refine ⟨w.continuous,fun _ _ => ⟨univ,isOpen_univ,mem_univ _,a,j.mono fun _ h _ => h⟩,?_⟩
  filter_upwards [local_gamma j,q] with x hx h
  rw [hx,h,← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (T.grad_bound w x) 2).trans_eq (by simp)

theorem distance_cone (T : Atlas X) (x y : X) :
    ∃ f, T.dirichlet.Admissible T.dominant f ∧ dist x y = f x - f y := by
  let f (z : X) := max (dist x y - dist x z) 0
  have w : LipschitzWith 1 f := by
    refine LipschitzWith.max_const (LipschitzWith.of_dist_le_mul fun a b => ?_) _
    rw [Real.dist_eq,sub_sub_sub_cancel_left,NNReal.coe_one,one_mul,abs_le]
    constructor <;> linarith [dist_triangle x a b,dist_triangle x b a,dist_comm a b]
  have k : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x (dist x y)) ?_
    intro z h
    rw [mem_closedBall,dist_comm]
    exact le_of_not_gt fun i => h (max_eq_right (sub_nonpos.mpr i.le))
  exact ⟨f,T.unit_lip w k,by simp [f,dist_nonneg]⟩

end Atlas
end Tree
end
end LiYau
