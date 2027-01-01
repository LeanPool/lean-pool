/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.Uniformizable

/-! # Support-preserving approximation by Lipschitz functions -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
namespace LiYau
noncomputable section
namespace Tree
variable {X : Type*} [MetricSpace X] {x y z u v : X} {r s : ℝ}


variable [Nonempty X] {f : X → ℝ} {ε : ℝ}

theorem minorant (c : Continuous f) (k : HasCompactSupport f)
    (n : ∀ x, 0 ≤ f x) (p : 0 < ε) :
    ∃ (g : X → ℝ) (K : ℝ≥0), LipschitzWith K g ∧
      ∀ x, 0 ≤ g x ∧ g x ≤ f x ∧ f x - ε ≤ g x := by
  obtain ⟨δ,d,h⟩ := Metric.uniformContinuous_iff.mp
    (c.uniformContinuous_of_tendsto_cocompact k.is_zero_at_infty) ε p
  obtain ⟨C, j⟩ := c.bddAbove_range_of_hasCompactSupport k
  let L := |C| / δ
  have b : 0 ≤ L := by unfold L; positivity
  let g (x : X) := ⨅ y, f y + L * dist x y
  have e (x : X) : BddBelow (range fun y => f y + L * dist x y) := by
    refine ⟨0,forall_mem_range.mpr fun y => add_nonneg (n y) ?_⟩
    exact mul_nonneg b dist_nonneg
  have l (x y : X) : g x ≤ f y + L * dist x y := ciInf_le (e x) y
  have w (x y : X) : g x - g y ≤ L * dist x y := by
    rw [sub_le_comm]
    refine le_ciInf fun z => ?_
    linarith [l x z,mul_le_mul_of_nonneg_left (dist_triangle x y z) b]
  refine ⟨g,L.toNNReal,LipschitzWith.of_dist_le_mul fun x y => ?_,fun x => ⟨?_,?_,?_⟩⟩
  · rw [Real.dist_eq,Real.coe_toNNReal _ b,abs_le]
    constructor <;> linarith [w x y,w y x,dist_comm x y,
      show L * dist y x = L * dist x y by rw [dist_comm]]
  · exact le_ciInf fun y => add_nonneg (n y) (mul_nonneg b dist_nonneg)
  · simpa using l x x
  refine le_ciInf fun y => ?_
  rcases lt_or_ge (dist x y) δ with i|i
  · have u := h i
    rw [Real.dist_eq,abs_lt] at u
    linarith [mul_nonneg b (dist_nonneg (x := x) (y := y))]
  have m := mul_le_mul_of_nonneg_left i b
  rw [show L * δ = |C| from div_mul_cancel₀ _ d.ne'] at m
  have q : f x ≤ C := j (mem_range_self x)
  linarith [n y,le_abs_self C]


theorem lip_uniform (c : Continuous f) (k : HasCompactSupport f) (p : 0 < ε) :
    ∃ (g : X → ℝ) (K : ℝ≥0), LipschitzWith K g ∧ HasCompactSupport g ∧
      (∀ x, |g x - f x| < ε) ∧ ∀ x, f x = 0 → g x = 0 := by
  have t {g : X → ℝ} (l : HasCompactSupport g) :
      HasCompactSupport (fun x => max (g x) 0) := by
    refine HasCompactSupport.of_support_subset_isCompact l.isCompact fun x h =>
      subset_tsupport g (fun e => h ?_)
    simp [e]
  obtain ⟨u,K,i,a⟩ := minorant (c.max continuous_const) (t k)
    (fun _ => le_max_right _ _) (half_pos p)
  obtain ⟨v,L,j,b⟩ := minorant (c.neg.max continuous_const) (t k.neg)
    (fun _ => le_max_right _ _) (half_pos p)
  have e (x : X) (h : f x = 0) : (u-v) x = 0 := by
    have m := a x
    have n := b x
    simp [h] at m n
    rw [Pi.sub_apply];linarith
  refine ⟨u-v,_,i.sub j,HasCompactSupport.of_support_subset_isCompact k.isCompact
    (fun x h => subset_tsupport f (fun w => h (e x w))),?_,e⟩
  intro x
  have m := a x
  have n := b x
  simp only [Pi.neg_apply] at n
  rw [Pi.sub_apply,abs_lt]
  rcases le_total (f x) 0 with h|h
  · rw [max_eq_right h] at m
    rw [max_eq_left (neg_nonneg.mpr h)] at n
    constructor <;> linarith
  rw [max_eq_left h] at m
  rw [max_eq_right (neg_nonpos.mpr h)] at n
  constructor <;> linarith

end Tree
end
end LiYau
