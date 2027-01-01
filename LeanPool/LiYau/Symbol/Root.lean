/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Monotonicity.Lemmas

/-! # Local Lipschitz continuity of the square root of a nonnegative C² function -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff
namespace LiYau.DiffusionSymbol
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → ℝ} {a x y : E} {r : ℝ} {L : NNReal}

theorem remainder (c : ∀ z ∈ ball a r, DifferentiableAt ℝ f z)
    (l : LipschitzOnWith L (fderiv ℝ f) (ball a r)) (i : x ∈ ball a r)
    (j : y ∈ ball a r) :
    f y ≤ f x + fderiv ℝ f x (y-x) + L * ‖y-x‖^2 := by
  let K := ball a r ∩ closedBall x ‖y-x‖
  have b (z) (m : z ∈ K) : ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ L * ‖y-x‖ := by
    have d := mem_closedBall.mp m.2
    rw [dist_eq_norm] at d
    exact (l.norm_sub_le m.1 i).trans (mul_le_mul_of_nonneg_left d (by positivity))
  have k := (convex_ball a r).inter (convex_closedBall x ‖y-x‖)
  have p := k.norm_image_sub_le_of_norm_fderiv_le' (fun z (m : z ∈ K) => c z m.1) b
    ⟨i,mem_closedBall_self (norm_nonneg _)⟩ ⟨j,by simp [mem_closedBall,dist_eq_norm]⟩
  rw [Real.norm_eq_abs] at p
  linarith [(abs_le.mp p).2]

theorem root_bound (n : ∀ x, 0 ≤ f x) (c : ∀ z ∈ ball a r, DifferentiableAt ℝ f z)
    (l : LipschitzOnWith L (fderiv ℝ f) (ball a r)) (i : x ∈ ball a r)
    (j : y ∈ ball a r) (m : dist x a + √(f x) + ‖y - x‖ < r) :
    √(f y) ≤ √(f x) + (1+2*L)*‖y-x‖ := by
  by_cases e : y = x
  · simp [e]
  let d := ‖y-x‖
  let s := √(f x)
  let t := s+d
  have p : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr e)
  have q : 0 ≤ s := sqrt_nonneg _
  have u : 0 < t := by unfold t; positivity
  let z := x - (t/d) • (y-x)
  have b : z-x = -(t/d) • (y-x) := by simp [z]
  have w : ‖z-x‖ = t := by
    rw [b,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (div_pos u p)]
    exact div_mul_cancel₀ _ p.ne'
  have k : z ∈ ball a r := by
    apply (dist_triangle z x a).trans_lt
    rw [dist_eq_norm z,w]
    unfold t d s
    linarith
  have v := remainder c l i k
  rw [w,b,map_smul,smul_eq_mul] at v
  have S : s^2 = f x := sq_sqrt (n x)
  have B : (t/d) * fderiv ℝ f x (y-x) ≤ t * (s + L*t) := by
    have a' : s ≤ t := le_add_of_nonneg_right p.le
    linarith [n z,mul_le_mul_of_nonneg_left a' q]
  rw [div_mul_eq_mul_div,div_le_iff₀ p,mul_assoc,mul_le_mul_iff_right₀ u] at B
  have R := remainder c l i j
  apply (sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  change f y ≤ (s + (1+2*L)*d)^2
  change f y ≤ f x + fderiv ℝ f x (y-x) + L*d^2 at R
  unfold t at B
  have A : (0:ℝ) ≤ L := L.coe_nonneg
  nlinarith [mul_nonneg q p.le,mul_nonneg (mul_nonneg A q) p.le,
    mul_nonneg A (sq_nonneg d),sq_nonneg ((L:ℝ)*d)]


theorem root_local (n : ∀ x, 0 ≤ f x) (c : ContDiffAt ℝ 2 f a) :
    ∃ (C : ℝ) (U : Set E), U ∈ 𝓝 a ∧
      ∀ x ∈ U, ∀ y ∈ U, √(f y) ≤ √(f x) + C * ‖y-x‖ := by
  by_cases e : f a = 0
  · obtain ⟨L,T,t,l⟩ := (c.fderiv_right (m:=1) (by norm_num)).exists_lipschitzOnWith
    obtain ⟨r,p,k⟩ := Metric.mem_nhds_iff.mp
      ((show ∀ᶠ z in 𝓝 a, z ∈ T from t).and (c.eventually (by norm_num)))
    have d (z) (j : z ∈ ball a r) := (k j).2.differentiableAt (by norm_num)
    have b : ∀ᶠ z in 𝓝 a, √(f z) < r/4 :=
      c.continuousAt.sqrt.eventually (gt_mem_nhds (by simp [e,p]))
    refine ⟨1+2*L,ball a (r/4) ∩ {z | √(f z) < r/4},
      inter_mem (ball_mem_nhds a (by positivity)) b,?_⟩
    intro x i y j
    have m := ball_subset_ball (x:=a) (show r/4 ≤ r by linarith)
    apply root_bound n d (l.mono fun _ j => (k j).1) (m i.1) (m j.1)
    rw [← dist_eq_norm]
    have w : √(f x) < r/4 := i.2
    linarith [mem_ball.mp i.1,mem_ball.mp j.1,dist_triangle y a x,dist_comm a x]
  obtain ⟨L,U,o,l⟩ := ((c.sqrt e).of_le (show (1:WithTop ℕ∞) ≤
    2 by norm_num)).exists_lipschitzOnWith
  refine ⟨L,U,o,fun x i y j => ?_⟩
  have v := l.norm_sub_le j i
  rw [Real.norm_eq_abs] at v
  linarith [(abs_le.mp v).2]

end
end LiYau.DiffusionSymbol
