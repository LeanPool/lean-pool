/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Row.Center

/-! # Localizing a Gaussian bound and removing the exceptional sets -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau
variable {X : Type*} [MetricSpace X] {t r a b : ℝ} {x y o : X}

theorem gaussian_neighborhood (ht : 0 < t) (ha : 0 < a) (l : a ≤ b) (j : 1 ≤ b)
    (x : X) (w : y ∈ ball o (√t)) :
    exp (-(dist x y^2/(a*t))) ≤ exp 1 * exp (-(dist x o^2/(2*b*t))) := by
  rw [← exp_add,exp_le_exp]
  have z : dist x o^2 ≤ 2*dist x y^2 + 2*t := by
    rw [mem_ball] at w
    have e := pow_le_pow_left₀ dist_nonneg w.le 2
    rw [sq_sqrt ht.le] at e
    nlinarith [sq_nonneg (dist x y - dist y o),
      pow_le_pow_left₀ dist_nonneg (dist_triangle x y o) 2]
  have k := div_le_div_of_nonneg_left (sq_nonneg (dist x y))
    (mul_pos ha ht) (mul_le_mul_of_nonneg_right l ht.le)
  apply le_trans (neg_le_neg k)
  have p := ha.trans_le l
  field_simp
  nlinarith

theorem ae_ball_center [MeasurableSpace X] [SecondCountableTopology X] {μ : Measure X}
    {f g : X → ℝ} (hr : 0 < r) (c : Continuous g)
    (q : ∀ o, ∀ᵐ x ∂μ, x ∈ ball o r → f x ≤ g o) :
    ∀ᵐ x ∂μ, f x ≤ g x := by
  cases isEmpty_or_nonempty X with
  | inl h => exact ae_of_all _ fun x => isEmptyElim x
  | inr h =>
    filter_upwards [ae_all_iff.mpr (fun n => q (TopologicalSpace.denseSeq X n))] with x hx
    have i : IsClosed {y | r ≤ dist x y ∨ f x ≤ g y} :=
      (isClosed_le continuous_const (continuous_const.dist continuous_id)).union
        (isClosed_le continuous_const c)
    have j : r ≤ dist x x ∨ f x ≤ g x := by
      refine closure_minimal ?_ i (TopologicalSpace.denseRange_denseSeq X x)
      rintro _ ⟨n,rfl⟩
      exact or_iff_not_imp_left.mpr fun k => hx n (mem_ball.mpr (lt_of_not_ge k))
    exact j.resolve_left (by rw [dist_self];exact not_le.mpr hr)

end LiYau
