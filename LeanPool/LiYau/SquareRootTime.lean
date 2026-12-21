/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.LocalMechanism

/-! # Removing the inverse square-root singularity by changing the time variable -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau
noncomputable section
variable {X : Type*} [MetricSpace X] {t s R r : ℝ} {x : X}

/-- Integrating the damped derivative after replacing the time lag by y². -/
theorem square_time {F G : ℝ → ℝ} {C θ W h : ℝ} (p : 0 < h) (q : 0 ≤ θ)
    (d : ∀ s ∈ Icc 0 h, HasDerivAt F (G s) (t - s))
    (j : ∀ s ∈ Ioc 0 h, |G s + θ * F (t - s)| ≤ C / √s * W) :
    F t ≤ |F (t-h)| + 2*C*√h*W := by
  let f := fun y : ℝ => exp (-(θ*y^2)) * F (t-y^2)
  have k (y : ℝ) (hy : y ∈ Icc 0 (√h)) : y^2 ≤ h := by
    exact (pow_le_pow_left₀ hy.1 hy.2 2).trans_eq (sq_sqrt p.le)
  have e (y : ℝ) (hy : y ∈ Icc 0 (√h)) :
      HasDerivAt f (-2*y*exp (-(θ*y^2))*(G (y^2)+θ*F (t-y^2))) y := by
    have a := (hasDerivAt_id' y).pow 2
    have b := ((a.const_mul θ).neg.exp).mul
      ((d _ ⟨sq_nonneg _,k y hy⟩).comp y (a.const_sub t))
    convert b using 1 <;> try rfl
    norm_num
    ring
  obtain ⟨y,hy,l⟩ := exists_deriv_eq_slope f (sqrt_pos.mpr p)
    (fun z hz => (e z hz).continuousAt.continuousWithinAt)
    (fun z hz => (e z (Ioo_subset_Icc_self hz)).differentiableAt.differentiableWithinAt)
  have s := j (y^2) ⟨pow_pos hy.1 _,k y (Ioo_subset_Icc_self hy)⟩
  rw [sqrt_sq hy.1.le,div_mul_eq_mul_div,le_div_iff₀ hy.1] at s
  have E (z : ℝ) : exp (-(θ*z^2)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg q (sq_nonneg _)))
  have B : exp (-(θ*y^2)) * |G (y^2)+θ*F (t-y^2)| * y ≤ C*W :=
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) (E y)) hy.1.le).trans s
  have A := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (le_abs_self (G (y^2)+θ*F (t-y^2))) (exp_pos (-(θ*y^2))).le) hy.1.le
  have i : -deriv f y ≤ 2*C*W := by
    rw [(e _ (Ioo_subset_Icc_self hy)).deriv]
    linarith
  rw [l,sub_zero,← neg_div,div_le_iff₀ (sqrt_pos.mpr p)] at i
  have w : f (√h) ≤ |F (t-h)| := by
    refine le_trans (le_abs_self _) ?_
    unfold f
    rw [abs_mul,abs_of_pos (exp_pos _)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (E _)).trans_eq ?_
    rw [sq_sqrt p.le]
  have z : f 0 = F t := by simp [f]
  linarith

end
end LiYau
