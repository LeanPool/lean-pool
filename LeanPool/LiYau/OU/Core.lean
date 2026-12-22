/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.OU.Semigroup
public import LeanPool.LiYau.OU.Derivative

/-! # Gradient commutation on compactly supported C¹ functions -/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal
namespace LiYau.OU
noncomputable section

theorem core {t : ℝ} (h : 0 < t) (x : ℝ) {f : ℝ → ℝ}
    (c : ContDiff ℝ 1 f) (k : HasCompactSupport f) :
    deriv (P t f) x = a t * P t (deriv f) x := by
  have d := c.continuous_deriv le_rfl
  obtain ⟨B,b⟩ := k.deriv.exists_bound_of_continuous d
  obtain ⟨M,m⟩ := k.exists_bound_of_continuous c.continuous
  let μ := gaussianReal 0 (variance t)
  let F := fun r y => f (a t*r+y)
  let D := fun r y => a t * deriv f (a t*r+y)
  have I : Integrable (F x) μ :=
    (integrable_const M).mono' (by unfold F;fun_prop) (ae_of_all _ fun y => m _)
  have J : HasDerivAt (fun r => ∫ y, F r y ∂μ) (∫ y, D x y ∂μ) x := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=D)
      (bound:=fun _ => a t*B) univ_mem ?_ I ?_ ?_ (integrable_const _) ?_).2
    · exact Eventually.of_forall fun r =>
        (show Continuous (F r) by unfold F; fun_prop).aestronglyMeasurable
    · exact (show Continuous (D x) by unfold D;fun_prop).aestronglyMeasurable
    · filter_upwards with y r _
      rw [show D r y = _ from rfl, norm_mul,Real.norm_eq_abs,abs_of_pos (a_pos _)]
      exact mul_le_mul_of_nonneg_left (b _) (a_pos _).le
    · filter_upwards with y r _
      have H := ((c.differentiable one_ne_zero (a t*r+y)).hasDerivAt).comp r
        (((hasDerivAt_id' r).const_mul (a t)).add_const y)
      simpa only [D,F,mul_one,one_mul,mul_comm,Function.comp_def] using H
  rw [show P t f = _ from funext (fun z => translate h z c.continuous.measurable),
    translate h x d.measurable,
    ← integral_const_mul]
  exact J.deriv

theorem jensen {t : ℝ} (h : 0 < t) (x : ℝ) {f : ℝ → ℝ} (m : MemLp f 2 γ) :
    (P t f x)^2 ≤ P t (fun y => (f y)^2) x := by
  let B := P t f x
  have I := row_int h x m.integrable_sq
  have J := (row_int h x (m.integrable (by norm_num))).const_mul (2*B)
  have L : Integrable (kernel t x) γ := by simpa using row_int h x (integrable_const (1:ℝ))
  have D := L.mul_const (B^2)
  have H : 0 ≤ ∫ y, kernel t x y * (f y)^2 - 2*B * (kernel t x y * f y) +
      kernel t x y * B^2 ∂γ := by
    apply integral_nonneg
    intro y
    simp only [Pi.zero_apply]
    linarith only [mul_nonneg (show 0 ≤ kernel t x y from (exp_pos _).le) (sq_nonneg (f y-B))]
  rw [integral_add (I.sub' J) D,integral_sub I J,integral_const_mul,integral_mul_const,mass h] at H
  unfold B at H
  unfold P at H ⊢
  linarith
end
end LiYau.OU
