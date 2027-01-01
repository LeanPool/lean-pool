/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import LeanPool.LiYau.OU.Failure

/-! # Differentiating the Mehler integral on Gaussian L¹ -/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
namespace LiYau.OU
noncomputable section

/-- The derivative of the logarithmic kernel in its starting point. -/
def slope (t x y : ℝ) := a t * (y - a t*x) / v t
/-- The derivative of the kernel in its starting point. -/
def gradK (t x y : ℝ) := kernel t x y * slope t x y

theorem kernel_cont (t x : ℝ) : Continuous (kernel t x) := by
  unfold kernel logK
  fun_prop

theorem grad_cont (t x : ℝ) : Continuous (gradK t x) := by
  exact (kernel_cont t x).mul (show Continuous (slope t x) by unfold slope;fun_prop)

theorem kernel_deriv {t : ℝ} (h : 0 < t) (x y : ℝ) :
    HasDerivAt (fun z => kernel t z y) (gradK t x y) x := by
  have E : score t y x = slope t x y := by
    unfold score slope
    have := v_pos h
    field_simp
    unfold v
    ring
  have D := (space_deriv h y x).exp
  simp only [kernel,log_exp,E] at D
  simp_rw [symmetric t _ y h]
  unfold gradK
  rw [symmetric t x y h]
  exact D

theorem uniform {t : ℝ} (h : 0 < t) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |x| ≤ B → ∀ y, kernel t x y ≤ C ∧ |gradK t x y| ≤ C := by
  let M := exp (-log (v t)/2 + B^2/2)
  have m : 0 < M := exp_pos _
  have j := v_pos h
  refine ⟨max M (M*(|B|+1/v t)),le_trans m.le (le_max_left _ _),fun x hx y => ?_⟩
  let z := x - a t*y
  let r := z^2/(2*v t)
  have r₀ : 0 ≤ r := by unfold r; positivity
  have e : 1 ≤ exp r := one_le_exp_iff.mpr r₀
  have bound : kernel t x y * exp r ≤ M := by
    rw [symmetric t x y h]
    unfold kernel logK M
    rw [← exp_add,exp_le_exp]
    unfold r z
    linarith only [sq_le_sq.mpr (hx.trans (le_abs_self B))]
  have pos : 0 < kernel t x y := exp_pos _
  have k := (le_mul_of_one_le_right pos.le e).trans bound
  refine ⟨k.trans (le_max_left _ _),le_trans ?_ (le_max_right _ _)⟩
  have Z : |z| ≤ exp r := by
    apply le_trans _ (add_one_le_exp _)
    have V : v t ≤ 1 := sub_le_self _ (sq_nonneg _)
    have R : z^2/2 ≤ r := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    nlinarith [sq_abs z,sq_nonneg (|z|-1)]
  have S : slope t x y = x-z/v t := by
    unfold slope z
    field_simp
    unfold v
    ring
  rw [gradK,abs_mul,abs_of_pos pos,S,mul_add M]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_sub _ _) pos.le)
  rw [abs_div,abs_of_pos j,mul_add,← mul_div_assoc,← mul_div_assoc, mul_one]
  exact add_le_add (mul_le_mul k (hx.trans (le_abs_self _)) (abs_nonneg _) m.le)
    (div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left Z pos.le).trans bound) j.le)

theorem row_int {t : ℝ} (h : 0 < t) (x : ℝ) {f : ℝ → ℝ} (i : Integrable f γ) :
    Integrable (fun y => kernel t x y * f y) γ := by
  obtain ⟨C,_,w⟩ := uniform h |x|
  exact (i.norm.const_mul C).mono' ((kernel_cont t x).aestronglyMeasurable.mul
    i.aestronglyMeasurable) (ae_of_all _ fun y => by
      rw [norm_mul,Real.norm_eq_abs,abs_of_pos (show 0 < kernel t x y from exp_pos _)]
      exact mul_le_mul_of_nonneg_right (w x le_rfl y).1 (norm_nonneg _))

theorem differentiate {t : ℝ} (h : 0 < t) (x : ℝ) {f : ℝ → ℝ} (i : Integrable f γ) :
    Integrable (fun y => gradK t x y * f y) γ ∧
    HasDerivAt (P t f) (∫ y, gradK t x y * f y ∂γ) x := by
  obtain ⟨C,_,w⟩ := uniform h (|x|+1)
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun x y => kernel t x y * f y) (F':=fun x y => gradK t x y * f y)
    (bound:=fun y => C * ‖f y‖) (Metric.ball_mem_nhds x one_pos)
    (Eventually.of_forall fun z => (row_int h z i).aestronglyMeasurable) (row_int h x i)
    ((grad_cont t x).aestronglyMeasurable.mul i.aestronglyMeasurable) _
    (i.norm.const_mul C) (ae_of_all _ fun y z _ => (kernel_deriv h z y).mul_const (f y))
  filter_upwards with y z hz
  have l : |z| ≤ |x| + 1 := by
    rw [Metric.mem_ball,Real.dist_eq] at hz
    linarith [abs_sub_abs_le_abs_sub z x]
  rw [norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (w z l y).2 (norm_nonneg _)

end
end LiYau.OU
