/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.OU.Mehler
public import LeanPool.LiYau.Form.UniformLY

/-! # Gaussian volume ratios are unbounded at each fixed radius -/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set Filter Topology Metric
open scoped ENNReal
namespace LiYau.OU
noncomputable section

theorem real_ball (m x r : ℝ) :
    (gaussianReal m 1).real (ball x r) = ∫ y in ball x r, gaussianPDFReal m 1 y := by
  rw [Measure.real_def,gaussianReal_apply_eq_integral _ one_ne_zero,ENNReal.toReal_ofReal]
  exact integral_nonneg (gaussianPDFReal_nonneg _ _)

theorem volume_ratio {r : ℝ} (h : 0 < r) (C : ℝ) :
    ∃ x : ℝ, ENNReal.ofReal C * γ (ball x r) < γ (ball x (2*r)) := by
  let x := 2*r + |C|/r
  have P : 0 < γ.real (ball x r) := by
    refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
    intro e
    have H := gaussianReal_absolutelyContinuous' 0 (one_ne_zero) e
    rw [Real.volume_ball] at H
    exact (ENNReal.ofReal_pos.mpr (by positivity : 0 < 2*r)).ne' H
  have A : (|C|+1)*γ.real (ball x r) ≤ (gaussianReal r 1).real (ball x r) := by
    unfold γ
    rw [real_ball,real_ball,← integral_const_mul]
    apply setIntegral_mono_on (((integrable_gaussianPDFReal 0 1).const_mul _).integrableOn)
      (integrable_gaussianPDFReal r 1).integrableOn measurableSet_ball
    intro y hy
    have Y : |C| ≤ r*y-r^2/2 := by
      rw [mem_ball,Real.dist_eq,abs_lt] at hy
      have W := mul_le_mul_of_nonneg_left hy.1.le h.le
      unfold x at W
      linarith [sq_nonneg r,mul_div_cancel₀ |C| h.ne']
    have E : gaussianPDFReal r 1 y = exp (r*y-r^2/2) * gaussianPDFReal 0 1 y := by
      simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
      rw [mul_left_comm,← exp_add]
      congr 2
      ring
    rw [E]
    exact mul_le_mul_of_nonneg_right ((add_le_add_left Y 1).trans (add_one_le_exp _))
      (gaussianPDFReal_nonneg _ _ _)
  have D : (gaussianReal r 1).real (ball x r) ≤ γ.real (ball x (2*r)) := by
    have W := gaussianReal_map_add_const (μ:=0) (v:=1) r
    rw [zero_add] at W
    rw [← W,Measure.real_def,Measure.map_apply (by fun_prop) measurableSet_ball]
    apply measureReal_mono (μ:=γ)
    intro y hy
    change y+r ∈ ball x r at hy
    rw [mem_ball,Real.dist_eq,abs_lt] at hy ⊢
    constructor <;> linarith
  refine ⟨x,?_⟩
  apply (ENNReal.toReal_lt_toReal (by finiteness) (measure_ne_top _ _)).mp
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal']
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (by
    rcases le_total C 0 with j|j
    · rw [max_eq_right j];positivity
    rw [max_eq_left j];linarith [le_abs_self C]) P) (A.trans D)

theorem no_doubling {R : ℝ} (h : 0 < R) (C : ℝ) :
    ¬ FormData.IsDirichlet.VolumeBound γ R C := by
  obtain ⟨x,b⟩ := volume_ratio h C
  exact fun H => (not_le_of_gt b) (H x R h le_rfl)
end
end LiYau.OU
