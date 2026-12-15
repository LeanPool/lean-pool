/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.UniformAffineJ
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Interval substitution for the finite low-threshold excess in the epsilon coordinate. -/

@[expose] public section


noncomputable section
open MeasureTheory Set
open scoped Interval

namespace C149.DRE26EpsilonLayer

/-- The finite low-threshold excess in the source's literal epsilon coordinate.
The names `m` and `M` denote the actual helper spectral extrema when this
scalar theorem is used in the physical DRE26 result. -/
theorem literal_epsilon_J
    (c m M : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (hm : 0 < m) (hmM : m ≤ M) :
    let r := (M-m)/(M+m)
    let b := (1-c^2)/(1-c^2*r^2)
    let qbar := fun eps : ℝ => r+4*eps/(M+m)
    (∫ eps in Ioo 0 (m/2),
      (((1-c^2)/(1-c^2*(qbar eps)^2))-b)/eps) =
      b * (-(1/2 : ℝ)*Real.log b +
        c*r*(Real.artanh c - Real.artanh (c*r))) := by
  dsimp only
  let r : ℝ := (M-m)/(M+m)
  let b : ℝ := (1-c^2)/(1-c^2*r^2)
  let d : ℝ := 4/(M+m)
  let qbar : ℝ → ℝ := fun eps => r+4*eps/(M+m)
  have hsum : 0 < M+m := by linarith
  have hd : 0 < d := by dsimp [d]; positivity
  have hqbar_form (eps : ℝ) : qbar eps = r+d*eps := by
    dsimp [qbar, d]
    ring
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := by dsimp [r]; apply (div_lt_one hsum).2; linarith
  have hendpoint : qbar (m/2) = 1 := by
    dsimp [qbar, d, r]
    field_simp
    ring
  have hq0 : qbar 0 = r := by simp [qbar]
  have hpoint (eps : ℝ) (heps : 0 < eps) (hepsm : eps < m/2) :
      (((1-c^2)/(1-c^2*(qbar eps)^2))-b)/eps =
        (b*c^2*(qbar eps+r)/(1-c^2*(qbar eps)^2))*d := by
    have hq0' : 0 ≤ qbar eps := by
      rw [hqbar_form]
      exact add_nonneg hr0 (mul_nonneg hd.le heps.le)
    have hq1 : qbar eps ≤ 1 := by
      rw [← hendpoint]
      simp only [hqbar_form]
      nlinarith [mul_lt_mul_of_pos_left hepsm hd]
    have hDr : 1-c^2*r^2 ≠ 0 :=
      (C149.UniformAffineJ.denominator_pos c r hc hc1 hr0 hr1.le).ne'
    have hDq : 1-c^2*(qbar eps)^2 ≠ 0 :=
      (C149.UniformAffineJ.denominator_pos c (qbar eps) hc hc1 hq0' hq1).ne'
    dsimp [b]
    field_simp [heps.ne', hDr, hDq]
    rw [hqbar_form]
    ring
  have hcont : ContinuousOn (fun q : ℝ => b*c^2*(q+r)/(1-c^2*q^2))
      (qbar '' [[(0:ℝ),m/2]]) := by
    rintro q ⟨eps, heps, rfl⟩
    have heps' : eps ∈ Icc 0 (m/2) := by
      simpa only [uIcc_of_le (by linarith : (0:ℝ) ≤ m/2)] using heps
    have hq0' : 0 ≤ qbar eps := by
      rw [hqbar_form]
      exact add_nonneg hr0 (mul_nonneg hd.le heps'.1)
    have hq1 : qbar eps ≤ 1 := by
      rw [← hendpoint]
      simp only [hqbar_form]
      nlinarith [mul_le_mul_of_nonneg_left heps'.2 hd.le]
    have hDq : 1-c^2*(qbar eps)^2 ≠ 0 :=
      (C149.UniformAffineJ.denominator_pos c (qbar eps) hc hc1 hq0' hq1).ne'
    exact (by fun_prop (disch := exact hDq) : ContinuousAt
      (fun q : ℝ => b*c^2*(q+r)/(1-c^2*q^2)) (qbar eps)).continuousWithinAt
  have hderiv (eps : ℝ) (heps : eps ∈ uIcc 0 (m/2)) :
      HasDerivAt qbar d eps := by
    have hfun : qbar = fun eps => r+d*eps := funext hqbar_form
    rw [hfun]
    simpa using ((hasDerivAt_id eps).const_mul d).const_add r
  have hsubst := intervalIntegral.integral_comp_mul_deriv' hderiv
    (continuousOn_const) hcont
  have hset : (∫ eps in Ioo 0 (m/2),
      (((1-c^2)/(1-c^2*(qbar eps)^2))-b)/eps) =
      ∫ eps in 0..m/2, (b*c^2*(qbar eps+r)/(1-c^2*(qbar eps)^2))*d := by
    rw [intervalIntegral.integral_of_le (by linarith : (0:ℝ) ≤ m/2),
      integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro eps heps
    exact hpoint eps heps.1 heps.2
  change (∫ eps in Ioo (0:ℝ) (m/2),
      (((1-c^2)/(1-c^2*(qbar eps)^2))-b)/eps) =
      b * (-(1/2 : ℝ)*Real.log b +
        c*r*(Real.artanh c - Real.artanh (c*r)))
  rw [hset]
  simp only [Function.comp_apply] at hsubst
  rw [hsubst, hq0, hendpoint]
  exact C149.UniformAffineJ.source_J_integral c r hc hc1 hr0 hr1


end C149.DRE26EpsilonLayer
