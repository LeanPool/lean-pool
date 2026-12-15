/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187PassBMehler
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

/-! Scalar endpoint evolution and the compact-test integration by parts. -/

@[expose] public section

namespace C187.PassB.Mehler

open MeasureTheory

noncomputable section

private theorem axis_endpoint_hasDerivAt {ω t : ℝ}
    (hω : 0 < ω) (ht : 0 < t) (a b : ℝ) :
    HasDerivAt (axis ω t a) (-slope (scale ω t) (drift ω t * a - b) * axis ω t a b) b := by
  let s := scale ω t
  let d := drift ω t * a
  have hq : HasDerivAt (fun u : ℝ => d - u) (-1) b := by
    exact (hasDerivAt_id' b).const_sub d
  have h := (((hq.pow 2).neg.div_const (4 * s)).exp.div_const
    (Real.sqrt s)).div_const (2 * Real.sqrt Real.pi)
  convert h using 1
  · rfl
  · simp only [axis, slope, density, d, s, Pi.neg_apply, Pi.pow_apply]
    field_simp [ne_of_gt (scale_pos hω ht), ne_of_gt (Real.sqrt_pos.2 (scale_pos hω ht)),
      ne_of_gt (Real.sqrt_pos.2 Real.pi_pos)]
    ring

private theorem axis_endpoint_second_hasDerivAt {ω t : ℝ}
    (hω : 0 < ω) (ht : 0 < t) (a b : ℝ) :
    HasDerivAt (deriv (axis ω t a))
      (curvature (scale ω t) (drift ω t * a - b) * axis ω t a b) b := by
  have hd : deriv (axis ω t a) =
      fun u => -slope (scale ω t) (drift ω t * a - u) * axis ω t a u :=
    funext (fun u => (axis_endpoint_hasDerivAt hω ht a u).deriv)
  rw [hd]
  have hq : HasDerivAt (fun u : ℝ => drift ω t * a - u) (-1) b := by
    exact (hasDerivAt_id' b).const_sub (drift ω t * a)
  have hs := (hq.neg.div_const (2 * scale ω t)).neg
  convert hs.mul (axis_endpoint_hasDerivAt hω ht a b) using 1
  · rfl
  · simp only [curvature, slope, Pi.neg_apply]
    ring

/-- The scalar forward equation, with both derivatives in the literal endpoint. -/
theorem axis_forward {ω t : ℝ} (hω : 0 < ω) (ht : 0 < t) (a b : ℝ) :
    HasDerivAt (fun τ => axis ω τ a b)
      (deriv (deriv (axis ω t a)) b + ω * deriv (fun u => u * axis ω t a u) b) t := by
  have htime := axis_backward hω ht a b
  rw [(axis_space_second_hasDerivAt hω ht a b).deriv,
    (axis_space_hasDerivAt hω ht a b).deriv] at htime
  have hprod : HasDerivAt (fun u => u * axis ω t a u)
      (1 * axis ω t a b + b * (-slope (scale ω t) (drift ω t * a - b) * axis ω t a b)) b := by
    exact (hasDerivAt_id' b).fun_mul (axis_endpoint_hasDerivAt hω ht a b)
  rw [(axis_endpoint_second_hasDerivAt hω ht a b).deriv, hprod.deriv]
  convert htime using 1
  have hpow : drift ω t ^ 2 = Real.exp (-(2 * ω) * t) := by
    unfold drift
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hs : 2 * ω * scale ω t = 1 - drift ω t ^ 2 := by
    rw [hpow, scale]
    field_simp [hω.ne']
  have he : drift ω t ^ 2 = 1 - 2 * ω * scale ω t := by linarith
  rw [he]
  simp only [curvature, slope, one_mul]
  field_simp [ne_of_gt (scale_pos hω ht)]
  ring

private theorem integral_compact_test_mul_deriv
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ 1 g) :
    (∫ u, f u * deriv g u) = - ∫ u, deriv f u * g u := by
  apply integral_mul_deriv_eq_deriv_mul_of_integrable (u := f) (v := g)
  · exact fun u _ => ((hf.differentiable (by norm_num)) u).hasDerivAt
  · exact fun u _ => ((hg.differentiable (by norm_num)) u).hasDerivAt
  · exact (hf.continuous.mul (hg.continuous_deriv le_rfl)).integrable_of_hasCompactSupport
      (hfc.mul_right)
  · exact ((hf.continuous_deriv le_rfl).mul hg.continuous).integrable_of_hasCompactSupport
      (hfc.deriv.mul_right)
  · exact (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport (hfc.mul_right)

/-- On a compact smooth scalar test the exact forward derivative is the backward
oscillator generator on the test. -/
theorem integral_axis_time_deriv_eq_test_generator {ω t : ℝ}
    (hω : 0 < ω) (ht : 0 < t) (a : ℝ)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    (∫ b, deriv (fun τ => axis ω τ a b) t * φ b) =
      ∫ b, axis ω t a b * (deriv (deriv φ) b - ω * b * deriv φ b) := by
  let k := axis ω t a
  have hk : ContDiff ℝ 2 k := by unfold k axis density; fun_prop
  have hk1 : ContDiff ℝ 1 k := hk.of_le (by norm_num)
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hφ' : ContDiff ℝ 1 (deriv φ) := hφ.deriv'
  have hk' : ContDiff ℝ 1 (deriv k) := hk.deriv'
  have hx : ContDiff ℝ 1 (fun u => u * k u) := contDiff_id.mul hk1
  have hIBP₁ := integral_compact_test_mul_deriv hφ1 hφc hk'
  have hIBP₂ := integral_compact_test_mul_deriv hφ' hφc.deriv hk1
  have hIBP₃ := integral_compact_test_mul_deriv hφ1 hφc hx
  have hI₁ : Integrable (fun b => φ b * deriv (deriv k) b) :=
    (hφ.continuous.mul (hk'.continuous_deriv le_rfl)).integrable_of_hasCompactSupport
      hφc.mul_right
  have hI₂ : Integrable (fun b => φ b * deriv (fun u => u * k u) b) :=
    (hφ.continuous.mul (hx.continuous_deriv le_rfl)).integrable_of_hasCompactSupport
      hφc.mul_right
  have hI₃ : Integrable (fun b => deriv (deriv φ) b * k b) :=
    ((hφ'.continuous_deriv le_rfl).mul hk.continuous).integrable_of_hasCompactSupport
      hφc.deriv.deriv.mul_right
  have hI₄ : Integrable (fun b => deriv φ b * (b * k b)) :=
    (hφ'.continuous.mul hx.continuous).integrable_of_hasCompactSupport hφc.deriv.mul_right
  calc
    _ = ∫ b, φ b * deriv (deriv k) b + ω * (φ b * deriv (fun u => u * k u) b) := by
      apply integral_congr_ae
      apply ae_of_all
      intro b
      change deriv (fun τ => axis ω τ a b) t * φ b =
        φ b * deriv (deriv k) b + ω * (φ b * deriv (fun u => u * k u) b)
      rw [(axis_forward hω ht a b).deriv]
      change (deriv (deriv k) b + ω * deriv (fun u => u * k u) b) * φ b = _
      ring
    _ = (∫ b, φ b * deriv (deriv k) b) + ω * ∫ b, φ b * deriv (fun u => u * k u) b := by
      rw [integral_add hI₁ (hI₂.const_mul ω), integral_const_mul]
    _ = (∫ b, deriv (deriv φ) b * k b) - ω * ∫ b, deriv φ b * (b * k b) := by
      rw [hIBP₁, hIBP₂, hIBP₃]
      ring
    _ = ∫ b, deriv (deriv φ) b * k b - ω * (deriv φ b * (b * k b)) := by
      rw [integral_sub hI₃ (hI₄.const_mul ω), integral_const_mul]
    _ = _ := by
      apply integral_congr_ae
      apply ae_of_all
      intro b
      change _ = k b * (deriv (deriv φ) b - ω * b * deriv φ b)
      ring

end
end C187.PassB.Mehler
