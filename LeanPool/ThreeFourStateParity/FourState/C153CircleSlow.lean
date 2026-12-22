/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.ThreeFourStateParity.FourState.C153NegativeParity

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
/-! # The actual slow circle factor with its continuous parametrized root -/

@[expose] public section

noncomputable section
open scoped lp NNReal Topology
open Filter

namespace C153.SharpWitness

open IntegerSmoothing FastSmoothing SlowParity FastDefect

/-- A counterclockwise lap is θ between −π/2 and π/2. Its square root
moves continuously from −i to i, without selecting a discontinuous
principal root on the closed lap. -/
def slowAngles : Set ℝ := Set.Icc (-(Real.pi / 2)) (Real.pi / 2)

/-- The Fourier point obtained by squaring the continuously chosen slow root. -/
def slowZ (θ : ℝ) : ℂ := Complex.exp (2 * (θ : ℂ) * Complex.I)

/-- The chosen slow unit-circle square root on the half-angle circuit. -/
def slowW (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

/-- The ratio between the complementary and leading slow observation amplitudes. -/
def slowRatio (θ : ℝ) : ℝ := (1 - Real.cos θ) / (1 + Real.cos θ)

/-- The normalized slow observation factor after removing the leading exponential. -/
def slowH (θ : ℝ) : ℂ :=
  1 + (slowRatio θ : ℂ) * Complex.exp (-2 * (Real.pi : ℂ) * slowW θ)

@[simp] theorem slowZ_norm (θ : ℝ) : ‖slowZ θ‖ = 1 := by
  unfold slowZ
  rw [show 2 * (θ : ℂ) = ((2 * θ : ℝ) : ℂ) by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

@[simp] theorem slowW_square (θ : ℝ) : slowW θ ^ 2 = slowZ θ := by
  rw [slowW, slowZ, pow_two, ← Complex.exp_add]
  congr 1
  ring

theorem slowZ_surj {z : ℂ} (hz : ‖z‖ = 1) : ∃ θ ∈ slowAngles, slowZ θ = z := by
  refine ⟨Complex.arg z / 2, ⟨?_, ?_⟩, ?_⟩
  · linarith [Complex.neg_pi_lt_arg z]
  · linarith [Complex.arg_le_pi z]
  · unfold slowZ
    have he : 2 * ((Complex.arg z / 2 : ℝ) : ℂ) = (Complex.arg z : ℂ) := by
      push_cast
      ring
    rw [he]
    simpa only [hz, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I z

@[simp] theorem slowW_left : slowW (- (Real.pi / 2)) = -Complex.I := by
  rw [slowW, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat, ← neg_div]
  exact Complex.exp_neg_pi_div_two_mul_I

@[simp] theorem slowW_right : slowW (Real.pi / 2) = Complex.I := by
  rw [slowW, Complex.ofReal_div, Complex.ofReal_ofNat]
  exact Complex.exp_pi_div_two_mul_I

@[simp] theorem slowZ_left : slowZ (- (Real.pi / 2)) = -1 := by
  rw [← slowW_square, slowW_left, neg_sq, Complex.I_sq]

@[simp] theorem slowZ_right : slowZ (Real.pi / 2) = -1 := by
  rw [← slowW_square, slowW_right, Complex.I_sq]

private theorem exp_neg_two_pi_I : Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I)) = 1 := by
  rw [Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]

@[simp] theorem slowH_left : slowH (- (Real.pi / 2)) = 2 := by
  rw [slowH, slowW_left, slowRatio, Real.cos_neg, Real.cos_pi_div_two]
  have he : -2 * (Real.pi : ℂ) * -Complex.I = 2 * (Real.pi : ℂ) * Complex.I := by ring
  rw [he, Complex.exp_two_pi_mul_I]
  norm_num

@[simp] theorem slowH_right : slowH (Real.pi / 2) = 2 := by
  rw [slowH, slowW_right, slowRatio, Real.cos_pi_div_two]
  have he : -2 * (Real.pi : ℂ) * Complex.I = -(2 * (Real.pi : ℂ) * Complex.I) := by ring
  rw [he, exp_neg_two_pi_I]
  norm_num

@[simp] theorem slowW_re (θ : ℝ) : (slowW θ).re = Real.cos θ := by
  rw [slowW, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]

@[simp] theorem slowW_im (θ : ℝ) : (slowW θ).im = Real.sin θ := by
  rw [slowW, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add]

theorem slowH_re_pos {θ : ℝ} (hθ : θ ∈ slowAngles) : 0 < (slowH θ).re := by
  by_cases hl : θ = -(Real.pi / 2)
  · rw [hl, slowH_left]
    norm_num
  by_cases hu : θ = Real.pi / 2
  · rw [hu, slowH_right]
    norm_num
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo
    ⟨lt_of_le_of_ne hθ.1 (fun h ↦ hl h.symm), lt_of_le_of_ne hθ.2 hu⟩
  have hratio₀ : 0 ≤ slowRatio θ :=
    div_nonneg (sub_nonneg.mpr (Real.cos_le_one θ)) (by linarith)
  have hratio₁ : slowRatio θ < 1 :=
    (div_lt_one (by linarith : 0 < 1 + Real.cos θ)).mpr (by linarith)
  let x := (slowRatio θ : ℂ) * Complex.exp (-2 * (Real.pi : ℂ) * slowW θ)
  have hE : ‖Complex.exp (-2 * (Real.pi : ℂ) * slowW θ)‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    have he : (-2 : ℂ) * (Real.pi : ℂ) = ((-2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, slowW_re]
    nlinarith [mul_pos Real.pi_pos hc]
  have hn : ‖x‖ < 1 := by
    dsimp [x]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hratio₀]
    exact (mul_le_of_le_one_right hratio₀ hE).trans_lt hratio₁
  have hr := (Complex.abs_re_le_norm x).trans_lt hn
  change 0 < (1 + x).re
  rw [Complex.add_re, Complex.one_re]
  linarith [(abs_lt.mp hr).1]

private theorem slow_observation_cos (θ : ℝ) :
    (1 + slowZ θ) / (2 * slowW θ) = (Real.cos θ : ℂ) := by
  have hw : slowW θ ≠ 0 := Complex.exp_ne_zero _
  have hi : (slowW θ)⁻¹ = Complex.exp (-(θ : ℂ) * Complex.I) := by
    rw [neg_mul, Complex.exp_neg]
    rfl
  have he : slowW θ + (slowW θ)⁻¹ = 2 * (Real.cos θ : ℂ) := by
    rw [hi, slowW, Complex.ofReal_cos, Complex.cos]
    ring
  rw [← slowW_square, show (Real.cos θ : ℂ) = (slowW θ + (slowW θ)⁻¹) / 2 by rw [he]; ring]
  field_simp [hw]
  ring

/-- Actual slow factor in D.4 with the endpoint-safe parametrization. -/
theorem slow_timeOne_factored {θ : ℝ} (hθ : θ ∈ slowAngles) :
    massFourier (slowZ θ) (slowZ_norm θ) (slowLaw 1) =
      (((Real.exp (-Real.pi) * (1 + Real.cos θ) / 2 : ℝ) : ℂ)) *
        Complex.exp ((Real.pi : ℂ) * slowW θ) * slowH θ := by
  have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc hθ
  have hsum : (1 + (Real.cos θ : ℂ)) ≠ 0 := by
    intro hz
    have h := congrArg Complex.re hz
    simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re] at h
    linarith
  have h := slowLaw_physical_spectra 1 (slowZ_norm θ) (Complex.exp_ne_zero _)
    (slowW_square θ)
  change massFourier (slowZ θ) (slowZ_norm θ) (slowLaw 1) =
      (1 + slowEta (slowZ θ) (slowW θ)) *
        Complex.exp (((1 : ℝ≥0) : ℝ) * slowLead (slowW θ)) -
      slowEta (slowZ θ) (slowW θ) * Complex.exp (((1 : ℝ≥0) : ℝ) *
        (slowLead (slowW θ) - 2 * (Real.pi : ℂ) * slowW θ)) at h
  rw [h, slowEta, slow_observation_cos]
  simp only [NNReal.coe_one, Complex.ofReal_one, one_mul]
  have hL : slowLead (slowW θ) = (-(Real.pi : ℂ)) + (Real.pi : ℂ) * slowW θ := by
    rw [slowLead]
    ring
  have hM : slowLead (slowW θ) - 2 * (Real.pi : ℂ) * slowW θ =
      (-(Real.pi : ℂ)) + (Real.pi : ℂ) * slowW θ + -2 * (Real.pi : ℂ) * slowW θ := by
    rw [hL]
    ring
  rw [hM, hL, slowH, slowRatio]
  simp only [Complex.exp_add, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_one,
      Complex.ofReal_ofNat, Complex.ofReal_exp]
  field_simp [hsum]
  ring

theorem slow_timeOne_nonzero {z : ℂ} (hz : ‖z‖ = 1) :
    massFourier z hz (slowLaw 1) ≠ 0 := by
  obtain ⟨θ, hθ, he⟩ := slowZ_surj hz
  subst z
  rw [slow_timeOne_factored hθ]
  have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc hθ
  have hp : 0 < Real.exp (-Real.pi) * (1 + Real.cos θ) / 2 := by positivity
  refine mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne') (Complex.exp_ne_zero _)) ?_
  intro hz
  have h := slowH_re_pos hθ
  rw [hz, Complex.zero_re] at h
  exact lt_irrefl _ h

theorem slowW_continuous : Continuous slowW := by unfold slowW; fun_prop

theorem slowZ_continuous : Continuous slowZ := by unfold slowZ; fun_prop

theorem slowH_continuousOn : ContinuousOn slowH slowAngles := by
  have hc : ContinuousOn Real.cos slowAngles := Real.continuous_cos.continuousOn
  have hr : ContinuousOn slowRatio slowAngles :=
    (continuousOn_const.sub hc).div (continuousOn_const.add hc)
      (fun θ hθ ↦ by linarith [Real.cos_nonneg_of_mem_Icc (show θ ∈ slowAngles from hθ)])
  have h : Continuous (fun θ : ℝ ↦ Complex.exp (-2 * (Real.pi : ℂ) * slowW θ)) := by
    have h₁ := slowW_continuous
    fun_prop
  exact continuousOn_const.add ((Complex.continuous_ofReal.comp_continuousOn hr).mul h.continuousOn)

end C153.SharpWitness
