/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.HalflineCapacityBounds.C112MetaplecticGaussian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Supporting results for the continuum fermionic backflow model. -/

@[expose] public section

noncomputable section
open Complex

namespace C112.Hermite

private lemma cos_two_thirds : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  ring

private lemma sin_two_thirds : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]

private lemma scale_quotient : (3 : ℝ) / Real.sqrt 3 = Real.sqrt 3 := by
  have h : (0 : ℝ) < Real.sqrt 3 := by positivity
  apply (div_eq_iff h.ne').mpr
  rw [← pow_two, Real.sq_sqrt (by norm_num)]

theorem phase_forward_exp : phase 1 = Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I / 3)) := by
  have h : -(2 * (Real.pi : ℂ) * Complex.I / 3) = ((-(2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h]
  apply Complex.ext
  · norm_num [phase, chirp, Complex.div_re, Complex.mul_re, Complex.exp_re,
      Real.cos_neg, cos_two_thirds]
  · norm_num [phase, chirp, Complex.div_im, Complex.mul_im, Complex.exp_im,
      Real.sin_neg, sin_two_thirds]
    ring

theorem phase_backward_exp : phase (-1) = Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3) := by
  have h : 2 * (Real.pi : ℂ) * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h]
  apply Complex.ext
  · norm_num [phase, chirp, Complex.div_re, Complex.mul_re, Complex.exp_re, cos_two_thirds]
  · norm_num [phase, chirp, Complex.div_im, Complex.mul_im, Complex.exp_im, sin_two_thirds]
    calc
      _ = 3 / Real.sqrt 3 := by ring
      _ = _ := scale_quotient


end C112.Hermite
