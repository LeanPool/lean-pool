/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Airy.Aperture
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # Chart bounds for the aperture -/

@[expose] public section

namespace C19Airy

noncomputable section

open Ehrenfest UnitAddTorus

theorem sin_phase_error (x : ℝ) : |Real.sin x - x| ≤ |x| ^ 3 / 6 := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonpos (sub_nonpos.mpr (Real.sin_le hx))]
    linarith [Real.sin_ge_sub_cube hx]
  · have ha : 0 ≤ -x := by linarith
    have hl := Real.sin_ge_sub_cube ha
    have hu := Real.sin_le ha
    rw [Real.sin_neg] at hl hu
    rw [abs_of_nonpos hx.le, abs_of_nonneg (by linarith : 0 ≤ Real.sin x - x)]
    linarith

/-- The sine-coordinate smooth taper equals one throughout the inner band. -/
theorem chartGate_angle_plateau (radius edge θ : ℝ)
    (hgap : radius ^ 2 < edge ^ 2) (hr : radius ≤ 1) (hθ : |θ| ≤ radius) :
    chartGate radius edge (phase θ) = 1 := by
  have habs : |θ| ≤ 1 := hθ.trans hr
  have hq : θ ^ 2 ≤ 1 := by
    have h : |θ| ≤ |(1 : ℝ)| := by simpa using habs
    simpa using sq_le_sq.mpr h
  unfold phase
  rw [mul_comm Complex.I]
  apply chartGate_interior hgap
  · rw [Complex.exp_ofReal_mul_I_re]
    linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
  · rw [Complex.exp_ofReal_mul_I_im]
    exact sq_le_sq.mpr ((Real.abs_sin_le_abs (x := θ)).trans
      (hθ.trans (le_abs_self _)))

/-- On a fundamental cell a nonzero aperture lies in the inner angular
chart, with a cubic enlargement of its specified outer sine radius. -/
theorem chartGate_angle_support (radius edge θ : ℝ)
    (hgap : radius ^ 2 < edge ^ 2) (he : 0 ≤ edge) (hθ : |θ| ≤ Real.pi)
    (hg : chartGate radius edge (phase θ) ≠ 0) :
    |θ| < edge + 2 * edge ^ 3 := by
  have hgate := chartGate_band hgap hg
  have hc : 0 < Real.cos θ := by
    have h := hgate.1
    simpa [phase, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re] using h
  have hs : |Real.sin θ| < edge := by
    have hi := hgate.2
    have h : Real.sin θ ^ 2 < edge ^ 2 := by
      simpa [phase, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im] using hi
    simpa [abs_of_nonneg he] using sq_lt_sq.mp h
  have hsmall : |θ| ≤ Real.pi / 2 := by
    by_contra! h
    have hh := Real.cos_nonpos_of_pi_div_two_le_of_le h.le
      (hθ.trans (by linarith [Real.pi_pos]))
    rw [Real.cos_abs] at hh
    linarith
  have hJ := Real.mul_abs_le_abs_sin hsmall
  have hc' : |θ| ≤ Real.pi / 2 * edge := by
    have h : |θ| / (Real.pi / 2) ≤ edge := by
      rw [div_eq_inv_mul, inv_div]
      exact hJ.trans hs.le
    simpa only [mul_comm] using (div_le_iff₀ (by positivity : 0 < Real.pi / 2)).mp h
  have hcoarse : |θ| ≤ 2 * edge :=
    hc'.trans (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) he)
  have hcubic : |θ| ^ 3 ≤ (2 * edge) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hcoarse 3
  have htri := abs_sub_le θ (Real.sin θ) 0
  rw [sub_zero, sub_zero, abs_sub_comm θ (Real.sin θ)] at htri
  nlinarith only [htri, sin_phase_error θ, hcubic, hs, pow_nonneg he 3]

end
end C19Airy
