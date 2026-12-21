/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Saddles.LogLift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The free factor's circle through a positive real tip and its logarithmic decrease. -/

@[expose] public section

open MeasureTheory Set

namespace KPZDirectedLandscape.KPZFixedPoint

/-- The free contour starts on the right, with its leftmost point at angle zero. -/
noncomputable def saddlesFreeCircle (l θ : ℝ) : ℂ :=
  1 - ((1 - l : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

/-- Velocity of the free contour. -/
noncomputable def saddlesFreeVelocity (l θ : ℝ) : ℂ :=
  (saddlesFreeCircle l θ - 1) * Complex.I

theorem saddles_freeCircle_velocity_norm (l θ : ℝ) (hl : l < 1) :
    ‖saddlesFreeVelocity l θ‖ = 1 - l := by
  rw [saddlesFreeVelocity, saddlesFreeCircle, sub_sub_cancel_left, norm_mul, norm_neg,
    norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr hl), Complex.norm_exp]
  simp [Complex.mul_re]

theorem saddles_freeCircle_minus_norm (l θ : ℝ) (hl : l < 1) :
    ‖1 - saddlesFreeCircle l θ‖ = 1 - l := by
  rw [saddlesFreeCircle, sub_sub_cancel, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr hl), Complex.norm_exp]
  simp [Complex.mul_re]

theorem saddles_freeCircle_re (l θ : ℝ) :
    (saddlesFreeCircle l θ).re = l + (1 - l) * (1 - Real.cos θ) := by
  simp only [saddlesFreeCircle, Complex.sub_re, Complex.one_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_re,
    Complex.I_re, Complex.I_im, mul_zero, Complex.mul_im, mul_one, add_zero, Real.exp_zero,
    one_mul]
  ring

theorem saddles_freeCircle_plus_norm_sq (l θ : ℝ) :
    ‖1 + saddlesFreeCircle l θ‖ ^ 2 =
      (1 + l) ^ 2 + 4 * ((saddlesFreeCircle l θ).re - l) := by
  rw [saddles_freeCircle_re, Complex.sq_norm, Complex.normSq_apply]
  simp only [saddlesFreeCircle, Complex.add_re, Complex.add_im, Complex.one_re,
    Complex.one_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, zero_add,
    add_zero, Complex.exp_re, Complex.exp_im, Complex.I_re, Complex.I_im, mul_one,
    Real.exp_zero, one_mul]
  nlinarith only [congrArg (fun x : ℝ => (1 - l) ^ 2 * x) (Real.sin_sq_add_cos_sq θ)]

theorem saddles_freeCircle_gaussian (l θ : ℝ) (hl : l ≤ 1 / 2) (hθ : |θ| ≤ Real.pi) :
    θ ^ 2 / Real.pi ^ 2 ≤ (saddlesFreeCircle l θ).re - l := by
  rw [saddles_freeCircle_re, add_sub_cancel_left]
  have hcos := Real.cos_le_one_sub_mul_cos_sq hθ
  have hn : 0 ≤ θ ^ 2 / Real.pi ^ 2 := by positivity
  have hq : 2 * (θ ^ 2 / Real.pi ^ 2) ≤ 1 - Real.cos θ := by
    calc
      _ = 2 / Real.pi ^ 2 * θ ^ 2 := by ring
      _ ≤ _ := by linarith only [hcos]
  calc
    _ ≤ (1 - l) * (2 * (θ ^ 2 / Real.pi ^ 2)) := by
      nlinarith only [mul_nonneg hn (show 0 ≤ 1 - 2 * l by linarith)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hq (by linarith)

theorem saddles_freeCircle_avoids (l θ : ℝ) (hl : 0 < l) (hsmall : l ≤ 1 / 2) :
    1 + saddlesFreeCircle l θ ≠ 0 ∧ 1 - saddlesFreeCircle l θ ≠ 0 := by
  constructor
  · have hre := saddles_freeCircle_re l θ
    intro he
    have hc : 0 ≤ (1 - l) * (1 - Real.cos θ) :=
      mul_nonneg (by linarith) (sub_nonneg.mpr (Real.cos_le_one _))
    have hj := congrArg Complex.re he
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hj
    linarith only [hre, hc, hl, hj]
  · have hnorm := saddles_freeCircle_minus_norm l θ (by linarith)
    intro he
    rw [he, norm_zero] at hnorm
    linarith

/-- The logarithm of the plus factor, measured from its value at the tip. -/
theorem saddles_freeCircle_log (l θ : ℝ) (hl : 0 < l) (hsmall : l ≤ 1 / 2) :
    Real.log ‖1 + saddlesFreeCircle l θ‖ - Real.log (1 + l) ≤
      2 * (1 - l) * ((saddlesFreeCircle l θ).re - l) := by
  let q := (saddlesFreeCircle l θ).re - l
  have hq : 0 ≤ q := by
    dsimp [q]
    rw [saddles_freeCircle_re, add_sub_cancel_left]
    exact mul_nonneg (by linarith) (sub_nonneg.mpr (Real.cos_le_one _))
  have hs : 0 < (1 + l) ^ 2 := by positivity
  have hp := (saddles_freeCircle_avoids l θ hl hsmall).1
  have he : 2 * (Real.log ‖1 + saddlesFreeCircle l θ‖ - Real.log (1 + l)) =
      Real.log (1 + 4 * q / (1 + l) ^ 2) := by
    rw [show (1 : ℝ) + 4 * q / (1 + l) ^ 2 =
      (1 + l) ^ 2 / (1 + l) ^ 2 + 4 * q / (1 + l) ^ 2 by rw [div_self hs.ne'],
      ← add_div, ← saddles_freeCircle_plus_norm_sq l θ, Real.log_div
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hp)) hs.ne', Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hb : (1 / (1 + l) ^ 2 : ℝ) ≤ 1 - l := by
    rw [div_le_iff₀ hs]
    nlinarith only [mul_nonneg hl.le (show 0 ≤ 1 - l - l ^ 2 by
      nlinarith only [hsmall, hl, mul_nonneg hl.le (sub_nonneg.mpr hsmall)])]
  have hlog := Real.log_le_sub_one_of_pos
    (show 0 < 1 + 4 * q / (1 + l) ^ 2 by positivity)
  have hprod := mul_le_mul_of_nonneg_left hb (show 0 ≤ 4 * q by positivity)
  rw [← mul_div_assoc, mul_one] at hprod
  change _ ≤ 2 * (1 - l) * q
  nlinarith only [he, hlog, hprod]

/-- The normalized scaled entry can be computed on the free circle at any mesh tip. -/
theorem saddles_scaled_entry_freeCircle (ε r : TASEP.Positive) (n : ℕ+) (y p : ℤ)
    (l : ℝ) (hl : 0 < l) (hl' : l < 1) :
    (scaledDiscreteAiry false ε r n y p : ℂ) =
      -(Real.sqrt ε.val : ℂ)⁻¹ *
        (∫ t in -Real.pi..Real.pi,
          deformWeight false ε r n y p (saddlesFreeCircle l t) *
            saddlesFreeVelocity l t) / (2 * Real.pi * Complex.I) := by
  let g (t : ℝ) : ℂ := (Real.log (1 - l) : ℝ) + ((t + Real.pi : ℝ) : ℂ) * Complex.I
  have hg (t : ℝ) : HasDerivAt g Complex.I t := by
    have h := (Complex.ofRealCLM.hasDerivAt (x := t)).add_const (Real.pi : ℂ)
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul, Complex.ofReal_add, g]
      using (h.mul_const Complex.I).const_add ((Real.log (1 - l) : ℝ) : ℂ)
  have hleft (t : ℝ) : (g t).re < 0 := by
    simpa [g, Complex.mul_re] using Real.log_neg (show 0 < 1 - l by linarith)
      (show 1 - l < 1 by linarith)
  have hend : g Real.pi = g (-Real.pi) + 2 * Real.pi * Complex.I := by
    simp only [g, Complex.ofReal_add, Complex.ofReal_neg]
    ring
  have hmap (t : ℝ) :
      Complex.exp (g t) = saddlesFreeCircle l t - 1 := by
    dsimp only [g]
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (sub_pos.mpr hl'),
      Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, saddlesFreeCircle]
    ring
  rw [saddles_scaled_entry_lift false ε r n y p g (fun _ => Complex.I) hg continuous_const
    (fun t _ => hleft t) hend]
  simp only [hmap, add_sub_cancel, saddlesFreeVelocity]

end KPZDirectedLandscape.KPZFixedPoint
