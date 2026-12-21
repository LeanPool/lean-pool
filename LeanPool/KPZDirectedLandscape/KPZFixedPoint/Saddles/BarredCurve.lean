/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Saddles.LogLift
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The right component of the barred contour and its periodic logarithmic lift. -/

@[expose] public section

open MeasureTheory Set

namespace KPZDirectedLandscape.KPZFixedPoint

/-- Argument of the positive-real square root on the barred curve. -/
noncomputable def saddlesBarArgument (l θ : ℝ) : ℂ :=
  1 - ((1 - l ^ 2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

/-- The right component of the level curve of `‖1 - z²‖`. -/
noncomputable def saddlesBarCurve (l θ : ℝ) : ℂ :=
  Complex.exp (Complex.log (saddlesBarArgument l θ) / 2)

/-- Velocity of the barred curve. -/
noncomputable def saddlesBarVelocity (l θ : ℝ) : ℂ :=
  (saddlesBarCurve l θ ^ 2 - 1) * Complex.I / (2 * saddlesBarCurve l θ)

/-- Auxiliary modulus expressed as a function of the real coordinate. -/
noncomputable def saddlesBarD (l u : ℝ) : ℝ :=
  Real.sqrt ((1 - l ^ 2) ^ 2 + 4 * u ^ 2)

private theorem saddle_bar_radius_pos {l : ℝ} (hl : 0 < l) (hsmall : l ≤ 1 / 2) :
    0 < 1 - l ^ 2 := by
  nlinarith only [hl, hsmall, mul_nonneg hl.le (sub_nonneg.mpr hsmall)]

theorem saddles_barArgument_re (l θ : ℝ) :
    (saddlesBarArgument l θ).re = 1 - (1 - l ^ 2) * Real.cos θ := by
  simp only [saddlesBarArgument, Complex.sub_re, Complex.one_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_re, Complex.I_re,
    Complex.I_im, mul_zero, Complex.mul_im, mul_one, add_zero, Real.exp_zero, one_mul]

private theorem saddle_barArgument_pos (l θ : ℝ) (hl : 0 < l) (hsmall : l ≤ 1 / 2) :
    0 < (saddlesBarArgument l θ).re := by
  rw [saddles_barArgument_re]
  have hc := mul_le_mul_of_nonneg_left (Real.cos_le_one θ) (saddle_bar_radius_pos hl hsmall).le
  nlinarith only [hc, sq_pos_of_pos hl]

theorem saddles_barCurve_sq (l θ : ℝ) (hl : 0 < l) (hsmall : l ≤ 1 / 2) :
    saddlesBarCurve l θ ^ 2 = saddlesBarArgument l θ := by
  rw [saddlesBarCurve, pow_two, ← Complex.exp_add, add_halves, Complex.exp_log]
  exact Complex.slitPlane_ne_zero
    (Complex.mem_slitPlane_iff.mpr (Or.inl (saddle_barArgument_pos l θ hl hsmall)))

theorem saddles_barCurve_re_pos (l θ : ℝ) (hl : 0 < l) (hsmall : l ≤ 1 / 2) :
    0 < (saddlesBarCurve l θ).re := by
  have ha := Complex.abs_arg_lt_pi_div_two_iff.mpr
    (Or.inl (saddle_barArgument_pos l θ hl hsmall))
  have hi := abs_lt.mp ha
  rw [saddlesBarCurve, Complex.exp_re, ← Complex.ofReal_ofNat, Complex.div_ofReal_im,
    Complex.log_im]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo
    ⟨by linarith only [hi.1, Real.pi_pos], by linarith only [hi.2, Real.pi_pos]⟩)

theorem saddles_barCurve_re_bounds (l θ : ℝ) (hl : 0 < l) (hsmall : l ≤ 1 / 2) :
    l ≤ (saddlesBarCurve l θ).re ∧
      (saddlesBarCurve l θ).re ^ 2 ≤ 1 + (1 - l ^ 2) := by
  let z := saddlesBarCurve l θ
  let ρ := 1 - l ^ 2
  have hρ := saddle_bar_radius_pos hl hsmall
  have hu := saddles_barCurve_re_pos l θ hl hsmall
  have hsq := congrArg Complex.re (saddles_barCurve_sq l θ hl hsmall)
  rw [pow_two, Complex.mul_re, saddles_barArgument_re] at hsq
  have hc := mul_le_mul_of_nonneg_left (Real.cos_le_one θ) hρ.le
  constructor
  · apply (sq_le_sq₀ hl.le hu.le).mp
    nlinarith only [hsq, hc, sq_nonneg z.im]
  · have hm : ‖saddlesBarArgument l θ‖ ≤ 1 + ρ := by
      apply (norm_sub_le _ _).trans
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ,
        Complex.norm_exp]
      simp [ρ, Complex.mul_re]
    rw [← saddles_barCurve_sq l θ hl hsmall, norm_pow] at hm
    have hb := pow_le_pow_left₀ (abs_nonneg z.re) (Complex.abs_re_le_norm z) 2
    rw [sq_abs] at hb
    exact hb.trans hm

theorem saddles_barCurve_quad_norm (l θ : ℝ) (hl : 0 < l) (hsmall : l ≤ 1 / 2) :
    ‖1 - saddlesBarCurve l θ ^ 2‖ = 1 - l ^ 2 := by
  rw [saddles_barCurve_sq l θ hl hsmall, saddlesBarArgument, sub_sub_cancel,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (saddle_bar_radius_pos hl hsmall),
    Complex.norm_exp]
  simp [Complex.mul_re]

theorem saddles_barCurve_plus_lower (l θ : ℝ) (hl : 0 < l) (hsmall : l ≤ 1 / 2) :
    1 + l ≤ ‖1 + saddlesBarCurve l θ‖ := by
  have hh := Complex.re_le_norm (1 + saddlesBarCurve l θ)
  rw [Complex.add_re, Complex.one_re] at hh
  exact (add_le_add_right (saddles_barCurve_re_bounds l θ hl hsmall).1 1).trans hh

theorem saddles_barCurve_avoids (l θ : ℝ) (hl : 0 < l) (hsmall : l ≤ 1 / 2) :
    1 + saddlesBarCurve l θ ≠ 0 ∧ 1 - saddlesBarCurve l θ ≠ 0 := by
  have hn := saddles_barCurve_quad_norm l θ hl hsmall
  have hne : 1 - saddlesBarCurve l θ ^ 2 ≠ 0 := by
    intro he
    rw [he, norm_zero] at hn
    exact (saddle_bar_radius_pos hl hsmall).ne hn
  rw [show 1 - saddlesBarCurve l θ ^ 2 =
    (1 + saddlesBarCurve l θ) * (1 - saddlesBarCurve l θ) by ring] at hne
  exact mul_ne_zero_iff.mp hne

theorem saddles_barCurve_minus_upper (l θ : ℝ) (hl : 0 < l) (hsmall : l ≤ 1 / 2) :
    ‖1 - saddlesBarCurve l θ‖ ≤ 1 - l := by
  have hquad := saddles_barCurve_quad_norm l θ hl hsmall
  rw [show 1 - saddlesBarCurve l θ ^ 2 =
    (1 + saddlesBarCurve l θ) * (1 - saddlesBarCurve l θ) by ring, norm_mul] at hquad
  have hp := saddles_barCurve_plus_lower l θ hl hsmall
  have hm := mul_le_mul_of_nonneg_right hp (norm_nonneg (1 - saddlesBarCurve l θ))
  rw [hquad] at hm
  have hh : (1 + l) * ‖1 - saddlesBarCurve l θ‖ ≤ (1 + l) * (1 - l) := by
    calc
      _ ≤ 1 - l ^ 2 := hm
      _ = _ := by ring
  exact le_of_mul_le_mul_left hh (by positivity)

theorem saddles_barCurve_modulus (l θ : ℝ) (hl : 0 < l) (hsmall : l ≤ 1 / 2) :
    saddlesBarD l (saddlesBarCurve l θ).re = 1 + ‖saddlesBarCurve l θ‖ ^ 2 := by
  let z := saddlesBarCurve l θ
  have hnorm : ‖1 - z ^ 2‖ ^ 2 = (1 + ‖z‖ ^ 2) ^ 2 - 4 * z.re ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [pow_two, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.mul_re, Complex.mul_im]
    ring
  change Real.sqrt ((1 - l ^ 2) ^ 2 + 4 * z.re ^ 2) = 1 + ‖z‖ ^ 2
  rw [← saddles_barCurve_quad_norm l θ hl hsmall, hnorm]
  rw [sub_add_cancel, Real.sqrt_sq (by positivity)]

theorem saddles_barCurve_plus_norm_sq (l θ : ℝ) (hl : 0 < l) (hsmall : l ≤ 1 / 2) :
    ‖1 + saddlesBarCurve l θ‖ ^ 2 =
      saddlesBarD l (saddlesBarCurve l θ).re + 2 * (saddlesBarCurve l θ).re := by
  rw [saddles_barCurve_modulus l θ hl hsmall, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, zero_add]
  ring

theorem saddles_barCurve_hasDerivAt (l θ : ℝ) (hl : 0 < l) (hsmall : l ≤ 1 / 2) :
    HasDerivAt (saddlesBarCurve l) (saddlesBarVelocity l θ) θ := by
  let A := saddlesBarArgument l
  let z := saddlesBarCurve l θ
  have hA₁ : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I t := by
    intro t
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
      (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
  have hA : HasDerivAt A ((A θ - 1) * Complex.I) θ := by
    have hh := ((hA₁ θ).cexp.const_mul ((1 - l ^ 2 : ℝ) : ℂ)).const_sub (1 : ℂ)
    convert hh using 1
    · rfl
    · dsimp only [A, saddlesBarArgument]
      ring
  have hs : A θ ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (saddle_barArgument_pos l θ hl hsmall))
  have hlog := (Complex.hasDerivAt_log hs).comp θ hA
  have hh := (hlog.div_const 2).cexp
  convert hh using 1
  · rfl
  · change (z ^ 2 - 1) * Complex.I / (2 * z) =
      z * ((A θ)⁻¹ * ((A θ - 1) * Complex.I) / 2)
    have hz : z ≠ 0 := Complex.exp_ne_zero _
    have heq : A θ = z ^ 2 := (saddles_barCurve_sq l θ hl hsmall).symm
    rw [heq]
    field_simp

theorem saddles_barCurve_continuous (l : ℝ) (hl : 0 < l) (hsmall : l ≤ 1 / 2) :
    Continuous (saddlesBarCurve l) :=
  continuous_iff_continuousAt.mpr fun θ => (saddles_barCurve_hasDerivAt l θ hl hsmall).continuousAt

theorem saddles_barVelocity_continuous (l : ℝ) (hl : 0 < l) (hsmall : l ≤ 1 / 2) :
    Continuous (saddlesBarVelocity l) := by
  have hz := saddles_barCurve_continuous l hl hsmall
  exact (((hz.pow 2).sub continuous_const).mul continuous_const).div
    (continuous_const.mul hz) (fun θ => mul_ne_zero (by norm_num) (Complex.exp_ne_zero _))

theorem saddles_scaled_entry_barCurve (ε r : TASEP.Positive) (n : ℕ+) (y p : ℤ)
    (l : ℝ) (hl : 0 < l) (hsmall : l ≤ 1 / 2) :
    (scaledDiscreteAiry true ε r n y p : ℂ) =
      -(Real.sqrt ε.val : ℂ)⁻¹ *
        (∫ t in -Real.pi..Real.pi,
          deformWeight true ε r n y p (saddlesBarCurve l t) *
            saddlesBarVelocity l t) / (2 * Real.pi * Complex.I) := by
  let z := saddlesBarCurve l
  let w := saddlesBarVelocity l
  let g (t : ℝ) : ℂ :=
    (Real.log (1 - l ^ 2) : ℝ) + ((t + Real.pi : ℝ) : ℂ) * Complex.I -
      Complex.log (1 + z t)
  let v (t : ℝ) : ℂ := Complex.I - (1 + z t)⁻¹ * w t
  have hp (t : ℝ) : 1 + z t ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    exact Or.inl (by simp only [Complex.add_re, Complex.one_re]; linarith
      [saddles_barCurve_re_pos l t hl hsmall])
  have hg (t : ℝ) : HasDerivAt g (v t) t := by
    have h := (Complex.ofRealCLM.hasDerivAt (x := t)).add_const (Real.pi : ℂ)
    have hlog := (Complex.hasDerivAt_log (hp t)).comp t
      ((saddles_barCurve_hasDerivAt l t hl hsmall).const_add (1 : ℂ))
    have hh := ((h.mul_const Complex.I).const_add ((Real.log (1 - l ^ 2) : ℝ) : ℂ)).sub hlog
    convert hh using 1
    · funext t
      simp only [g, Complex.ofReal_add, Pi.sub_apply, Complex.ofRealCLM_apply, Function.comp_def, z]
    · simp only [v, w, z, Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul]
  have hv : Continuous v :=
    continuous_const.sub ((continuous_const.add (saddles_barCurve_continuous l hl hsmall)).inv₀
      (fun t => Complex.slitPlane_ne_zero (hp t)) |>.mul
        (saddles_barVelocity_continuous l hl hsmall))
  have hmap (t : ℝ) : Complex.exp (g t) = z t - 1 := by
    dsimp only [g]
    rw [Complex.exp_sub, Complex.exp_add, ← Complex.ofReal_exp,
      Real.exp_log (saddle_bar_radius_pos hl hsmall), Complex.ofReal_add, add_mul,
      Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_log (Complex.slitPlane_ne_zero (hp t))]
    apply (div_eq_iff (Complex.slitPlane_ne_zero (hp t))).mpr
    have hz := saddles_barCurve_sq l t hl hsmall
    change z t ^ 2 = _ at hz
    rw [saddlesBarArgument] at hz
    linear_combination -hz
  have hleft (t : ℝ) : (g t).re < 0 := by
    have hb := saddles_barCurve_minus_upper l t hl hsmall
    rw [← norm_neg (1 - z t), neg_sub, ← hmap, Complex.norm_exp] at hb
    exact Real.exp_lt_one_iff.mp (hb.trans_lt (by linarith))
  have hperiod : z Real.pi = z (-Real.pi) := by
    have he : Complex.exp ((Real.pi : ℂ) * Complex.I) =
        Complex.exp ((-Real.pi : ℝ) * Complex.I) := by
      rw [Complex.exp_pi_mul_I, Complex.ofReal_neg, neg_mul, Complex.exp_neg,
        Complex.exp_pi_mul_I, inv_neg, inv_one]
    simp only [z, saddlesBarCurve, saddlesBarArgument, he]
  have hend : g Real.pi = g (-Real.pi) + 2 * Real.pi * Complex.I := by
    simp only [g, hperiod, Complex.ofReal_add, Complex.ofReal_neg]
    ring
  have hvel (t : ℝ) : Complex.exp (g t) * v t = w t := by
    have hder := (hg t).cexp.const_add (1 : ℂ)
    have heq : (fun t : ℝ => 1 + Complex.exp (g t)) = z := by
      funext t
      rw [hmap]
      ring
    rw [heq] at hder
    exact hder.unique (saddles_barCurve_hasDerivAt l t hl hsmall)
  rw [saddles_scaled_entry_lift true ε r n y p g v hg hv (fun t _ => hleft t) hend]
  congr 2
  apply intervalIntegral.integral_congr
  intro t _
  change deformWeight true ε r n y p (1 + Complex.exp (g t)) *
    (Complex.exp (g t) * v t) = deformWeight true ε r n y p (z t) * w t
  rw [hvel, hmap, add_sub_cancel]

end KPZDirectedLandscape.KPZFixedPoint
