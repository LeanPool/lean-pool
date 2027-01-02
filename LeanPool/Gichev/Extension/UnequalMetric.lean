/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Three.FixedForms

/-!
# Cubic and quintic germs under different elliptic metrics
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum
open Filter Topology unitInterval Real
namespace EllipticExample

/-- Real part of the third power on the complex plane. -/
def cubic (z : ℂ) := (z ^ 3).re
/-- The imaginary part of the cubic multiplied by the squared radius. -/
def quintic (z : ℂ) := z.re ^ 2 * (z ^ 3).im + z.im ^ 2 * (z ^ 3).im
/-- Stretch the imaginary coordinate by the square root of three. -/
def stretch (z : ℂ) : ℂ := ⟨z.re,√3 * z.im⟩
/-- Imaginary part of the fifth power after stretching the imaginary coordinate. -/
def skew (z : ℂ) := (stretch z ^ 5).im

lemma sign_skew {z : ℂ} (hz : z ≠ 0) (h : cubic z = 0) :
    0 < skew z * (-(z ^ 3).im) := by
  have B : z.re * (z.re ^ 2 - 3 * z.im ^ 2) = 0 := by
    unfold cubic at h
    simp only [pow_succ, pow_zero, Complex.mul_re, Complex.mul_im,
      Complex.one_re, Complex.one_im] at h
    linear_combination h
  have ey : z.im ≠ 0 := by
    intro hy
    rw [hy] at B
    have X : z.re = 0 := by simpa using B
    exact hz (Complex.ext X hy)
  have e : skew z = (√3 * z.im) * (5 * z.re ^ 4 - 30 * z.re ^ 2 * z.im ^ 2 + 9 * z.im ^ 4) := by
    simp only [skew, stretch, pow_succ, pow_zero, Complex.mul_re, Complex.mul_im,
      Complex.one_re, Complex.one_im]
    have A : (√3) ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
    linear_combination ((√3) ^ 3 * z.im ^ 5 + 3*√3 * z.im ^ 5 -10*√3 * z.im ^ 3 * z.re ^ 2) * A
  have f : (z ^ 3).im = z.im * (3 * z.re ^ 2 - z.im ^ 2) := by
    simp only [pow_succ, pow_zero, Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im]
    ring
  rw [e, f, show z.re ^ 4 = (z.re ^ 2) ^ 2 by ring]
  rcases mul_eq_zero.mp B with h|h
  · rw [h]
    convert mul_pos (show (0 : ℝ) < 9*√3 by positivity) (pow_pos (sq_pos_of_ne_zero ey) 4) using 1
    ring
  rw [sub_eq_zero.mp h]
  convert mul_pos (show (0 : ℝ) < 288*√3 by positivity) (pow_pos (sq_pos_of_ne_zero ey) 4) using 1
  ring

end EllipticExample
end ForgetDB.Harmonics.Signed.Gichev.Spectrum
end
