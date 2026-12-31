/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Bessel.Providers
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # PhaseBound for the finite-width cubic Bessel profile -/

@[expose] public section

namespace C19Bessel

open Complex

/-- Angular phase has unit speed on the complex unit circle. -/
theorem phase_chord_le (x y : ℝ) :
    ‖C19Airy.phase x - C19Airy.phase y‖ ≤ |x - y| := by
  have he : C19Airy.phase x = C19Airy.phase y * C19Airy.phase (x - y) := by
    rw [← C19Airy.phase_add]
    congr 1
    ring
  rw [he]
  have hmul : C19Airy.phase y * C19Airy.phase (x - y) - C19Airy.phase y =
      C19Airy.phase y * (C19Airy.phase (x - y) - 1) := by ring
  rw [hmul, norm_mul, C19Airy.norm_phase, one_mul]
  simpa [C19Airy.phase, Real.norm_eq_abs] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := x - y))

/-- An error in a unit-modulus one-tick root accumulates at most linearly. -/
theorem unit_root_power_error (a b : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (n : ℕ) : ‖a ^ n - b ^ n‖ ≤ (n : ℝ) * ‖a - b‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hid : a ^ (n + 1) - b ^ (n + 1) =
        (a ^ n - b ^ n) * b + a ^ n * (a - b) := by
      rw [pow_succ, pow_succ]
      ring
    rw [hid]
    calc
      ‖(a ^ n - b ^ n) * b + a ^ n * (a - b)‖ ≤
          ‖(a ^ n - b ^ n) * b‖ + ‖a ^ n * (a - b)‖ := norm_add_le _ _
      _ = ‖a ^ n - b ^ n‖ + ‖a - b‖ := by
        rw [norm_mul, norm_mul, norm_pow, ha, hb]
        ring
      _ ≤ (n : ℝ) * ‖a - b‖ + ‖a - b‖ := by linarith only [ih]
      _ = ((n + 1 : ℕ) : ℝ) * ‖a - b‖ := by push_cast; ring

end C19Bessel
