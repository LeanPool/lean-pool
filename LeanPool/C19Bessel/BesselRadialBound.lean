/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Bessel.SineChartIntegral
public import LeanPool.C19Bessel.J0Angular

/-! # BesselRadialBound for the finite-width cubic Bessel profile -/

@[expose] public section

namespace C19Bessel

open MeasureTheory
open scoped Interval

/-- Changing the radial argument of the full-angle kernel changes it by at
most the angular length times the change in argument. This is the quantitative
radial-width step needed for a finite annulus. -/
theorem full_angle_kernel_lipschitz (z y : ℝ) :
    ‖fullAngleCosineExponentialKernel z -
        fullAngleCosineExponentialKernel y‖ ≤
      (2 * Real.pi) * |z - y| := by
  have hpoint (θ : ℝ) :
      ‖Complex.exp (Complex.I * (((z * Real.cos θ : ℝ) : ℂ))) -
        Complex.exp (Complex.I * (((y * Real.cos θ : ℝ) : ℂ)))‖ ≤
        |z - y| := by
    have hphase := phase_chord_le (z * Real.cos θ) (y * Real.cos θ)
    have hcos : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
    calc
      _ ≤ |z * Real.cos θ - y * Real.cos θ| := by
        simpa [C19Airy.phase] using hphase
      _ = |z - y| * |Real.cos θ| := by rw [← sub_mul, abs_mul]
      _ ≤ |z - y| := by nlinarith [abs_nonneg (z - y)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 2 * Real.pi) (C := |z - y|)
    (f := fun θ : ℝ =>
      Complex.exp (Complex.I * (((z * Real.cos θ : ℝ) : ℂ))) -
      Complex.exp (Complex.I * (((y * Real.cos θ : ℝ) : ℂ))))
    (by intro θ _; exact hpoint θ)
  rw [intervalIntegral.integral_sub
    ((by fun_prop : Continuous (fun θ : ℝ =>
      Complex.exp (Complex.I * (((z * Real.cos θ : ℝ) : ℂ))))).intervalIntegrable
      0 (2 * Real.pi))
    ((by fun_prop : Continuous (fun θ : ℝ =>
      Complex.exp (Complex.I * (((y * Real.cos θ : ℝ) : ℂ))))).intervalIntegrable
      0 (2 * Real.pi))] at h
  simpa only [fullAngleCosineExponentialKernel, sub_zero,
    abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) Real.pi_pos.le),
    mul_comm (|z - y|)] using h

/-- The corresponding Mathlib `J₀` bound is obtained from the proved
full-angle identity, not by postulating a Bessel beam. -/
theorem besselJZero_radial_lipschitz (r k R : ℝ) :
    ‖((2 * Real.pi : ℝ) : ℂ) *
        (Complex.besselJ 0 ((r * R : ℝ) : ℂ) -
         Complex.besselJ 0 ((k * R : ℝ) : ℂ))‖ ≤
      (2 * Real.pi) * |R| * |r - k| := by
  have h := full_angle_kernel_lipschitz (r * R) (k * R)
  rw [fullAngleCosineExponentialKernel_eq_besselJZero,
    fullAngleCosineExponentialKernel_eq_besselJZero] at h
  have he : ((2 * Real.pi : ℝ) : ℂ) * Complex.besselJ 0 ((r * R : ℝ) : ℂ) -
      ((2 * Real.pi : ℝ) : ℂ) * Complex.besselJ 0 ((k * R : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ) *
        (Complex.besselJ 0 ((r * R : ℝ) : ℂ) -
         Complex.besselJ 0 ((k * R : ℝ) : ℂ)) := by ring
  rw [he] at h
  have hfactor : |r * R - k * R| = |R| * |r - k| := by
    rw [← sub_mul, abs_mul, mul_comm]
  rw [hfactor] at h
  nlinarith [Real.pi_pos, abs_nonneg R, abs_nonneg (r - k)]

end C19Bessel
