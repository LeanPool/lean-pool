/-
Copyright (c) 2026 Eugene Joseph M. Ragasa and G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eugene Joseph M. Ragasa, naok1, G. D. Partin
-/

module

public import TauCeti.Analysis.SpecialFunctions.Bessel.J.Basic
import Mathlib.Tactic

/-!
# Zeroth Bessel function as a full-angle exponential integral

The pinned Tau Ceti theorem
`Complex.integral_zero_two_pi_exp_I_mul_cos_mul_exp` proves the full-angle
complex Bessel identity for every integer order. This module specializes that
result to order zero and retains the local kernel and theorem interface used
by the cubic-lattice preparation.

The owner repository retains its longer, independently developed series proof
and the attributions to ProjectKoios and LeanCondensedMatter. This LeanPool
port reuses the already formalized Tau Ceti integral.
-/

@[expose] public section

open MeasureTheory
open scoped Interval

namespace C19Bessel

/-- The full-angle exponential cosine kernel. -/
noncomputable def fullAngleCosineExponentialKernel (z : ℝ) : ℂ :=
  ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
    Complex.exp (Complex.I * (((z * Real.cos θ : ℝ) : ℂ)))

/-- The pinned full-angle Bessel theorem specialized to real argument and order zero. -/
theorem fullAngleCosineExponentialKernel_eq_besselJZero (z : ℝ) :
    fullAngleCosineExponentialKernel z =
      ((2 * Real.pi : ℝ) : ℂ) * Complex.besselJ 0 (z : ℂ) := by
  have h := Complex.integral_zero_two_pi_exp_I_mul_cos_mul_exp (z : ℂ) (0 : ℤ)
  simp only [Int.cast_zero, zero_mul, Complex.exp_zero, mul_one, zpow_zero] at h
  unfold fullAngleCosineExponentialKernel
  calc
    (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (((z * Real.cos θ : ℝ) : ℂ)))) =
      ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (z : ℂ) * (Real.cos θ : ℂ)) := by
          congr 1
          funext θ
          congr 1
          push_cast
          ring
    _ = ((2 * Real.pi : ℝ) : ℂ) * Complex.besselJ 0 (z : ℂ) := by
      convert h using 1
      push_cast
      ring

end C19Bessel
