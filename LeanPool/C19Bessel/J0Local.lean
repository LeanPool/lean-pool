/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under MIT license as described in the upstream LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Bessel.ForwardRing
public import Mathlib.Analysis.SpecialFunctions.Bessel

/-! # J0Local for the finite-width cubic Bessel profile -/

@[expose] public section

namespace C19Bessel

open Complex


/-- The standard Mathlib order-zero Bessel function has unit on-axis value. -/
theorem j0_origin : besselJ 0 0 = 1 := by
  simpa using besselJ_zero (0 : ℂ)

/-- Its first transverse derivative vanishes at the axis. -/
theorem j0_deriv_origin : deriv (besselJ 0) 0 = 0 := by
  have h := two_mul_deriv_besselJ_int (0 : ℤ) (0 : ℂ)
  norm_num [besselJ_zero] at h
  exact h

/-- The order-one derivative supplies the quadratic coefficient of J0. -/
theorem j1_deriv_origin : deriv (besselJ 1) 0 = 1 / 2 := by
  have h := two_mul_deriv_besselJ_int (1 : ℤ) (0 : ℂ)
  norm_num [besselJ_zero] at h
  linear_combination h / 2

theorem j0_deriv_eq_neg_j1 (z : ℂ) :
    deriv (besselJ 0) z = -besselJ 1 z := by
  have h := two_mul_deriv_besselJ_int (0 : ℤ) z
  have hneg : besselJ (-1) z = -besselJ 1 z := by
    simpa using besselJ_neg_int (1 : ℤ) z
  norm_num at h
  rw [hneg] at h
  linear_combination h / 2

/-- The exact quadratic coefficient at the axis is `-1/4`. -/
theorem j0_second_deriv_origin : deriv (deriv (besselJ 0)) 0 = -1 / 2 := by
  have hf : deriv (besselJ 0) = fun z => -besselJ 1 z :=
    funext j0_deriv_eq_neg_j1
  rw [hf]
  have hd : HasDerivAt (fun z : ℂ => -besselJ 1 z)
      (-deriv (besselJ 1) 0) 0 :=
    by simpa only [Int.cast_one, Pi.neg_apply] using
      by simpa only [Int.cast_one, Pi.neg_apply] using
      (analyticAt_besselJ_int (1 : ℤ) 0).differentiableAt.hasDerivAt.neg
  rw [hd.deriv, j1_deriv_origin]
  ring

end C19Bessel
