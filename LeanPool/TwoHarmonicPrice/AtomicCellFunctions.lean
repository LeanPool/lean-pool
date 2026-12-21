/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeFrontierEpigraph
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The actual free-interval interpolants for the C201 atomic cell -/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace C201.AppendixB.Cell

/-- The twist imposed by the literal n-th visible harmonic. -/
def phase (n : ℕ) (ell : ℝ) : ℂ :=
  Complex.exp (Complex.I * (((n : ℝ) * ell : ℝ) : ℂ))

theorem phase_readback (n : ℕ) (ell : ℝ) :
    phase n ell =
      (Real.cos ((n : ℝ) * ell) : ℂ) + (Real.sin ((n : ℝ) * ell) : ℂ) * Complex.I :=
  by rw [phase, mul_comm, Complex.exp_ofReal_mul_I]

theorem phase_inv_readback (n : ℕ) (ell : ℝ) :
    (phase n ell)⁻¹ =
      (Real.cos ((n : ℝ) * ell) : ℂ) - (Real.sin ((n : ℝ) * ell) : ℂ) * Complex.I := by
  rw [phase, ← Complex.exp_neg]
  rw [show -(Complex.I * (((n : ℝ) * ell : ℝ) : ℂ)) = ((-((n : ℝ) * ell) : ℝ) : ℂ) * Complex.I
      by push_cast; ring]
  rw [Complex.exp_ofReal_mul_I]
  simp [sub_eq_add_neg]

/-- The nonzero-drift free interpolant, with its initial value and amplitude explicit. -/
def expInterpolant (lam : ℝ) (c z : ℂ) (y : ℝ) : ℂ :=
  z + c * (1 - Complex.exp (((-lam * y : ℝ) : ℂ)))

/-- Its actual first derivative. -/
def expInterpolantSlope (lam : ℝ) (c : ℂ) (y : ℝ) : ℂ :=
  c * (lam : ℂ) * Complex.exp (((-lam * y : ℝ) : ℂ))

theorem expInterpolant_hasDerivAt (lam : ℝ) (c z : ℂ) (y : ℝ) :
    HasDerivAt (expInterpolant lam c z) (expInterpolantSlope lam c y) y := by
  have he := (((hasDerivAt_id y).const_mul (-lam)).ofReal_comp).cexp
  have hd := ((hasDerivAt_const y (1 : ℂ)).sub he).const_mul c
  have hz := hd.const_add z
  convert hz using 1
  · rfl
  · dsimp [expInterpolantSlope]
    push_cast
    ring

theorem expInterpolantSlope_hasDerivAt (lam : ℝ) (c : ℂ) (y : ℝ) :
    HasDerivAt (expInterpolantSlope lam c) (-(lam : ℂ) * expInterpolantSlope lam c y) y := by
  have he := (((hasDerivAt_id y).const_mul (-lam)).ofReal_comp).cexp
  have hd := he.const_mul (c * (lam : ℂ))
  convert hd using 1
  · rfl
  · dsimp [expInterpolantSlope]
    push_cast
    ring

/-- These are genuine first and second derivatives satisfying the free scalar ODE. -/
theorem expInterpolant_freeODE (m lam : ℝ) (c z : ℂ) (y : ℝ) :
    HasDerivAt (expInterpolant lam c z) (expInterpolantSlope lam c y) y ∧
      HasDerivAt (expInterpolantSlope lam c) (-(lam : ℂ) * expInterpolantSlope lam c y) y ∧
        (m : ℂ) * (-(lam : ℂ) * expInterpolantSlope lam c y) +
            ((m * lam : ℝ) : ℂ) * expInterpolantSlope lam c y =
          0 := by
  refine ⟨expInterpolant_hasDerivAt lam c z y, expInterpolantSlope_hasDerivAt lam c y, ?_⟩
  push_cast
  ring

/-- The zero-drift branch, with no division by drift. -/
def linearInterpolant (c z : ℂ) (y : ℝ) : ℂ :=
  z + c * (y : ℂ)

theorem linearInterpolant_hasDerivAt (c z : ℂ) (y : ℝ) :
    HasDerivAt (linearInterpolant c z) c y := by
  convert! (((hasDerivAt_id y).ofReal_comp).const_mul c).const_add z using 1
  simp

/-- Hyperbolic positivity needed for the genuine denominator, including u=0. -/
theorem tanh_pos_of_pos {u : ℝ} (hu : 0 < u) : 0 < Real.tanh u := by
  rw [Real.tanh_eq]
  exact
    div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))
      (add_pos (Real.exp_pos _) (Real.exp_pos _))

theorem frontierTilt_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ frontierTilt u := by
  by_cases h : u = 0
  · simp [frontierTilt, h]
  · simpa only [frontierTilt, ite_eq_right h] using
      div_nonneg hu (tanh_pos_of_pos (lt_of_le_of_ne hu (Ne.symm h))).le

theorem frontierMoment_nonneg (n : ℕ) (ell : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ frontierMoment n ell u := by
  exact
    mul_nonneg (frontierTilt_nonneg hu)
      (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _)))
        (sq_nonneg ell))

/-- The exact positive-drift conversion to the exponential coefficients in the interpolants.
-/
theorem frontierTilt_exp {u : ℝ} (hu : 0 < u) :
    frontierTilt u = u * (Real.exp (2 * u) + 1) / (Real.exp (2 * u) - 1) := by
  have ha : Real.exp u ≠ 0 := Real.exp_ne_zero _
  have hb : Real.exp u - (Real.exp u)⁻¹ ≠ 0 := by
    rw [← Real.exp_neg]
    exact ne_of_gt (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))
  have hc : Real.exp (2 * u) - 1 ≠ 0 :=
    ne_of_gt (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith)))
  have hE : Real.exp (2 * u) = Real.exp u * Real.exp u := by rw [two_mul, Real.exp_add]
  rw [hE] at hc
  rw [frontierTilt, ite_eq_right hu.ne', Real.tanh_eq, Real.exp_neg, hE]
  field_simp [ha, hb, hc]

end C201.AppendixB.Cell
