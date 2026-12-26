/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.PsiR.Defs2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import LeanPool.KPZDirectedLandscape.TASEP.DiscreteS.SmallCircle2
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The TASEP modes as tilted Fourier integrals

`ubMode T k d` is the coefficient of `w^d` in `(1 − w)^k e^{T(w − 1)}`; up to the site gauge it is
the host's `psiMode` (`psiMode_eq_ubMode`), for every integer mode `k`. On the circle of radius
`e^{−s/r}`, with `ζ = s − iφ` and `w = e^{−ζ/r}`, the coefficient formula becomes an integral over
`|φ| ≤ πr` (`ubMode_eq_integral`), which is the form used in the scaling `T = r²t`.
-/

public section

open MeasureTheory
open scoped BigOperators Real

namespace KPZIdentification.RBM.UniformBound

open KPZDirectedLandscape

/-- The coefficient of `w^d` in `(1 − w)^k e^{T(w − 1)}`. -/
@[expose] noncomputable def ubMode (T : ℝ) (k d : ℤ) : ℝ :=
  ∑ j ∈ Finset.range (d.toNat + 1),
    (-1 : ℝ) ^ j * TASEP.polyChoose k j * TASEP.poissonCoeff T (d - j)

theorem psiMode_eq_ubMode (T : ℝ) (k y x : ℤ) :
    TASEP.psiMode T k y x = (2 : ℝ) ^ (y - x) * ubMode T k (x + k - y) := rfl

/-- The frequency `ζ = s − iφ`. -/
@[expose] noncomputable def ubZeta (s φ : ℝ) : ℂ := (s : ℂ) - φ * Complex.I

/-- The integrand on the circle `|w| = e^{−s/r}`, in the variable `φ`. -/
@[expose] noncomputable def ubIntegrand (T s r : ℝ) (k d : ℤ) (φ : ℝ) : ℂ :=
  (1 - Complex.exp (-ubZeta s φ / r)) ^ k *
    Complex.exp (T * (Complex.exp (-ubZeta s φ / r) - 1)) * Complex.exp (d * (ubZeta s φ / r))

private theorem ub_circleMap {s r : ℝ} (hr : 0 < r) (φ : ℝ) :
    circleMap 0 (Real.exp (-(s / r))) (φ / r) = Complex.exp (-ubZeta s φ / r) := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [circleMap_zero, Complex.ofReal_exp, ← Complex.exp_add, ubZeta]
  congr 1
  push_cast
  field_simp
  ring

theorem ubMode_eq_integral (T : ℝ) (k d : ℤ) {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    (ubMode T k d : ℂ) =
      (2 * π * r : ℂ)⁻¹ * ∫ φ in (-(π * r))..(π * r), ubIntegrand T s r k d φ := by
  set ρ := Real.exp (-(s / r))
  have hρ : 0 < ρ := Real.exp_pos _
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.mpr (by have := div_pos hs hr; linarith)
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hc := TASEP.discrete_small_circle_coefficient T k d hρ hρ1
  let F : ℂ → ℂ := fun w => (1 - w) ^ k * Complex.exp (T * (w - 1)) * (w ^ d)⁻¹
  have hcirc : (∮ w in C(0, ρ), (1 - w) ^ k * Complex.exp (T * (w - 1)) / w ^ (d + 1)) =
      Complex.I * ∫ θ in (0 : ℝ)..(2 * π), F (circleMap 0 ρ θ) := by
    rw [circleIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hw : circleMap 0 ρ θ ≠ 0 := circleMap_ne_center hρ.ne'
    simp only [F, deriv_circleMap, smul_eq_mul, zpow_add₀ hw, zpow_one]
    field_simp
  have hper : Function.Periodic (fun θ => F (circleMap 0 ρ θ)) (2 * π) := fun θ => by
    simp only [periodic_circleMap 0 ρ θ]
  have hshift : (∫ θ in (0 : ℝ)..(2 * π), F (circleMap 0 ρ θ)) =
      ∫ θ in (-π)..π, F (circleMap 0 ρ θ) := by
    have h := hper.intervalIntegral_add_eq 0 (-π)
    rwa [zero_add, show -π + 2 * π = π by ring] at h
  have hscale : (∫ θ in (-π)..π, F (circleMap 0 ρ θ)) =
      (r : ℂ)⁻¹ * ∫ φ in (-(π * r))..(π * r), ubIntegrand T s r k d φ := by
    have h := intervalIntegral.integral_comp_div (a := -(π * r)) (b := π * r)
      (fun θ => F (circleMap 0 ρ θ)) hr.ne'
    rw [show -(π * r) / r = -π by field_simp, show π * r / r = π by field_simp] at h
    have hint : (∫ φ in (-(π * r))..(π * r), ubIntegrand T s r k d φ) =
        ∫ φ in (-(π * r))..(π * r), F (circleMap 0 ρ (φ / r)) := by
      refine intervalIntegral.integral_congr fun φ _ => ?_
      simp only [F, ρ, ub_circleMap hr φ, ubIntegrand]
      rw [← Complex.exp_intCast_mul, ← Complex.exp_neg]
      congr 2
      ring
    rw [hint, h, Complex.real_smul, inv_mul_cancel_left₀ hr']
  have hsum : (ubMode T k d : ℂ) = ∑ j ∈ Finset.range (d.toNat + 1),
      (-1 : ℂ) ^ j * (TASEP.polyChoose k j : ℂ) * (TASEP.poissonCoeff T (d - j) : ℂ) := by
    simp [ubMode]
  rw [hsum, ← hc, hcirc, hshift, hscale]
  field_simp

end KPZIdentification.RBM.UniformBound

end
