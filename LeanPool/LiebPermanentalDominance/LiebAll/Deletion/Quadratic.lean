/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# A scalar estimate for simultaneous deletion

A weighted Young inequality transfers the term joining consecutive
coefficients to the two diagonal entries. We first bound the residual
quadratic after this transfer.
-/

public section

namespace Lieb.Deletion

variable {z j v p : ℝ}

private theorem intercept (hz : 1 / 5 ≤ z) (hu : z ≤ 1) :
    0 ≤ 100*z^2*(z-1/2)^2 + 10*z*(1-z) - 1 := by
  rcases le_total z (4/5) with h | h
  · have h₁ := mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr h)
    have h₂ := mul_nonneg (sq_nonneg z) (sq_nonneg (z-1/2))
    linarith only [h₁,h₂]
  · have h₀ : 0 < z := by linarith
    have h₁ : (4/5:ℝ)^2 * (3/10)^2 ≤ z^2*(z-1/2)^2 := by
      have : 3/10 ≤ z-1/2 := by linarith
      gcongr
    linarith only [h₁, mul_nonneg h₀.le (sub_nonneg.mpr hu)]

private theorem slope (hz : 1 / 5 ≤ z) (hu : z ≤ 1) : 0 ≤ 30*z - 25*z^2 - 1 := by
  linarith only [mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hu)]

private theorem minimum_bound (hz : 1 / 5 ≤ z) (hu : z ≤ 1) (hj : 0 ≤ j)
    (hp : p = 4 * z / (1 + z)) :
    0 ≤ z^2 + (1/5+z)*(1+z)*j - (1+z)^2*j*p/4 -
      (j+1+p)*(z-1/5)^2/p - (1-z)*(z-1/5)/2 - p*(1-z)^2/(16*(1+p)) := by
  have hz' : 0 < z := by linarith
  let a := 100*z^2*(z-1/2)^2 + 10*z*(1-z) - 1
  let b := 30*z - 25*z^2 - 1
  have ha : 0 ≤ a := intercept hz hu
  have hb : 0 ≤ b := slope hz hu
  have h : 0 ≤ a/(100*z*(1+5*z)) + j*((1+z)*b/(100*z)) := by positivity
  convert h using 1
  subst p
  dsimp only [a,b]
  field_simp
  ring

theorem residual_large (hz : 1 / 5 ≤ z) (hu : z ≤ 1) (hj : 0 ≤ j)
    (hp : p = 4 * z / (1 + z)) (v : ℝ) :
    0 ≤ z^2 + (1/5-z)*v + (1/5+z)*(1+z)*j +
      p*(v^2-(1-z)*v)/(4*(j+1+p)) - (1+z)^2*j*p/4 := by
  have hz' : 0 < z := by linarith
  have hp' : 0 < p := by rw [hp]; positivity
  have hmin := minimum_bound hz hu hj hp
  have hfrac : p*(1-z)^2/(16*(j+1+p)) ≤ p*(1-z)^2/(16*(1+p)) := by
    gcongr
    linarith
  have hs : 0 ≤ p/(4*(j+1+p)) * (v - 2*(j+1+p)*(z-1/5)/p - (1-z)/2)^2 := by positivity
  have he : z^2 + (1/5-z)*v + (1/5+z)*(1+z)*j +
      p*(v^2-(1-z)*v)/(4*(j+1+p)) - (1+z)^2*j*p/4 =
      (z^2 + (1/5+z)*(1+z)*j - (1+z)^2*j*p/4 -
        (j+1+p)*(z-1/5)^2/p - (1-z)*(z-1/5)/2 - p*(1-z)^2/(16*(j+1+p))) +
      p/(4*(j+1+p)) * (v - 2*(j+1+p)*(z-1/5)/p - (1-z)/2)^2 := by
    field_simp
    ring
  rw [he]
  exact add_nonneg (hmin.trans (sub_le_sub_left hfrac _)) hs

/-- Relative weights for the two parity chains. -/
@[expose] noncomputable def shift (z : ℝ) := if z ≤ 1/5 then 0 else 4*z/(1+z)

theorem shift_nonneg (hz : 0 ≤ z) : 0 ≤ shift z := by
  unfold shift
  split <;> positivity

theorem residual (hz : 0 ≤ z) (hu : z ≤ 1) (hj : 0 ≤ j) (hv : 0 ≤ v) :
    0 ≤ z^2 + (1/5-z)*v + (1/5+z)*(1+z)*j +
      shift z*(v^2-(1-z)*v)/(4*(j+1+shift z)) - (1+z)^2*j*shift z/4 := by
  unfold shift
  split
  · next h =>
    simp only [zero_mul, zero_div, add_zero, mul_zero, sub_zero]
    have : 0 ≤ 1/5-z := sub_nonneg.mpr h
    positivity
  · next h => exact residual_large (le_of_not_ge h) hu hj rfl v

end Lieb.Deletion
