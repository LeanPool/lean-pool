/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# One-dimensional integration for the radial polynomials

Here d is radial degree and k + 1 is angular order. We integrate polynomials
over the actual interval, including at the removable endpoint singularities.
-/

@[expose] public section
noncomputable section
open Polynomial
namespace ForgetDB.Harmonics.Angular

/-- The polynomial `1 - X^2` giving squared latitude radius as a function of height. -/
def v : ℝ[X] := 1 - X ^ 2

/-- The integral of a polynomial over the full height interval from -1 to 1. -/
def I (p : ℝ[X]) : ℝ := ∫ z in (-1 : ℝ)..1, p.eval z

theorem I_add (p q : ℝ[X]) : I (p + q) = I p + I q := by
  simp only [I, eval_add]
  exact intervalIntegral.integral_add (p.differentiable.continuous.intervalIntegrable _ _)
    (q.differentiable.continuous.intervalIntegrable _ _)

theorem I_sub (p q : ℝ[X]) : I (p - q) = I p - I q := by
  simp only [I, eval_sub]
  exact intervalIntegral.integral_sub (p.differentiable.continuous.intervalIntegrable _ _)
    (q.differentiable.continuous.intervalIntegrable _ _)

theorem I_const (r : ℝ) (p : ℝ[X]) : I (C r * p) = r * I p := by
  simp only [I, eval_mul, eval_C]
  exact intervalIntegral.integral_const_mul _ _

theorem I_derivative (p : ℝ[X]) : I p.derivative = p.eval 1 - p.eval (-1) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => p.hasDerivAt z)
    (p.derivative.differentiable.continuous.intervalIntegrable _ _)

theorem I_boundary (p : ℝ[X]) : I (v * p).derivative = 0 := by
  rw [I_derivative]
  norm_num [v]

theorem derivative_v : v.derivative = -2 * X := by
  unfold v
  rw [derivative_sub, derivative_one, derivative_pow, derivative_X]
  norm_num
  simp only [map_ofNat]

/-- All coefficients of degrees at least d vanish. At d = 0 only the zero
polynomial qualifies. -/
def Below (d : ℕ) (p : ℝ[X]) : Prop := ∀ j, d ≤ j → p.coeff j = 0

/-- The Euler operator `X d/dX`, which multiplies each coefficient by its degree. -/
def euler (q : ℝ[X]) : ℝ[X] := X * q.derivative

theorem coeff_euler (q : ℝ[X]) (j : ℕ) : (euler q).coeff j = j * q.coeff j := by
  cases j with
  | zero => simp [euler]
  | succ j =>
    rw [euler, coeff_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]

theorem Below.euler_remainder {q : ℝ[X]} {d : ℕ} (h : Below (d + 1) q) :
    Below d (euler q - C (d : ℝ) * q) := by
  intro j hj
  rw [coeff_sub, coeff_euler, coeff_C_mul]
  rcases hj.eq_or_lt with rfl | hlt
  · exact sub_self _
  · rw [h j hlt]
    ring

/-- Orthogonality and normalization conditions on a radial polynomial. -/
structure Orthogonal (d k : ℕ) (q : ℝ[X]) : Prop where
  degree : Below (d + 1) q
  lower : ∀ r, Below d r → I (v ^ (k + 1) * q * r) = 0

/-- Weighted square norm before the angular average. -/
def radial (m : ℕ) (q : ℝ[X]) : ℝ := I (v ^ m * q ^ 2)

/-- The derivative used in the proof, with its lower-degree remainder
left as a single polynomial factor. -/
theorem radial_derivative (d k : ℕ) (q : ℝ[X]) :
    (v * (X * v ^ k * q ^ 2)).derivative =
      C (2 * ((d : ℝ) + (k : ℝ) + 1) + 1) * (v ^ (k + 1) * q ^ 2) -
      C (2 * ((k : ℝ) + 1)) * (v ^ k * q ^ 2) +
      C 2 * (v ^ (k + 1) * q * (euler q - C (d : ℝ) * q)) := by
  have he : v * (X * v ^ k * q ^ 2) = X * v ^ (k + 1) * q ^ 2 := by rw [pow_succ]; ring
  rw [he, derivative_mul, derivative_mul, derivative_pow_succ, derivative_pow, derivative_X,
    derivative_v]
  simp only [euler, pow_succ v k, map_add, map_mul, map_one, map_ofNat]
  norm_num
  simp only [map_ofNat]
  unfold v
  ring

/-- Central integral identity, before imposing any normalization. -/
theorem Orthogonal.integral {d k : ℕ} {q : ℝ[X]} (h : Orthogonal d k q) :
    2 * ((k : ℝ) + 1) * radial k q =
      (2 * ((d : ℝ) + (k : ℝ) + 1) + 1) * radial (k + 1) q := by
  have hz := I_boundary (X * v ^ k * q ^ 2)
  rw [radial_derivative d k q, I_add, I_sub, I_const, I_const, I_const,
    h.lower _ h.degree.euler_remainder] at hz
  unfold radial
  linarith

end ForgetDB.Harmonics.Angular
