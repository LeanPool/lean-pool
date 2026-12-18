/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Bound

/-!
# Polynomial approximation in the logarithmic variable

An affine multiple of exp(i u/Y) with coefficients of size Y^A admits
a degree A+2 approximation on the required fixed interval. For i=0 the
formula is exact with arbitrary coefficients.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Polynomial

variable {N A i : ℕ} {Y u a b : ℝ}

/-- The degree A+1 truncation of exp(y u) as a polynomial in u. -/
def expPoly (A : ℕ) (y : ℝ) : ℝ[X] :=
  ∑ j ∈ range (A + 2), C (y ^ j / j.factorial) * X ^ j

theorem expPoly_degree (A : ℕ) (y : ℝ) : (expPoly A y).natDegree ≤ A + 1 := by
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_X_pow]
  exact Nat.le_of_lt_succ (mem_range.mp hj)

theorem expPoly_eval (A : ℕ) (y u : ℝ) :
    (expPoly A y).eval u = ∑ j ∈ range (A + 2), (y * u) ^ j / j.factorial := by
  rw [expPoly, eval_finsetSum]
  refine sum_congr rfl fun j _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, mul_pow, div_mul_eq_mul_div]

theorem expPoly_zero (A : ℕ) (u : ℝ) : (expPoly A 0).eval u = 1 := by
  rw [expPoly_eval, zero_mul, sum_eq_single 0]
  · simp
  · exact fun j _ hj => by simp [zero_pow hj]
  · simp

/-- Product of an affine polynomial and the truncated exponential. -/
def affineExpPoly (A : ℕ) (a b y : ℝ) : ℝ[X] := (C a + C b * X) * expPoly A y

theorem affineExpPoly_degree (A : ℕ) (a b y : ℝ) :
    (affineExpPoly A a b y).natDegree ≤ A + 2 := by
  have h : (C a + C b * X).natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans ?_
    exact max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
  refine natDegree_mul_le.trans ((Nat.add_le_add h (expPoly_degree _ _)).trans ?_)
  omega

theorem affineExpPoly_eval (A : ℕ) (a b y u : ℝ) :
    (affineExpPoly A a b y).eval u = (a + b * u) * (expPoly A y).eval u := by
  simp only [affineExpPoly, eval_mul, eval_add, eval_C, eval_X]

/-- A fixed bound for the Taylor error on one chart term. -/
def expPolyCost (N A : ℕ) : ℝ :=
  (1 + ((A + 3 : ℕ) : ℝ)) * ((N : ℝ) * ((A + 3 : ℕ) : ℝ)) ^ (A + 2) *
    (((A + 2).succ : ℕ) / (((A + 2).factorial : ℝ) * (A + 2 : ℕ)))

theorem expPolyCost_nonneg (N A : ℕ) : 0 ≤ expPolyCost N A := by
  unfold expPolyCost
  positivity

theorem affineExp_error (hY : 1 ≤ Y) (hN : (N : ℝ) * ((A + 3 : ℕ) : ℝ) ≤ Y)
    (hi : i ≤ N) (ha : i ≠ 0 → |a| ≤ Y ^ A) (hb : i ≠ 0 → |b| ≤ Y ^ A)
    (hu : |u| ≤ ((A + 3 : ℕ) : ℝ)) :
    |(a + b * u) * Real.exp ((i : ℝ) / Y * u) -
      (affineExpPoly A a b ((i : ℝ) / Y)).eval u| ≤ expPolyCost N A := by
  rw [affineExpPoly_eval]
  by_cases hz : i = 0
  · subst i
    simpa only [Nat.cast_zero, zero_div, zero_mul, Real.exp_zero, expPoly_zero,
      sub_self, abs_zero] using expPolyCost_nonneg N A
  have hY₀ : 0 < Y := by linarith
  let M : ℝ := ((A + 3 : ℕ) : ℝ)
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hv : |(i : ℝ) / Y * u| ≤ (N : ℝ) * M / Y := by
    rw [div_mul_eq_mul_div, abs_div, abs_of_pos hY₀, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg _)]
    exact div_le_div_of_nonneg_right (mul_le_mul (Nat.cast_le.mpr hi) hu
      (abs_nonneg _) (Nat.cast_nonneg _)) hY₀.le
  have h₁ : |(i : ℝ) / Y * u| ≤ 1 := hv.trans ((div_le_one hY₀).mpr hN)
  have hcoef : |a + b * u| ≤ (1 + M) * Y ^ A := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, add_mul, one_mul, mul_comm M]
    exact add_le_add (ha hz) (mul_le_mul (hb hz) hu (abs_nonneg _) (by positivity))
  have hpow : Y ^ A * |(i : ℝ) / Y * u| ^ (A + 2) ≤ ((N : ℝ) * M) ^ (A + 2) := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hv (A + 2))
      (by positivity)).trans ?_
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hY (by omega)) (by positivity)
  rw [← mul_sub, abs_mul, expPoly_eval]
  refine (mul_le_mul hcoef (Real.exp_bound h₁ (show 0 < A + 2 by omega))
    (abs_nonneg _) (by positivity)).trans ?_
  rw [← mul_assoc, mul_assoc (1 + M)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity))
    (by positivity)

end Chowla.PrimeTwist.Spectrum
