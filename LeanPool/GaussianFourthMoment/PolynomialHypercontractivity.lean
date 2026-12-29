/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

/- Ported from PaperLib, release v4.36.0.
https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Probability/Malliavin/IsonormalChaos/PolynomialHypercontractivity.lean
-/

public import LeanPool.GaussianFourthMoment.Hypercontractivity
public import Mathlib.RingTheory.Polynomial.Hermite.Basic

import TauCeti.Probability.Distributions.Gaussian.Hermite.Basis
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
import TauCeti.RingTheory.Polynomial.Hermite.Real

/-!
# The Mehler semigroup on Hermite polynomials

This file proves that the probabilists' Hermite polynomials are eigenfunctions of the
one-dimensional Mehler semigroup `TauCeti.Probability.mehler`.

## Main declarations

* `ProbabilityTheory.mehler_aeval_hermite`: the Mehler semigroup at time `0 ≤ t` multiplies the
  `n`-th Hermite polynomial by `exp (-n * t)`.
-/

public section

noncomputable section

open MeasureTheory MvPolynomial Polynomial ProbabilityTheory Real
open scoped ENNReal NNReal

namespace ProbabilityTheory

section MehlerHermite

private lemma mehler_aeval_hermite_pair (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∀ x : ℝ, TauCeti.Probability.mehler t (fun y ↦ aeval y (hermite n)) x =
        Real.exp (-(n : ℝ) * t) * aeval x (hermite n)) ∧
      (∀ x : ℝ, TauCeti.Probability.mehler t (fun y ↦ aeval y (hermite (n + 1))) x =
        Real.exp (-((n + 1 : ℕ) : ℝ) * t) * aeval x (hermite (n + 1))) := by
  induction n with
  | zero =>
    refine ⟨fun x ↦ by simp, fun x ↦ ?_⟩
    rw [show (fun y : ℝ ↦ aeval y (hermite (0 + 1))) = id from funext fun y ↦ by simp,
      TauCeti.Probability.mehler_id]
    simp
  | succ n ih =>
    refine ⟨ih.2, fun x ↦ ?_⟩
    set a : ℝ := Real.exp (-t)
    set b : ℝ := Real.sqrt (1 - Real.exp (-2 * t))
    have ht1 : 0 ≤ 1 - Real.exp (-2 * t) := by
      linarith [Real.exp_le_one_iff.mpr (by linarith : -2 * t ≤ 0)]
    have hab : a ^ 2 + b ^ 2 = 1 := by
      have ha2 : a ^ 2 = Real.exp (-2 * t) := by
        dsimp only [a]; rw [sq, ← Real.exp_add]; congr 1; ring
      linarith [Real.sq_sqrt ht1]
    let P_aff (m : ℕ) : ℝ[X] :=
      (TauCeti.hermiteℝ m).comp (Polynomial.C (a * x) + Polynomial.C b * Polynomial.X)
    have hq_int : ∀ m : ℕ,
        Integrable (fun y ↦ aeval (a * x + b * y) (hermite m)) (gaussianReal 0 1) := fun m ↦
      (TauCeti.integrable_eval_of_forall_integrable_pow
        (fun k ↦ TauCeti.integrable_pow_gaussianReal 0 1 k) (P_aff m)).congr
        (Filter.Eventually.of_forall fun y ↦ by simp [P_aff, TauCeti.eval_hermiteℝ])
    let q : ℝ → ℝ := fun y ↦ aeval (a * x + b * y) (hermite (n + 1))
    have hyq_int : Integrable (fun y ↦ y * q y) (gaussianReal 0 1) :=
      (TauCeti.integrable_eval_of_forall_integrable_pow
        (fun k ↦ TauCeti.integrable_pow_gaussianReal 0 1 k) (Polynomial.X * P_aff (n + 1))).congr
        (Filter.Eventually.of_forall fun y ↦ by simp [P_aff, q, TauCeti.eval_hermiteℝ])
    have hq_deriv : ∀ y : ℝ, HasDerivAt q
        (((n + 1 : ℕ) : ℝ) * b * aeval (a * x + b * y) (hermite n)) y := fun y ↦ by
      have haff : HasDerivAt (fun y : ℝ ↦ a * x + b * y) b y := by
        simpa using ((hasDerivAt_id y).const_mul b).const_add (a * x)
      refine (((hermite (n + 1)).hasDerivAt_aeval (a * x + b * y)).comp y haff).congr_deriv ?_
      rw [Polynomial.derivative_hermite_add_one]
      simp only [Nat.cast_add, Nat.cast_one, map_add, map_mul, map_natCast, map_one]
      ring
    have hderiv_eq : deriv q = fun y ↦ ((n + 1 : ℕ) : ℝ) * b * aeval (a * x + b * y) (hermite n) :=
      funext fun y ↦ (hq_deriv y).deriv
    have hibp : ∫ y, y * q y ∂(gaussianReal 0 1) =
        ((n + 1 : ℕ) : ℝ) * b * TauCeti.Probability.mehler t (fun z ↦ aeval z (hermite n)) x := by
      rw [TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal q
        (fun y ↦ (hq_deriv y).differentiableAt) hyq_int
        (by rw [hderiv_eq]; exact (hq_int n).const_mul _),
        hderiv_eq, integral_const_mul, TauCeti.Probability.mehler_def]
    have hrec_fn : (fun y ↦ aeval (a * x + b * y) (hermite (n + 1 + 1))) = fun y ↦
        (a * x) * q y + b * (y * q y) - ((n + 1 : ℕ) : ℝ) * aeval (a * x + b * y) (hermite n) :=
      funext fun y ↦ by
        rw [show n + 1 + 1 = n + 2 from rfl, Polynomial.hermite_add_two]
        simp only [q, map_sub, map_mul, Polynomial.aeval_X, map_add, map_natCast,
          map_one, Nat.cast_add, Nat.cast_one]
        ring_nf
    have h12 : Integrable (fun y ↦ (a * x) * q y + b * (y * q y)) (gaussianReal 0 1) :=
      ((hq_int (n + 1)).const_mul (a * x)).add (hyq_int.const_mul b)
    rw [TauCeti.Probability.mehler_def, hrec_fn, integral_sub h12 ((hq_int n).const_mul _),
      integral_add ((hq_int (n + 1)).const_mul (a * x)) (hyq_int.const_mul b),
      integral_const_mul, integral_const_mul, integral_const_mul, hibp,
      show ∫ y, q y ∂(gaussianReal 0 1) =
        TauCeti.Probability.mehler t (fun z ↦ aeval z (hermite (n + 1))) x by
        dsimp only [q, a, b]; rw [TauCeti.Probability.mehler_def],
      show ∫ y, aeval (a * x + b * y) (hermite n) ∂(gaussianReal 0 1) =
        TauCeti.Probability.mehler t (fun z ↦ aeval z (hermite n)) x by
        dsimp only [a, b]; rw [TauCeti.Probability.mehler_def],
      ih.2 x, ih.1 x]
    have hexp1 : Real.exp (-((n + 1 + 1 : ℕ) : ℝ) * t) = a * Real.exp (-((n + 1 : ℕ) : ℝ) * t) := by
      dsimp only [a]; rw [← Real.exp_add]; congr 1; push_cast; ring
    have hexp2 : Real.exp (-((n + 1 + 1 : ℕ) : ℝ) * t) = a ^ 2 * Real.exp (-(n : ℝ) * t) := by
      dsimp only [a]; rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
    have hx_rec : aeval x (hermite (n + 1 + 1)) =
        x * aeval x (hermite (n + 1)) - ((n + 1 : ℕ) : ℝ) * aeval x (hermite n) := by
      rw [show n + 1 + 1 = n + 2 from rfl, Polynomial.hermite_add_two]
      simp only [map_sub, map_mul, Polynomial.aeval_X, map_add, map_natCast,
        map_one, Nat.cast_add, Nat.cast_one]
    rw [hx_rec]
    linear_combination
      (x * aeval x (hermite (n + 1))) * hexp1.symm +
        ((n + 1 : ℕ) : ℝ) * aeval x (hermite n) * Real.exp (-(n : ℝ) * t) * hab +
        ((n + 1 : ℕ) : ℝ) * aeval x (hermite n) * hexp2

/-- Eigenfunction action of the 1D Mehler semigroup `TauCeti.Probability.mehler t` (`0 ≤ t`) on
probabilists' Hermite polynomials `Polynomial.hermite n`. -/
theorem mehler_aeval_hermite (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    TauCeti.Probability.mehler t (fun y ↦ aeval y (hermite n)) x =
      Real.exp (-(n : ℝ) * t) * aeval x (hermite n) :=
  (mehler_aeval_hermite_pair n ht).1 x

end MehlerHermite

end ProbabilityTheory
