/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Law.Odds
public import LeanPool.C182DirectionalRank.Fredholm.FiniteDeterminant

/-! The finite spectral Bernoulli polynomial, in the factorial (shifted) basis.
The identity applies to arbitrary truncations of an infinite spectrum. -/

@[expose] public section
noncomputable section
open Finset Polynomial C182Fredholm
namespace C182Law
variable {I : Type*}
/-- The finite factorial-moment polynomial formed from the mode occupation parameters. -/
def factorialPoly (x : I → ℝ) (s : Finset I) : ℂ[X] :=
  ∏ i ∈ s, (1 + X * C (x i : ℂ))
theorem finite_trial_polynomial (q x : I → ℝ) (hx : ∀ i, (1 + q i) * x i = q i)
    (s : Finset I) :
    (∑ t ∈ s.powerset, C (monoWt q t : ℂ) * (1 + X)^t.card) =
      C ((∏ i ∈ s, (1 + q i) : ℝ) : ℂ) * factorialPoly x s := by
  classical
  have h (i : I) : (1 + C (q i : ℂ)*(1+X)) =
      C ((1+q i : ℝ):ℂ) * (1+X*C (x i : ℂ)) := by
    have e : C ((1+q i : ℝ):ℂ)*C (x i:ℂ) = (C (q i:ℂ) : ℂ[X]) := by
      rw [←map_mul,←Complex.ofReal_mul,hx]
    calc
      _ = C ((1+q i:ℝ):ℂ) + X*C (q i:ℂ) := by
        simp only [Complex.ofReal_add,Complex.ofReal_one, map_add,map_one];ring
      _ = _ := by rw [←e];ring
  have L := (Finset.prod_one_add (f:=fun i => C (q i : ℂ) * (1+(X : ℂ[X]))) s).symm
  simpa only [Finset.prod_mul_distrib,Finset.prod_const,←map_prod,← Complex.ofReal_prod,
    monoWt, h, factorialPoly] using L
theorem finite_trial_moment (q x : I → ℝ) (hx : ∀ i, (1 + q i) * x i = q i)
    (s : Finset I) (k : ℕ) :
    ∑ t ∈ s.powerset, (t.card.choose k:ℝ)*monoWt q t =
      (∏ i ∈ s, (1+q i)) * ((factorialPoly x s).coeff k).re := by
  have h := congrArg (fun p : ℂ[X] => (p.coeff k).re) (finite_trial_polynomial q x hx s)
  simp only [Polynomial.finsetSum_coeff,coeff_C_mul,coeff_one_add_X_pow,
    Complex.re_sum, Complex.mul_re, Complex.natCast_re,Complex.natCast_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero,sub_zero] at h
  simpa only [mul_comm] using h
theorem detPoly_diagonal [DecidableEq I] (x : I → ℝ) (s : Finset I) :
    detPolynomial (Matrix.diagonal (fun i : s => (x i.val:ℂ))) = factorialPoly x s := by
  classical
  have eq : (1 + (X : ℂ[X]) • (Matrix.diagonal (fun i : s => (x i.val:ℂ))).map C) =
      Matrix.diagonal (fun i : s => 1+X*C (x i.val:ℂ)) := by
    ext i j
    by_cases h : i=j <;> simp [h]
  rw [detPolynomial,eq,Matrix.det_diagonal]
  exact Finset.prod_coe_sort s (fun i => 1+X*C (x i:ℂ))
end C182Law
