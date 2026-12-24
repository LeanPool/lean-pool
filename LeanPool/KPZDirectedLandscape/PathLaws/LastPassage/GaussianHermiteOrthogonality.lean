/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Gaussian-weighted integrability for probabilists' Hermite polynomials. -/

@[expose] public section

open MeasureTheory Polynomial

namespace PathLaws

/-- Polynomial Gaussian integrability, from `integrable_rpow_mul_exp_neg_mul_sq`. -/
theorem integrable_polynomial_mul_standard_gaussian (p : Polynomial ℝ) :
    Integrable (fun x : ℝ => p.eval x * Real.exp (-(x ^ 2 / 2))) := by
  -- Reduce to monomials, whose Gaussian moments are integrable.
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    convert hp.add hq using 1; ext x; simp [add_mul]
  | monomial n a =>
    have h := integrable_rpow_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)
      (s := (n : ℝ)) (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
    have h' : Integrable (fun x : ℝ => x ^ n * Real.exp (-(x ^ 2 / 2))) := by
      convert h using 1; ext x; simp only [Real.rpow_natCast]; congr 2; ring
    simpa only [Polynomial.eval_monomial, mul_assoc] using h'.const_mul a

/-- Integrability of the weighted Hermite product, as used in Adler–van Moerbeke §7.1. -/
theorem integrable_hermite_mul_hermite_gaussian (m n : ℕ) :
    Integrable (fun x : ℝ => aeval x (hermite m) * aeval x (hermite n) *
      Real.exp (-(x ^ 2 / 2))) := by
  -- The product of the two Hermite modes is a real polynomial.
  simpa only [Polynomial.eval_mul, Polynomial.eval_map, Polynomial.eval₂_at_apply,
    Polynomial.aeval_def] using
      integrable_polynomial_mul_standard_gaussian
        ((hermite m).map (algebraMap ℤ ℝ) * (hermite n).map (algebraMap ℤ ℝ))


/-- Gaussian integration by parts for polynomials, from
`MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable`. -/
theorem integral_polynomial_derivative_mul_standard_gaussian (p : Polynomial ℝ) :
    Integrable (fun x : ℝ => p.derivative.eval x * Real.exp (-(x ^ 2 / 2))) ∧
    Integrable (fun x : ℝ => x * p.eval x * Real.exp (-(x ^ 2 / 2))) ∧
    (∫ x : ℝ, p.derivative.eval x * Real.exp (-(x ^ 2 / 2))) =
      ∫ x : ℝ, x * p.eval x * Real.exp (-(x ^ 2 / 2)) := by
  -- Gaussian moment bounds give all three integrability hypotheses of improper integration by
  -- parts.
  have hp := integrable_polynomial_mul_standard_gaussian p
  have hd := integrable_polynomial_mul_standard_gaussian p.derivative
  have hx : Integrable (fun x : ℝ => x * p.eval x * Real.exp (-(x ^ 2 / 2))) := by
    convert integrable_polynomial_mul_standard_gaussian (X * p) using 1
    ext x
    simp [Polynomial.eval_mul]
  refine ⟨hd, hx, ?_⟩
  have hv : ∀ x : ℝ, HasDerivAt (fun y : ℝ => Real.exp (-(y ^ 2 / 2)))
      (-x * Real.exp (-(x ^ 2 / 2))) x := by
    intro x
    convert (((hasDerivAt_id x).pow 2).div_const 2).neg.exp using 1 <;> simp only [id_eq,
      Pi.pow_apply, Pi.neg_apply]; ring
  have hi : Integrable (fun x : ℝ => p.eval x * (-x * Real.exp (-(x ^ 2 / 2)))) := by
    convert hx.neg using 1; ext x; simp only [Pi.neg_apply]; ring
  -- The integrable-product version of improper integration by parts includes the boundary limits.
  have h := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x : ℝ => p.eval x) (u' := fun x => p.derivative.eval x)
    (v := fun x : ℝ => Real.exp (-(x ^ 2 / 2)))
    (v' := fun x => -x * Real.exp (-(x ^ 2 / 2)))
    (fun x _ => p.hasDerivAt x) (fun x _ => hv x) hi hd hp
  have heq : (fun x : ℝ => p.eval x * (-x * Real.exp (-(x ^ 2 / 2)))) =
      -(fun x : ℝ => x * p.eval x * Real.exp (-(x ^ 2 / 2))) := by
    ext x; simp only [Pi.neg_apply]; ring
  rw [heq] at h
  change (∫ x : ℝ, -(x * p.eval x * Real.exp (-(x ^ 2 / 2)))) = _ at h
  rw [integral_neg] at h
  exact neg_injective h.symm


/-- Transfer a Gaussian-weighted derivative between two polynomials, using
`PathLaws.integral_polynomial_derivative_mul_standard_gaussian`. -/
theorem integral_polynomial_gaussian_transfer (p q : Polynomial ℝ) :
    Integrable (fun x : ℝ => p.eval x * (x * q.eval x - q.derivative.eval x) *
      Real.exp (-(x ^ 2 / 2))) ∧
    Integrable (fun x : ℝ => p.derivative.eval x * q.eval x *
      Real.exp (-(x ^ 2 / 2))) ∧
    (∫ x : ℝ, p.eval x * (x * q.eval x - q.derivative.eval x) *
      Real.exp (-(x ^ 2 / 2))) =
    ∫ x : ℝ, p.derivative.eval x * q.eval x * Real.exp (-(x ^ 2 / 2)) := by
  -- All terms are polynomial Gaussian moments.
  have ha : Integrable (fun x : ℝ => p.derivative.eval x * q.eval x *
      Real.exp (-(x ^ 2 / 2))) := by
    convert integrable_polynomial_mul_standard_gaussian (p.derivative * q) using 1
    ext x
    simp
  have hb : Integrable (fun x : ℝ => p.eval x * q.derivative.eval x *
      Real.exp (-(x ^ 2 / 2))) := by
    convert integrable_polynomial_mul_standard_gaussian (p * q.derivative) using 1
    ext x
    simp
  have hc : Integrable (fun x : ℝ => x * (p * q).eval x *
      Real.exp (-(x ^ 2 / 2))) :=
    (integral_polynomial_derivative_mul_standard_gaussian (p * q)).2.1
  have hsub : Integrable (fun x : ℝ => p.eval x * (x * q.eval x - q.derivative.eval x) *
      Real.exp (-(x ^ 2 / 2))) := by
    convert hc.sub hb using 1
    ext x
    simp only [Pi.sub_apply, Polynomial.eval_mul]
    ring
  refine ⟨hsub, ha, ?_⟩
  -- Apply the derivative identity to the product and rearrange its two terms.
  have h := (integral_polynomial_derivative_mul_standard_gaussian (p * q)).2.2
  have hfun : (fun x : ℝ => (p * q).derivative.eval x * Real.exp (-(x ^ 2 / 2))) =
      (fun x : ℝ => p.derivative.eval x * q.eval x * Real.exp (-(x ^ 2 / 2))) +
      (fun x : ℝ => p.eval x * q.derivative.eval x * Real.exp (-(x ^ 2 / 2))) := by
    ext x
    simp only [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, Pi.add_apply]
    ring
  rw [hfun] at h
  change (∫ x : ℝ, p.derivative.eval x * q.eval x * Real.exp (-(x ^ 2 / 2)) +
      p.eval x * q.derivative.eval x * Real.exp (-(x ^ 2 / 2))) = _ at h
  rw [integral_add ha hb] at h
  have hfun' : (fun x : ℝ => p.eval x * (x * q.eval x - q.derivative.eval x) *
      Real.exp (-(x ^ 2 / 2))) =
      (fun x : ℝ => x * (p * q).eval x * Real.exp (-(x ^ 2 / 2))) -
      (fun x : ℝ => p.eval x * q.derivative.eval x * Real.exp (-(x ^ 2 / 2))) := by
    ext x
    simp only [Pi.sub_apply, Polynomial.eval_mul]
    ring
  rw [hfun']
  change (∫ x : ℝ, x * (p * q).eval x * Real.exp (-(x ^ 2 / 2)) -
      p.eval x * q.derivative.eval x * Real.exp (-(x ^ 2 / 2))) = _
  rw [integral_sub hc hb]
  linarith


/-- Repeated Gaussian integration by parts against the probabilists' Hermite polynomial,
using `Polynomial.hermite_succ` and `PathLaws.integral_polynomial_gaussian_transfer`. -/
theorem integral_polynomial_mul_hermite_gaussian (p : Polynomial ℝ) (n : ℕ) :
    Integrable (fun x : ℝ => p.eval x * aeval x (hermite n) *
      Real.exp (-(x ^ 2 / 2))) ∧
    Integrable (fun x : ℝ => ((Polynomial.derivative^[n]) p).eval x *
      Real.exp (-(x ^ 2 / 2))) ∧
    (∫ x : ℝ, p.eval x * aeval x (hermite n) * Real.exp (-(x ^ 2 / 2))) =
    ∫ x : ℝ, ((Polynomial.derivative^[n]) p).eval x * Real.exp (-(x ^ 2 / 2)) := by
  -- Polynomial Gaussian moments supply integrability on both sides.
  have hi : Integrable (fun x : ℝ => p.eval x * aeval x (hermite n) *
      Real.exp (-(x ^ 2 / 2))) := by
    convert integrable_polynomial_mul_standard_gaussian
      (p * (hermite n).map (algebraMap ℤ ℝ)) using 1
    ext x
    simp [Polynomial.aeval_def, ← Polynomial.eval₂_eq_eval_map]
  refine ⟨hi, integrable_polynomial_mul_standard_gaussian _, ?_⟩
  clear hi
  -- Each Hermite recurrence transfers one derivative to the polynomial factor.
  induction n generalizing p with
  | zero => simp [hermite_zero]
  | succ n ih =>
    have h := (integral_polynomial_gaussian_transfer p
      ((hermite n).map (algebraMap ℤ ℝ))).2.2
    have hrec (x : ℝ) : aeval x (hermite (n + 1)) =
        x * ((hermite n).map (algebraMap ℤ ℝ)).eval x -
          ((hermite n).map (algebraMap ℤ ℝ)).derivative.eval x := by
      simp [hermite_succ, Polynomial.aeval_def, Polynomial.derivative_map, ←
        Polynomial.eval₂_eq_eval_map]
    simp_rw [hrec] at ⊢
    rw [h]
    simpa only [Polynomial.eval_map, Polynomial.eval₂_at_apply, Polynomial.aeval_def,
      Function.iterate_succ_apply] using ih p.derivative


/-- Hermite modes of lower degree have zero Gaussian inner product with higher modes,
by `PathLaws.integral_polynomial_mul_hermite_gaussian` and `Polynomial.degree_hermite`. -/
theorem integral_hermite_mul_hermite_gaussian_of_lt {m n : ℕ} (hmn : m < n) :
    Integrable (fun x : ℝ => aeval x (hermite m) * aeval x (hermite n) *
      Real.exp (-(x ^ 2 / 2))) ∧
    (∫ x : ℝ, aeval x (hermite m) * aeval x (hermite n) *
      Real.exp (-(x ^ 2 / 2))) = 0 := by
  -- The n-th derivative vanishes because the first Hermite polynomial has degree m.
  refine ⟨integrable_hermite_mul_hermite_gaussian m n, ?_⟩
  have hdeg : ((hermite m).map (algebraMap ℤ ℝ)).natDegree < n := by
    exact (natDegree_map_le.trans_eq (natDegree_hermite (n := m))).trans_lt hmn
  have hz := iterate_derivative_eq_zero hdeg
  have h := (integral_polynomial_mul_hermite_gaussian
    ((hermite m).map (algebraMap ℤ ℝ)) n).2.2
  simpa only [Polynomial.eval_map, Polynomial.eval₂_at_apply, Polynomial.aeval_def,
    hz, Polynomial.eval_zero, zero_mul, integral_zero] using h

/-- The top derivative of the monic Hermite polynomial, from
`Polynomial.coeff_iterate_derivative` and `Polynomial.coeff_hermite_self`. -/
theorem iterate_derivative_hermite_self (n : ℕ) :
    (Polynomial.derivative^[n]) ((hermite n).map (algebraMap ℤ ℝ)) =
      C (n.factorial : ℝ) := by
  -- The constant coefficient is n!, and every positive coefficient is zero by the degree bound.
  ext k
  rw [coeff_iterate_derivative]
  cases k with
  | zero => simp [coeff_map, coeff_hermite_self, Nat.descFactorial_self]
  | succ k =>
    have h : n < k + 1 + n := by omega
    simp [coeff_map, coeff_hermite_of_lt h]

/-- The Gaussian norm of a Hermite mode, by `Polynomial.hermite_monic` and
`PathLaws.integral_polynomial_mul_hermite_gaussian`. -/
theorem integral_hermite_sq_gaussian (n : ℕ) :
    Integrable (fun x : ℝ => aeval x (hermite n) * aeval x (hermite n) *
      Real.exp (-(x ^ 2 / 2))) ∧
    (∫ x : ℝ, aeval x (hermite n) * aeval x (hermite n) *
      Real.exp (-(x ^ 2 / 2))) = (n.factorial : ℝ) * Real.sqrt (2 * Real.pi) := by
  refine ⟨integrable_hermite_mul_hermite_gaussian n n, ?_⟩
  -- Transfer all derivatives, then evaluate the standard Gaussian integral.
  have h := (integral_polynomial_mul_hermite_gaussian
    ((hermite n).map (algebraMap ℤ ℝ)) n).2.2
  simp only [iterate_derivative_hermite_self, Polynomial.eval_C,
    Polynomial.eval_map, Polynomial.aeval_def] at h
  simp only [Polynomial.aeval_def]
  rw [h, integral_const_mul]
  congr 1
  convert integral_gaussian (1 / 2 : ℝ) using 1
  all_goals congr 1; ring_nf

/-- Gaussian orthogonality of probabilists' Hermite polynomials, used in
Adler–van Moerbeke §7.1, equations (7.1)–(7.2). -/
theorem integral_hermite_mul_hermite_gaussian (m n : ℕ) :
    Integrable (fun x : ℝ => aeval x (hermite m) * aeval x (hermite n) *
      Real.exp (-(x ^ 2 / 2))) ∧
    (∫ x : ℝ, aeval x (hermite m) * aeval x (hermite n) *
      Real.exp (-(x ^ 2 / 2))) =
      if m = n then (n.factorial : ℝ) * Real.sqrt (2 * Real.pi) else 0 := by
  -- The degree comparison gives the off-diagonal cases; monicity gives the diagonal norm.
  refine ⟨integrable_hermite_mul_hermite_gaussian m n, ?_⟩
  rcases lt_trichotomy m n with h | h | h
  · simp [ne_of_lt h, (integral_hermite_mul_hermite_gaussian_of_lt h).2]
  · subst m
    simpa using (integral_hermite_sq_gaussian n).2
  · have heq : (fun x : ℝ => aeval x (hermite m) * aeval x (hermite n) *
        Real.exp (-(x ^ 2 / 2))) =
        (fun x : ℝ => aeval x (hermite n) * aeval x (hermite m) *
        Real.exp (-(x ^ 2 / 2))) := by
      ext x
      ring
    rw [heq, (integral_hermite_mul_hermite_gaussian_of_lt h).2]
    simp [ne_of_gt h]

end PathLaws
