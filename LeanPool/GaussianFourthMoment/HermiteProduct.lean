/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

/- Ported from PaperLib, release v4.36.0.
https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Probability/Malliavin/IsonormalChaos/HermiteProduct.lean
-/

public import LeanPool.GaussianFourthMoment.DerivativeSkorokhod
public import Mathlib.RingTheory.Polynomial.Hermite.Basic

import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality
import TauCeti.RingTheory.Polynomial.Hermite.Derivative

/-!
# Integrals of products of three Hermite polynomials

This file computes the integral of a product of three Hermite polynomials under the standard
Gaussian measure on `ℝ`, and reduces the corresponding integral of normalized Hermite functions in
several variables to the one-dimensional case.

## Main declarations

* `ProbabilityTheory.integral_hermite_mul_hermite_mul_hermite_gaussianReal`: the one-dimensional
  integral, in terms of factorials.
* `ProbabilityTheory.hermiteTripleCoeff`,
  `ProbabilityTheory.eq_sub_add_of_hermiteTripleCoeff_ne_zero`: the normalized integral, and a
  condition on the degrees when it is nonzero.
* `ProbabilityTheory.integral_hermitePiFun_mul_mul`: the integral in several variables is the
  product over the coordinates of the normalized one-dimensional integrals.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Polynomial
open scoped ENNReal NNReal

namespace ProbabilityTheory

local notation "γ[" ι "]" => Measure.pi (fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ))

/-! ### 1. One-Dimensional Triple-Product Gaussian Hermite Integrals -/

section OneDimTriple

private lemma integral_aeval_mul_hermite_succ_gaussianReal (p : ℤ[X]) (k : ℕ) :
    (∫ x : ℝ, aeval x p * aeval x (hermite (k + 1)) ∂(gaussianReal 0 1)) =
      ∫ x : ℝ, aeval x (derivative p) * aeval x (hermite k) ∂(gaussianReal 0 1) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  have hlhs : (fun x : ℝ ↦ gaussianPDFReal 0 1 x * (aeval x p * aeval x (hermite (k + 1)))) =
      fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
        (aeval x p * aeval x (hermite (k + 1)) * Real.exp (-(x ^ 2 / 2))) := by
    ext x; rw [TauCeti.Probability.gaussianPDFReal_zero_one]; ring
  have hrhs :
      (fun x : ℝ ↦ gaussianPDFReal 0 1 x * (aeval x (derivative p) * aeval x (hermite k))) =
        fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
          (aeval x (derivative p) * aeval x (hermite k) * Real.exp (-(x ^ 2 / 2))) := by
    ext x; rw [TauCeti.Probability.gaussianPDFReal_zero_one]; ring
  rw [hlhs, hrhs, integral_const_mul, integral_const_mul,
    TauCeti.integral_aeval_mul_hermite_succ]

private lemma integrable_hermite_triple_gaussianReal (m n k : ℕ) :
    Integrable
      (fun x : ℝ ↦ aeval x (hermite m) * aeval x (hermite n) * aeval x (hermite k))
      (gaussianReal 0 1) := by
  have heq :
      (fun x : ℝ ↦ aeval x (hermite m) * aeval x (hermite n) * aeval x (hermite k)) =
        fun x : ℝ ↦ ((hermite m * hermite n * hermite k).map (algebraMap ℤ ℝ)).eval x := by
    ext x
    simp [Polynomial.aeval_def, Polynomial.eval_map]
  rw [heq]
  exact (TauCeti.memLp_eval_gaussianReal 0 1 _ ENNReal.ofNat_ne_top).integrable one_le_two

private lemma integral_hermite_triple_step (m n k : ℕ) :
    (∫ x : ℝ, aeval x (hermite m) * aeval x (hermite n) * aeval x (hermite (k + 1))
      ∂(gaussianReal 0 1)) =
      (m : ℝ) * (∫ x : ℝ, aeval x (hermite (m - 1)) * aeval x (hermite n) * aeval x (hermite k)
        ∂(gaussianReal 0 1)) +
      (n : ℝ) * (∫ x : ℝ, aeval x (hermite m) * aeval x (hermite (n - 1)) * aeval x (hermite k)
        ∂(gaussianReal 0 1)) := by
  have hrew :
      (fun x : ℝ ↦ aeval x (hermite m) * aeval x (hermite n) * aeval x (hermite (k + 1))) =
        fun x : ℝ ↦ aeval x (hermite m * hermite n) * aeval x (hermite (k + 1)) := by
    ext x; rw [map_mul]
  rw [hrew, integral_aeval_mul_hermite_succ_gaussianReal]
  have hder : (fun x : ℝ ↦ aeval x (derivative (hermite m * hermite n)) * aeval x (hermite k)) =
      fun x : ℝ ↦
        (m : ℝ) * (aeval x (hermite (m - 1)) * aeval x (hermite n) * aeval x (hermite k)) +
        (n : ℝ) * (aeval x (hermite m) * aeval x (hermite (n - 1)) * aeval x (hermite k)) := by
    ext x
    rw [derivative_mul, Polynomial.derivative_hermite, Polynomial.derivative_hermite]
    simp only [map_add, map_mul, nsmul_eq_mul, map_natCast]
    ring
  rw [hder,
    integral_add ((integrable_hermite_triple_gaussianReal (m - 1) n k).const_mul _)
      ((integrable_hermite_triple_gaussianReal m (n - 1) k).const_mul _),
    integral_const_mul, integral_const_mul]

private def hermiteTripleFormula (m n k : ℕ) : ℝ :=
  let r := (m + n - k) / 2
  if k ≤ m + n ∧ m + n - k = 2 * r ∧ r ≤ m ∧ r ≤ n then
    (m.factorial * n.factorial * k.factorial : ℝ) /
      (r.factorial * (m - r).factorial * (n - r).factorial : ℝ)
  else 0

private lemma hermiteTripleFormula_zero (m n : ℕ) :
    hermiteTripleFormula m n 0 = if m = n then (n.factorial : ℝ) else 0 := by
  dsimp only [hermiteTripleFormula]
  split_ifs with h hmn hmn
  · subst hmn
    have hmm : (m + m - 0) / 2 = m := by omega
    rw [hmm, Nat.sub_self, Nat.factorial_zero]
    simp only [Nat.cast_one, mul_one]
    have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp
  · exfalso; omega
  · subst hmn; exfalso; omega
  · rfl

private lemma hermiteTripleFormula_succ (m n k : ℕ) :
    hermiteTripleFormula m n (k + 1) =
      (m : ℝ) * hermiteTripleFormula (m - 1) n k +
        (n : ℝ) * hermiteTripleFormula m (n - 1) k := by
  dsimp only [hermiteTripleFormula]
  split_ifs with h0 h1 h2 h2 h1 h2 h2
  · have hm_ne : m ≠ 0 := by
      intro hm0; subst hm0; simp only [Nat.zero_add, nonpos_iff_eq_zero] at h0; omega
    have hn_ne : n ≠ 0 := by
      intro hn0; subst hn0; simp only [Nat.add_zero, nonpos_iff_eq_zero] at h0; omega
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_ne
    simp only [Nat.succ_sub_one] at h1 h2 ⊢
    have hd1 : m' + n'.succ - k = m'.succ + n'.succ - (k + 1) := by omega
    have hd2 : m'.succ + n' - k = m'.succ + n'.succ - (k + 1) := by omega
    rw [hd1, hd2]
    set r := (m'.succ + n'.succ - (k + 1)) / 2
    have hmr_sum : (m'.succ - r) + (n'.succ - r) = k + 1 := by omega
    have hmr_eq : m'.succ - r = (m' - r) + 1 := by omega
    have hnr_eq : n'.succ - r = (n' - r) + 1 := by omega
    have hden : (r.factorial : ℝ) * ((m' - r).factorial : ℝ) * ((n' - r).factorial : ℝ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    have hden0 :
        (r.factorial : ℝ) * ((m'.succ - r).factorial : ℝ) * ((n'.succ - r).factorial : ℝ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    rw [hmr_eq, hnr_eq]
    simp only [Nat.factorial_succ, Nat.cast_succ, Nat.cast_mul]
    have hsum_cast : (((m' - r : ℕ) : ℝ) + 1) + (((n' - r : ℕ) : ℝ) + 1) = (k : ℝ) + 1 := by
      exact_mod_cast (by omega : (m' - r + 1) + (n' - r + 1) = k + 1)
    field_simp
    rw [← hsum_cast]
  · by_cases hn0 : n = 0
    · subst hn0
      simp only [Nat.add_zero, nonpos_iff_eq_zero] at h0
      have hm_eq : m = k + 1 := by omega
      subst hm_eq
      simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.factorial_zero,
        Nat.cast_one, Nat.cast_zero, mul_one, mul_zero, add_zero]
      have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp
      simp only [Nat.zero_div, Nat.sub_zero, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring
    · by_cases hm0 : m = 0
      · subst hm0; simp only [Nat.zero_add, nonpos_iff_eq_zero] at h0 h2; omega
      · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
        obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
        simp only [Nat.succ_sub_one] at h1 h2 ⊢
        have hd1 : m' + n'.succ - k = m'.succ + n'.succ - (k + 1) := by omega
        have hd2 : m'.succ + n' - k = m'.succ + n'.succ - (k + 1) := by omega
        rw [hd2] at h2
        rw [hd1] at h1 ⊢
        have hr : (m'.succ + n'.succ - (k + 1)) / 2 = n'.succ := by
          by_cases hle : (m'.succ + n'.succ - (k + 1)) / 2 ≤ n'
          · exact absurd ⟨by omega, h0.2.1, h0.2.2.1, hle⟩ h2
          · omega
        rw [hr]
        have hmr_eq : m'.succ - n'.succ = (m' - n'.succ) + 1 := by omega
        have hden : (n'.succ.factorial : ℝ) * ((m' - n'.succ).factorial : ℝ) ≠ 0 :=
          mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
            (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        have hden0 : (n'.succ.factorial : ℝ) * ((m'.succ - n'.succ).factorial : ℝ) ≠ 0 :=
          mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
            (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        rw [hmr_eq]
        simp only [Nat.sub_self, Nat.factorial_zero, Nat.factorial_succ, Nat.cast_one, Nat.cast_mul,
          Nat.cast_add, mul_zero, add_zero, mul_one]
        have hk_eq : ((m' - n'.succ : ℕ) : ℝ) + 1 = (k : ℝ) + 1 := by
          exact_mod_cast (by omega : m' - n'.succ + 1 = k + 1)
        field_simp
        rw [hk_eq]
        push_cast
        ring
  · by_cases hm0 : m = 0
    · subst hm0
      simp only [Nat.zero_add, nonpos_iff_eq_zero] at h0
      have hn_eq : n = k + 1 := by omega
      subst hn_eq
      simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.factorial_zero,
        Nat.cast_one, Nat.cast_zero, mul_one, mul_zero, zero_add]
      have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp
      simp only [Nat.zero_div, Nat.sub_zero, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring
    · by_cases hn0 : n = 0
      · subst hn0; simp only [Nat.add_zero, nonpos_iff_eq_zero] at h0 h1; omega
      · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
        obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
        simp only [Nat.succ_sub_one] at h1 h2 ⊢
        have hd1 : m' + n'.succ - k = m'.succ + n'.succ - (k + 1) := by omega
        have hd2 : m'.succ + n' - k = m'.succ + n'.succ - (k + 1) := by omega
        rw [hd1] at h1
        rw [hd2] at h2 ⊢
        have hr : (m'.succ + n'.succ - (k + 1)) / 2 = m'.succ := by
          by_cases hle : (m'.succ + n'.succ - (k + 1)) / 2 ≤ m'
          · exact absurd ⟨by omega, h0.2.1, hle, h0.2.2.2⟩ h1
          · omega
        rw [hr]
        have hnr_eq : n'.succ - m'.succ = (n' - m'.succ) + 1 := by omega
        have hden : (m'.succ.factorial : ℝ) * ((n' - m'.succ).factorial : ℝ) ≠ 0 :=
          mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
            (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        have hden0 : (m'.succ.factorial : ℝ) * ((n'.succ - m'.succ).factorial : ℝ) ≠ 0 :=
          mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
            (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        rw [hnr_eq]
        simp only [Nat.sub_self, Nat.factorial_zero, Nat.factorial_succ, Nat.cast_one, Nat.cast_mul,
          Nat.cast_add, mul_zero, mul_one]
        have hk_eq : ((n' - m'.succ : ℕ) : ℝ) + 1 = (k : ℝ) + 1 := by
          exact_mod_cast (by omega : n' - m'.succ + 1 = k + 1)
        field_simp
        rw [hk_eq]
        push_cast
        ring
  · exfalso
    by_cases hm0 : m = 0
    · subst hm0; simp only [Nat.zero_add, nonpos_iff_eq_zero] at h0 h2; omega
    · by_cases hn0 : n = 0
      · subst hn0; simp only [Nat.add_zero, nonpos_iff_eq_zero] at h0 h1; omega
      · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
        obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
        simp only [Nat.succ_sub_one] at h1 h2
        have hd1 : m' + n'.succ - k = m'.succ + n'.succ - (k + 1) := by omega
        have hd2 : m'.succ + n' - k = m'.succ + n'.succ - (k + 1) := by omega
        rw [hd1] at h1; rw [hd2] at h2
        rcases h0 with ⟨h0a, h0b, h0c, h0d⟩
        have hk_le : k ≤ m' + n' + 1 := by omega
        by_cases hrm : (m'.succ + n'.succ - (k + 1)) / 2 ≤ m'
        · exact absurd ⟨by omega, h0b, hrm, h0d⟩ h1
        · have hrn : (m'.succ + n'.succ - (k + 1)) / 2 ≤ n' := by omega
          exact absurd ⟨by omega, h0b, h0c, hrn⟩ h2
  · by_cases hm0 : m = 0
    · subst hm0
      by_cases hn0 : n = 0
      · subst hn0; simp
      · exfalso
        simp only [Nat.zero_add, nonpos_iff_eq_zero] at h2
        exact absurd ⟨by omega, by omega, by omega, by omega⟩ h0
    · exfalso
      by_cases hn0 : n = 0
      · subst hn0
        simp only [Nat.add_zero, nonpos_iff_eq_zero] at h1
        exact absurd ⟨by omega, by omega, by omega, by omega⟩ h0
      · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
        obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
        simp only [Nat.succ_sub_one] at h1 h2
        rcases h1 with ⟨h1a, h1b, h1c, h1d⟩
        rcases h2 with ⟨h2a, h2b, h2c, h2d⟩
        exact absurd ⟨by omega, by omega, by omega, by omega⟩ h0
  · have hm0 : m = 0 := by omega
    subst hm0; simp
  · have hn0 : n = 0 := by omega
    subst hn0; simp
  · ring

/-- **One-dimensional triple-product Gaussian Hermite integral**: under `gaussianReal 0 1`,
`∫ x, H_m(x) * H_n(x) * H_k(x) ∂(gaussianReal 0 1)` equals
`(m! * n! * k!) / (r! * (m - r)! * (n - r)!)` when `m + n - k = 2 * r` with `k ≤ m + n`, `r ≤ m`,
and `r ≤ n` (where `r = (m + n - k) / 2`), and `0` otherwise. -/
theorem integral_hermite_mul_hermite_mul_hermite_gaussianReal (m n k : ℕ) :
    (∫ x : ℝ, aeval x (hermite m) * aeval x (hermite n) * aeval x (hermite k)
      ∂(gaussianReal 0 1)) =
      let r := (m + n - k) / 2
      if k ≤ m + n ∧ m + n - k = 2 * r ∧ r ≤ m ∧ r ≤ n then
        (m.factorial * n.factorial * k.factorial : ℝ) /
          (r.factorial * (m - r).factorial * (n - r).factorial : ℝ)
      else 0 := by
  change (∫ x : ℝ, aeval x (hermite m) * aeval x (hermite n) * aeval x (hermite k)
    ∂(gaussianReal 0 1)) = hermiteTripleFormula m n k
  induction k generalizing m n with
  | zero =>
    simp only [hermite_zero, map_one, mul_one,
      TauCeti.integral_hermite_mul_hermite_gaussianReal, hermiteTripleFormula_zero]
  | succ k ih =>
    rw [integral_hermite_triple_step, ih (m - 1) n, ih m (n - 1), hermiteTripleFormula_succ]

/-- Normalized one-dimensional probabilists' Hermite triple-product coefficient
`c(m, n, k) = (m! * n! * k!)⁻¹ᐟ² * ∫ x, H_m(x) * H_n(x) * H_k(x) ∂(gaussianReal 0 1)`. -/
def hermiteTripleCoeff (m n k : ℕ) : ℝ :=
  (1 / Real.sqrt (m.factorial * n.factorial * k.factorial : ℝ)) *
    ∫ x : ℝ, aeval x (hermite m) * aeval x (hermite n) * aeval x (hermite k)
      ∂(gaussianReal 0 1)

/-- Pointwise evaluation of `hermiteTripleCoeff`. -/
@[simp, grind =]
lemma hermiteTripleCoeff_apply (m n k : ℕ) :
    hermiteTripleCoeff m n k =
      (1 / Real.sqrt (m.factorial * n.factorial * k.factorial : ℝ)) *
        ∫ x : ℝ, aeval x (hermite m) * aeval x (hermite n) * aeval x (hermite k)
          ∂(gaussianReal 0 1) := rfl

/-- If `hermiteTripleCoeff m n a ≠ 0`, then for `r = (m + n - a) / 2` and `b = n - r`, we have
`b ≤ a`, `m = a - b + r`, and `n = b + r`. -/
theorem eq_sub_add_of_hermiteTripleCoeff_ne_zero {m n a : ℕ}
    (h : hermiteTripleCoeff m n a ≠ 0) :
    let r := (m + n - a) / 2
    let b := n - r
    b ≤ a ∧ m = a - b + r ∧ n = b + r := by
  rw [hermiteTripleCoeff_apply, integral_hermite_mul_hermite_mul_hermite_gaussianReal] at h
  dsimp only at h ⊢
  split_ifs at h with hcond
  · omega
  · simp at h

end OneDimTriple

/-! ### 2. Multivariate Triple-Product Integrals -/

section MultivariateProduct

variable {ι : Type*} [Fintype ι]

/-- **Multivariate triple-product Gaussian Hermite integral**: on `(ι → ℝ, γ[ι])`, the product
of three normalized multivariate Hermite functions integrates to the coordinatewise product of
1D triple coefficients:
`∫ x, hermitePiFun α x * hermitePiFun β x * hermitePiFun γ x ∂γ[ι]` equals
`∏ i, hermiteTripleCoeff (α i) (β i) (γ i)`. -/
theorem integral_hermitePiFun_mul_mul (α β γ : ι → ℕ) :
    (∫ x : ι → ℝ, hermitePiFun α x * hermitePiFun β x * hermitePiFun γ x ∂γ[ι]) =
      ∏ i : ι, hermiteTripleCoeff (α i) (β i) (γ i) := by
  let f : ι → ℝ → ℝ := fun i y ↦
    (1 / Real.sqrt ((α i).factorial * (β i).factorial * (γ i).factorial : ℝ)) *
      (aeval y (hermite (α i)) * aeval y (hermite (β i)) * aeval y (hermite (γ i)))
  have hpt :
      (fun x : ι → ℝ ↦ hermitePiFun α x * hermitePiFun β x * hermitePiFun γ x) =
        fun x : ι → ℝ ↦ ∏ i : ι, f i (x i) := by
    ext x
    simp only [f, hermitePiFun_apply, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hsqrt :
        Real.sqrt (((α i).factorial : ℝ) * ((β i).factorial : ℝ) * ((γ i).factorial : ℝ)) =
          Real.sqrt ((α i).factorial : ℝ) * Real.sqrt ((β i).factorial : ℝ) *
            Real.sqrt ((γ i).factorial : ℝ) := by
      rw [Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
        Real.sqrt_mul (Nat.cast_nonneg _)]
    rw [hsqrt]
    ring
  rw [hpt, MeasureTheory.integral_fintype_prod_eq_prod f]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  dsimp only [f]
  rw [integral_const_mul, hermiteTripleCoeff_apply]

end MultivariateProduct

end ProbabilityTheory
