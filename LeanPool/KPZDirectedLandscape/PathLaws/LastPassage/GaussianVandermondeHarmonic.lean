/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.Andreief
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.OrderedChamberIntegral
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.LinearAlgebra.Vandermonde

/-! Gaussian determinant integrability for the conditioned-motion calculation. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
open Polynomial

namespace PathLaws

/-- Gaussian monomial cross-integrability, for the Andréief identity
`PathLaws.det_integral_mul_eq_integral_det_mul`. -/
theorem integrable_gaussianPDFReal_mul_pow (x : ℝ) {t : ℝ≥0} (ht : t ≠ 0) (k : ℕ) :
    Integrable (fun y : ℝ => gaussianPDFReal x t y * y ^ k) := by
  -- All Gaussian moments exist, since both exponential moments exist.
  have hm : Integrable (fun y : ℝ => y ^ k) (gaussianReal x t) := by
    simpa only [id_eq] using
      (integrable_pow_of_integrable_exp_mul (μ := gaussianReal x t) (X := id)
        (t := (1 : ℝ)) (by norm_num)
        (integrable_exp_mul_gaussianReal 1) (integrable_exp_mul_gaussianReal (-1)) k)
  -- Transfer the moment from the Gaussian law to its Lebesgue density.
  rw [gaussianReal_of_var_ne_zero x ht] at hm
  have h := (integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF x t) (Filter.Eventually.of_forall (fun _ => gaussianPDF_lt_top))).1 hm
  simpa only [toReal_gaussianPDF,
    smul_eq_mul] using h

/-- Integrability of the Gaussian determinant times the Vandermonde determinant,
from `PathLaws.det_integral_mul_eq_integral_det_mul`. -/
theorem integrable_gaussian_det_mul_vandermonde {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ≥0} (ht : t ≠ 0) :
    Integrable (fun y : Fin n → ℝ =>
      (Matrix.of fun i j => gaussianPDFReal (x i) t (y j)).det *
        (Matrix.vandermonde y).det) := by
  -- Andréief supplies product integrability from the scalar Gaussian moments.
  have h := det_integral_mul_eq_integral_det_mul (volume : Measure ℝ)
    (fun i y => gaussianPDFReal (x i) t y) (fun j y => y ^ (j : ℕ))
    (fun i => measurable_gaussianPDFReal (x i) t)
    (fun j => measurable_id.pow_const (j : ℕ))
    (fun i j => integrable_gaussianPDFReal_mul_pow (x i) ht j)
  change Integrable (fun y : Fin n → ℝ =>
    Matrix.det (fun i j => gaussianPDFReal (x i) t (y j)) *
      Matrix.det (fun i j => y i ^ (j : ℕ))) (Measure.pi fun _ : Fin n => volume)
  exact h.1

private theorem gaussian_det_mul_vandermonde_perm {n : ℕ} (x y : Fin n → ℝ)
    (t : ℝ≥0) (σ : Equiv.Perm (Fin n)) :
    (Matrix.of fun i j => gaussianPDFReal (x i) t (y (σ j))).det *
        (Matrix.vandermonde (fun i => y (σ i))).det =
      (Matrix.of fun i j => gaussianPDFReal (x i) t (y j)).det *
        (Matrix.vandermonde y).det := by
  -- The two determinant signs cancel.
  change ((Matrix.of fun i j => gaussianPDFReal (x i) t (y j)).submatrix id σ).det *
    ((Matrix.vandermonde y).submatrix σ id).det = _
  rw [Matrix.det_permute', Matrix.det_permute]
  have hs : (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ)) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  change (((Equiv.Perm.sign σ : ℤ) : ℝ) * _) *
    (((Equiv.Perm.sign σ : ℤ) : ℝ) * _) = _
  rw [mul_mul_mul_comm, hs, one_mul]

/-- Andréief and the ordered-chamber formula reduce the Gaussian determinant integral
to its matrix of moments, by `PathLaws.integral_strictMono_eq_integral_div_factorial`
and `PathLaws.det_integral_mul_eq_integral_det_mul`. -/
theorem integral_gaussian_det_mul_vandermonde_eq_det_moments {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ≥0} (ht : t ≠ 0) :
    (∀ i j : Fin n, Integrable (fun y : ℝ => gaussianPDFReal (x i) t y * y ^ (j : ℕ))) ∧
    IntegrableOn (fun y : Fin n → ℝ =>
      (Matrix.of fun i j => gaussianPDFReal (x i) t (y j)).det *
        (Matrix.vandermonde y).det) {y | StrictMono y} ∧
    (∫ y in {y : Fin n → ℝ | StrictMono y},
      (Matrix.of fun i j => gaussianPDFReal (x i) t (y j)).det *
        (Matrix.vandermonde y).det) =
      (Matrix.of fun (i j : Fin n) => ∫ y : ℝ, gaussianPDFReal (x i) t y * y ^ (j : ℕ)).det := by
  -- The determinant product is symmetric because both signs change together.
  have hc := integral_strictMono_eq_integral_div_factorial
    (fun y : Fin n → ℝ => (Matrix.of fun i j => gaussianPDFReal (x i) t (y j)).det *
      (Matrix.vandermonde y).det)
    (integrable_gaussian_det_mul_vandermonde x ht)
    (fun σ y => gaussian_det_mul_vandermonde_perm x y t σ)
  -- Andréief identifies the same factorial-normalized integral with the moment determinant.
  have ha := det_integral_mul_eq_integral_det_mul (volume : Measure ℝ)
    (fun i y => gaussianPDFReal (x i) t y) (fun j y => y ^ (j : ℕ))
    (fun i => measurable_gaussianPDFReal (x i) t)
    (fun j => measurable_id.pow_const (j : ℕ))
    (fun i j => integrable_gaussianPDFReal_mul_pow (x i) ht j)
  exact ⟨fun i j => integrable_gaussianPDFReal_mul_pow (x i) ht j, hc.1,
    hc.2.trans ha.2.symm⟩

private noncomputable def gaussianMomentPolynomial (m : ℕ → ℝ) (j : ℕ) : ℝ[X] :=
  X ^ j + ∑ k ∈ Finset.range j,
    C ((j.choose k : ℝ) * m (j - k)) * X ^ k

private theorem gaussianMomentPolynomial_degree_monic (m : ℕ → ℝ) (j : ℕ) :
    (gaussianMomentPolynomial m j).natDegree = j ∧ (gaussianMomentPolynomial m j).Monic := by
  -- The lower binomial terms have degree strictly below j.
  have hlow : degree (∑ k ∈ Finset.range j,
      C ((j.choose k : ℝ) * m (j - k)) * X ^ k) < j := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact degree_sum_fin_lt _
  constructor
  · -- The leading monomial determines the degree, including j = 0.
    apply natDegree_eq_of_degree_eq_some
    change degree (X ^ j + ∑ k ∈ Finset.range j,
      C ((j.choose k : ℝ) * m (j - k)) * X ^ k) = _
    rw [degree_add_eq_left_of_degree_lt (by simpa only [degree_X_pow] using hlow), degree_X_pow]
  · -- Its leading coefficient is one.
    exact monic_X_pow_add hlow

private theorem gaussianMomentPolynomial_eval (t : ℝ≥0) (ht : t ≠ 0) (j : ℕ) (x : ℝ) :
    Integrable (fun y : ℝ => gaussianPDFReal x t y * y ^ j) ∧
    (∀ k : ℕ, Integrable (fun z : ℝ => z ^ k) (gaussianReal 0 t)) ∧
    (gaussianMomentPolynomial (fun k => ∫ z : ℝ, z ^ k ∂gaussianReal 0 t) j).eval x =
      ∫ y : ℝ, gaussianPDFReal x t y * y ^ j := by
  have hi (k : ℕ) : Integrable (fun z : ℝ => z ^ k) (gaussianReal 0 t) := by
    simpa only [id_eq] using
      (integrable_pow_of_integrable_exp_mul (μ := gaussianReal 0 t) (X := id)
        (t := (1 : ℝ)) (by norm_num)
        (integrable_exp_mul_gaussianReal 1) (integrable_exp_mul_gaussianReal (-1)) k)
  refine ⟨integrable_gaussianPDFReal_mul_pow x ht j, hi, ?_⟩
  -- Translate the centered Gaussian law and pass to its density.
  have htranslate : (∫ y : ℝ, gaussianPDFReal x t y * y ^ j) =
      ∫ z : ℝ, (x + z) ^ j ∂gaussianReal 0 t := by
    change (∫ y : ℝ, gaussianPDFReal x t y • y ^ j) = _
    rw [← integral_gaussianReal_eq_integral_smul (μ := x) (f := fun y : ℝ => y ^ j) ht]
    rw [← show (gaussianReal 0 t).map (fun z : ℝ => x + z) = gaussianReal x t by
      simpa only [zero_add] using (gaussianReal_map_const_add (μ := 0) (v := t) x)]
    exact integral_map (by fun_prop) (by fun_prop)
  rw [htranslate]
  -- Expand the translated monomial and integrate the finite sum term by term.
  have hexpand : (∫ z : ℝ, (x + z) ^ j ∂gaussianReal 0 t) =
      ∑ k ∈ Finset.range (j + 1),
        ((j.choose k : ℝ) * ∫ z : ℝ, z ^ (j - k) ∂gaussianReal 0 t) * x ^ k := by
    simp_rw [add_pow]
    rw [integral_finsetSum _ (fun k _ => ((hi (j-k)).const_mul (x ^ k)).mul_const _)]
    apply Finset.sum_congr rfl
    intro k hk
    rw [integral_mul_const, integral_const_mul]
    ring
  rw [hexpand, Finset.sum_range_succ]
  -- The zeroth moment is one, producing the leading monomial.
  simp [gaussianMomentPolynomial, Polynomial.eval_add, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, add_comm]

/-- The Gaussian determinant preserves the Vandermonde on the ordered chamber.
This is the normalization algebra for DOV, Section `SS:brownian`. -/
theorem gaussian_vandermonde_harmonic {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ≥0} (ht : 0 < t) :
    Integrable (fun y : Fin n → ℝ =>
      (Matrix.of fun i j => gaussianPDFReal (x i) t (y j)).det *
        (Matrix.vandermonde y).det) ∧
    (∫ y in {y : Fin n → ℝ | StrictMono y},
      (Matrix.of fun i j => gaussianPDFReal (x i) t (y j)).det *
        (Matrix.vandermonde y).det) = (Matrix.vandermonde x).det := by
  -- The scalar moments make the determinant product integrable.
  refine ⟨integrable_gaussian_det_mul_vandermonde x (ne_of_gt ht), ?_⟩
  -- Andréief and chamber symmetry reduce the integral to the moment determinant.
  rw [(integral_gaussian_det_mul_vandermonde_eq_det_moments x (ne_of_gt ht)).2.2]
  -- The moment polynomials are monic of successive degrees, so their determinant is Vandermonde.
  have hv := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde x
    (fun j : Fin n => gaussianMomentPolynomial (fun k => ∫ z : ℝ, z ^ k ∂gaussianReal 0 t) j)
    (fun j => (gaussianMomentPolynomial_degree_monic (fun k => ∫ z : ℝ, z ^ k ∂gaussianReal 0 t)
      j).1)
    (fun j => (gaussianMomentPolynomial_degree_monic (fun k => ∫ z : ℝ, z ^ k ∂gaussianReal 0 t)
      j).2)
  rw [hv]
  congr 1
  ext i j
  exact (gaussianMomentPolynomial_eval t (ne_of_gt ht) j (x i)).2.2.symm

end PathLaws
