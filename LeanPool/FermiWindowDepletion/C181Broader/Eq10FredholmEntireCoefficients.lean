/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.C182DirectionalRank.Fredholm.FiniteDeterminant
public import LeanPool.C182DirectionalRank.Fredholm.FeatureMajorant



/-! Finite Gram determinants at an arbitrary real field, with the physical
factorial-integral majorant. The factor n! is from actual correlation
coefficients, not a postulated independent-Bernoulli law. -/
public section
noncomputable section
open MeasureTheory Set Filter Polynomial C182Fredholm
open scoped ComplexConjugate ENNReal Topology
namespace C181Broader

theorem eq10Finite_det_field {X J : Type*} [MeasurableSpace X] [Fintype J] [DecidableEq J]
    (ν : Measure X) [SigmaFinite ν] (φ : J → X → ℂ)
    (hi : ∀ i j, Integrable (fun x => φ i x * conj (φ j x)) ν) (a : ℝ) :
    HasSum (fun n => a^n * coefficient ν (kernel φ) n)
      ((1 + (a : ℂ) • gramMatrix ν φ).det.re) := by
  let P := detPolynomial (gramMatrix ν φ)
  have h : HasSum (fun n => (P.coeff n) * (a : ℂ)^n) (P.eval a) := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    apply hasSum_sum_of_ne_finset_zero
    intro n hn
    rw [Polynomial.notMem_support_iff.mp hn, zero_mul]
  rw [show P.eval (a : ℂ) = _ from detPolynomial_eval (gramMatrix ν φ) (a : ℂ)] at h
  have hr := Complex.hasSum_re h
  apply hr.congr_fun
  intro n
  rw [finite_gram_coefficient ν φ hi]
  symm
  change ((P.coeff n) * (a : ℂ)^n).re = a^n * (P.coeff n).re
  rw [←
    Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      mul_comm]

theorem eq10Finite_coeff_majorant {X J : Type*} [MeasurableSpace X] [Fintype J]
    (ν : Measure X) [IsFiniteMeasure ν] (φ : J → X → ℂ)
    (B : ℝ) (bd : ∀ x, (∑ i, ‖φ i x‖ ^ 2) ≤ B) (a : ℝ) (n : ℕ) :
    ‖a^n * coefficient ν (kernel φ) n‖ ≤
      (‖a‖*(B * ν.real univ))^n / n.factorial := by
  let m := Measure.pi (fun _ : Fin n => ν)
  have hc : ‖∫ p : Fin n → X, (corr (kernel φ) p).re ∂m‖ ≤ B^n * m.real univ :=
    norm_integral_le_of_norm_le_const (Eventually.of_forall fun p =>
      (Complex.abs_re_le_norm _).trans (corr_finite_bounds φ B bd p).2)
  have mv : m.real univ = (ν.real univ)^n := by
    simp only
      [m, measureReal_def, Measure.pi_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ENNReal.toReal_pow]
  rw [mv, ← mul_pow] at hc
  rw [norm_mul, norm_pow, coefficient, norm_div, Real.norm_natCast]
  calc
    _ ≤ ‖a‖^n * ((B * ν.real univ)^n / n.factorial) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hc (by positivity)) (by positivity)
    _ = _ := by rw [mul_pow]; ring

end C181Broader
