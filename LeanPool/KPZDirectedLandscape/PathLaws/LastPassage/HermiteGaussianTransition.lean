/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.GaussianHermiteOrthogonality
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Hermite gaussian transition -/

@[expose] public section
open MeasureTheory Polynomial ProbabilityTheory
namespace PathLaws
private noncomputable def realHermite (n : ℕ) : Polynomial ℝ :=
  (hermite n).map (algebraMap ℤ ℝ)

private theorem realHermite_zero : realHermite 0 = 1 := by
  -- Map the constant Hermite polynomial to the reals.
  simp [realHermite]

private theorem realHermite_succ (n : ℕ) :
    realHermite (n + 1) = X * realHermite n - (realHermite n).derivative := by
  -- Map the Hermite recurrence to the reals.
  simp [realHermite, Polynomial.derivative_map]

/-- The derivative of the probabilists' Hermite polynomial, adapted from Yuchen Liao's
`AggarwalHuang.HermiteComplexMoments` at f8bbc66a5d513a59247c13ac9effc37bc0d7af61;
see `docs/airy-line-uniqueness/UPSTREAM-APACHE-2.0.txt`. -/
theorem derivative_hermite_succ (n : ℕ) :
    derivative (hermite (n + 1)) = C ((n + 1 : ℕ) : ℤ) * hermite n := by
  -- Differentiate the defining recurrence and induct on the degree.
  induction n with
  | zero => simp [hermite_zero]
  | succ n ih =>
    rw [hermite_succ, derivative_sub, derivative_mul, derivative_X, one_mul, ih,
      derivative_mul, derivative_C, zero_mul, zero_add, hermite_succ]
    push_cast
    simp only [map_add, map_one]
    ring

private theorem derivative_realHermite (n : ℕ) :
    (realHermite (n + 1)).derivative = C (n + 1 : ℝ) * realHermite n := by
  -- Map the integer coefficient identity to the reals.
  simpa [realHermite, Polynomial.derivative_map] using
    congrArg (fun p : Polynomial ℤ => p.map (algebraMap ℤ ℝ)) (derivative_hermite_succ n)
private noncomputable def ouAffine (r s x : ℝ) : Polynomial ℝ :=
  C (r * x) + C s * X
/-- The weighted polynomial integral, with integrability from
integrable_polynomial_mul_standard_gaussian. -/
private noncomputable def gaussianWeighted (p : Polynomial ℝ) : ℝ :=
  ∫ z : ℝ, p.eval z * Real.exp (-(z ^ 2 / 2))

private theorem gaussianWeighted_sub (p q : Polynomial ℝ) :
    gaussianWeighted (p - q) = gaussianWeighted p - gaussianWeighted q := by
  -- Linearity follows from Gaussian integrability of polynomials.
  unfold gaussianWeighted
  simp only [eval_sub, sub_mul]
  exact integral_sub (integrable_polynomial_mul_standard_gaussian p)
    (integrable_polynomial_mul_standard_gaussian q)

private theorem gaussianWeighted_add (p q : Polynomial ℝ) :
    gaussianWeighted (p + q) = gaussianWeighted p + gaussianWeighted q := by
  -- Linearity follows from Gaussian integrability of polynomials.
  unfold gaussianWeighted
  simp only [eval_add, add_mul]
  exact integral_add (integrable_polynomial_mul_standard_gaussian p)
    (integrable_polynomial_mul_standard_gaussian q)

private theorem gaussianWeighted_C_mul (a : ℝ) (p : Polynomial ℝ) :
    gaussianWeighted (C a * p) = a * gaussianWeighted p := by
  -- Pull the constant factor outside the integral.
  unfold gaussianWeighted
  simp only [eval_mul, eval_C, mul_assoc, integral_const_mul]

private theorem gaussianWeighted_X_mul (p : Polynomial ℝ) :
    gaussianWeighted (X * p) = gaussianWeighted p.derivative := by
  -- The degree-one Hermite identity is Gaussian integration by parts.
  simpa [gaussianWeighted, hermite_one, mul_comm] using
    (integral_polynomial_mul_hermite_gaussian p 1).2.2

private theorem gaussianWeighted_ouAffine_mul (r s x : ℝ) (p : Polynomial ℝ) :
    gaussianWeighted (ouAffine r s x * p.comp (ouAffine r s x)) =
      r * x * gaussianWeighted (p.comp (ouAffine r s x)) +
        s ^ 2 * gaussianWeighted (p.derivative.comp (ouAffine r s x)) := by
  -- Apply Gaussian integration by parts after the affine change of variables.
  have hder : (ouAffine r s x).derivative = C s := by simp [ouAffine, derivative_mul]
  nth_rw 1 [show ouAffine r s x = C (r * x) + C s * X from rfl]
  rw [add_mul, mul_assoc (C s), gaussianWeighted_add, gaussianWeighted_C_mul,
    gaussianWeighted_C_mul, gaussianWeighted_X_mul, derivative_comp, hder,
    gaussianWeighted_C_mul]
  ring

private theorem gaussianWeighted_hermite_ou (r s x : ℝ) (hrs : r ^ 2 + s ^ 2 = 1) (n : ℕ) :
    gaussianWeighted ((realHermite n).comp (ouAffine r s x)) =
      r ^ n * (realHermite n).eval x * gaussianWeighted 1 := by
  -- Combine the Hermite recurrence with Gaussian integration by parts.
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [realHermite_zero]
    | succ n =>
      rw [realHermite_succ n, sub_comp, mul_comp, X_comp, gaussianWeighted_sub,
        gaussianWeighted_ouAffine_mul, ih n (Nat.lt_succ_self n)]
      simp only [eval_sub, eval_mul, eval_X]
      cases n with
      | zero =>
        simp [realHermite_zero, gaussianWeighted]
      | succ n =>
        simp only [derivative_realHermite, mul_comp, C_comp, gaussianWeighted_C_mul, eval_mul,
          eval_C, ih n (by omega)]
        rw [show s ^ 2 = 1 - r ^ 2 by linarith]
        simp only [pow_succ]
        ring

private theorem integrable_eval_gaussian_standard (p : Polynomial ℝ) :
    Integrable (fun z : ℝ => p.eval z) (gaussianReal 0 1) := by
  -- Unfold the Gaussian density to use weighted polynomial integrability.
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  simp only [toReal_gaussianPDF, smul_eq_mul]
  simpa [gaussianPDFReal_def, mul_assoc, mul_comm, mul_left_comm, neg_div] using
    (integrable_polynomial_mul_standard_gaussian p).const_mul (Real.sqrt (2 * Real.pi))⁻¹

private theorem integral_eval_gaussian_standard (p : Polynomial ℝ) :
    Integrable (fun z : ℝ => p.eval z) (gaussianReal 0 1) ∧
    Integrable (fun z : ℝ => p.eval z * Real.exp (-(z ^ 2 / 2))) ∧
    (∫ z : ℝ, p.eval z ∂gaussianReal 0 1) =
      (Real.sqrt (2 * Real.pi))⁻¹ * gaussianWeighted p := by
  refine ⟨integrable_eval_gaussian_standard p, integrable_polynomial_mul_standard_gaussian p, ?_⟩
  -- Express probability integration as the normalized weighted integral.
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, gaussianWeighted, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul, neg_div]
  ring

/-- The probabilists' Hermite polynomial of degree n is an eigenfunction of the
unit-variance Gaussian Ornstein–Uhlenbeck transition with eigenvalue r to the power n,
proved using the polynomial recurrence and the degree-one case of
PathLaws.integral_polynomial_mul_hermite_gaussian.
This is an auxiliary calculation for Adler–van Moerbeke §7.1, (7.2). -/

theorem integral_hermite_gaussian_ou (r s x : ℝ) (hrs : r ^ 2 + s ^ 2 = 1) (n : ℕ) :
    Integrable (fun z : ℝ => aeval (r * x + s * z) (hermite n)) (gaussianReal 0 1) ∧
    (∫ z : ℝ, aeval (r * x + s * z) (hermite n) ∂gaussianReal 0 1) =
      r ^ n * aeval x (hermite n) := by
  -- Normalize the weighted integral by the mass of the standard Gaussian.
  have hnorm : (Real.sqrt (2 * Real.pi))⁻¹ * gaussianWeighted 1 = 1 := by
    simpa using (integral_eval_gaussian_standard 1).2.2.symm
  have heval (z : ℝ) :
      ((realHermite n).comp (ouAffine r s x)).eval z = aeval (r * x + s * z) (hermite n) := by
    simp only [eval_comp, ouAffine, eval_add, eval_mul, eval_C, eval_X, realHermite,
      eval_map, aeval_def]
  refine ⟨by simpa only [heval] using
    integrable_eval_gaussian_standard ((realHermite n).comp (ouAffine r s x)), ?_⟩
  simp_rw [← heval]
  rw [(integral_eval_gaussian_standard _).2.2, gaussianWeighted_hermite_ou _ _ _ hrs]
  have hx : (realHermite n).eval x = aeval x (hermite n) := by
    simp only [realHermite, eval_map, aeval_def]
  rw [← hx]
  calc
    _ = r ^ n * (realHermite n).eval x *
        ((Real.sqrt (2 * Real.pi))⁻¹ * gaussianWeighted 1) := by ring
    _ = _ := by rw [hnorm, mul_one]

/-- The Gaussian transition with correlation `r` has Hermite eigenvalue `r ^ n`,
by `integral_hermite_gaussian_ou` and `gaussianReal_map_const_mul`; see
Adler–van Moerbeke §7.1. -/

theorem integral_hermite_gaussian_transition (r x : ℝ) (hr : r ^ 2 ≤ 1) (n : ℕ) :
    Integrable (fun y : ℝ => aeval y (hermite n))
      (gaussianReal (r * x) ⟨1 - r ^ 2, sub_nonneg.mpr hr⟩) ∧
    (∫ y : ℝ, aeval y (hermite n) ∂gaussianReal (r * x) ⟨1 - r ^ 2, sub_nonneg.mpr hr⟩) =
      r ^ n * aeval x (hermite n) := by
  -- Represent the transition as an affine image of a standard Gaussian.
  let s := Real.sqrt (1 - r ^ 2)
  have hs : s ^ 2 = 1 - r ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hr)
  have hm : (gaussianReal 0 1).map (fun z => r * x + s * z) =
      gaussianReal (r * x) ⟨1 - r ^ 2, sub_nonneg.mpr hr⟩ := by
    rw [show (fun z : ℝ => r * x + s * z) = (r * x + ·) ∘ (s * ·) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_const_add, mul_zero, zero_add, mul_one]
    congr 1
    exact NNReal.eq hs
  have h := integral_hermite_gaussian_ou r s x (by linarith) n
  have hmAff : Measurable (fun z : ℝ => r * x + s * z) := by fun_prop
  have hmMode : Measurable (fun y : ℝ => aeval y (hermite n)) := by fun_prop
  rw [← hm]
  exact ⟨(integrable_map_measure hmMode.aestronglyMeasurable hmAff.aemeasurable).2 h.1,
    (integral_map hmAff.aemeasurable hmMode.aestronglyMeasurable).trans h.2⟩


/-- Pointwise Gaussian detailed balance, an auxiliary calculation for the kernel in
Adler–van Moerbeke §7.1. -/

theorem gaussian_transition_detailed_balance (r x y : ℝ) (hr : r ^ 2 < 1) :
    gaussianPDFReal 0 1 x * gaussianPDFReal (r * x) ⟨1 - r ^ 2, (sub_pos.mpr hr).le⟩ y =
    gaussianPDFReal 0 1 y * gaussianPDFReal (r * y) ⟨1 - r ^ 2, (sub_pos.mpr hr).le⟩ x := by
  -- The common normalization cancels, and the two quadratic exponents agree.
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  change (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) *
      ((Real.sqrt (2 * Real.pi * (1-r^2)))⁻¹ * Real.exp (-(y-r*x)^2 / (2*(1-r^2)))) =
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) *
      ((Real.sqrt (2 * Real.pi * (1-r^2)))⁻¹ * Real.exp (-(x-r*y)^2 / (2*(1-r^2))))
  have hn : 1 - r ^ 2 ≠ 0 := ne_of_gt (sub_pos.mpr hr)
  have hexp : -x ^ 2 / 2 + (-(y-r*x)^2 / (2*(1-r^2))) =
      -y ^ 2 / 2 + (-(x-r*y)^2 / (2*(1-r^2))) := by
    field_simp
    ring
  calc
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi * (1-r^2)))⁻¹ *
        Real.exp (-x ^ 2 / 2 + (-(y-r*x)^2 / (2*(1-r^2)))) := by rw [Real.exp_add]; ring
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi * (1-r^2)))⁻¹ *
        Real.exp (-y ^ 2 / 2 + (-(x-r*y)^2 / (2*(1-r^2)))) := by rw [hexp]
    _ = _ := by rw [Real.exp_add]; ring

/-- Gaussian transition matrix elements for Adler–van Moerbeke §7.1, (7.2), using
`integral_hermite_gaussian_transition` and `integral_hermite_mul_hermite_gaussian`. -/

theorem integral_hermite_gaussian_transition_matrix (r : ℝ) (hr : r ^ 2 ≤ 1) (m n : ℕ) :
    (∀ x : ℝ, Integrable (fun y : ℝ => aeval y (hermite n))
      (gaussianReal (r * x) ⟨1 - r ^ 2, sub_nonneg.mpr hr⟩)) ∧
    Integrable (fun x : ℝ => aeval x (hermite m) *
      (∫ y : ℝ, aeval y (hermite n) ∂gaussianReal (r * x) ⟨1 - r ^ 2, sub_nonneg.mpr hr⟩))
      (gaussianReal 0 1) ∧
    (∫ x : ℝ, aeval x (hermite m) *
      (∫ y : ℝ, aeval y (hermite n) ∂gaussianReal (r * x) ⟨1 - r ^ 2, sub_nonneg.mpr hr⟩)
      ∂gaussianReal 0 1) = if m = n then r ^ n * (n.factorial : ℝ) else 0 := by
  -- Replace the transition action by its Hermite eigenvalue.
  refine ⟨fun x => (integral_hermite_gaussian_transition r x hr n).1, ?_⟩
  simp_rw [(integral_hermite_gaussian_transition r _ hr n).2]
  have heq : (fun x : ℝ => aeval x (hermite m) * (r ^ n * aeval x (hermite n))) =
      fun x => r ^ n * ((realHermite m * realHermite n).eval x) := by
    funext x
    simp only [eval_mul, realHermite, eval_map, aeval_def]
    ring
  rw [heq]
  -- Normalize the weighted orthogonality by the mass of the standard Gaussian.
  refine ⟨(integrable_eval_gaussian_standard (realHermite m * realHermite n)).const_mul _, ?_⟩
  rw [integral_const_mul, (integral_eval_gaussian_standard _).2.2]
  have hw : gaussianWeighted (realHermite m * realHermite n) =
      if m = n then (n.factorial : ℝ) * Real.sqrt (2 * Real.pi) else 0 := by
    simpa [gaussianWeighted, realHermite, eval_mul, eval_map, aeval_def] using
      (integral_hermite_mul_hermite_gaussian m n).2
  rw [hw]
  split_ifs with h
  · have hs : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
    field_simp
  · simp

end PathLaws
