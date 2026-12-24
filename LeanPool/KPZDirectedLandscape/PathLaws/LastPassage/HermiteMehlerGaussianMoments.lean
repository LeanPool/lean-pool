/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HermiteExtendedFiniteKernel
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.GaussianVandermondeHarmonic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
Adapted from Yuchen Liao, `AggarwalHuang.HermiteMehlerBounds`,
commit f8bbc66a5d513a59247c13ac9effc37bc0d7af61, Apache-2.0;
see `docs/airy-line-uniqueness/UPSTREAM-APACHE-2.0.txt`.
The complex polynomial integrability results also adapt
`AggarwalHuang.HermiteComplexMoments` at the same commit.
-/

@[expose] public section
namespace PathLaws

open MeasureTheory ProbabilityTheory Complex Polynomial
open scoped ENNReal

noncomputable section

/-- Complex polynomial evaluations are integrable under the standard Gaussian,
adapted from `AggarwalHuang.integrable_eval_complex_gaussian`. -/
theorem integrable_eval_complex_gaussian (p : Polynomial ℂ) :
    Integrable (fun z : ℝ => p.eval (z : ℂ)) (gaussianReal 0 1) := by
  -- Reduce to monomials and use existence of all standard Gaussian moments.
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    convert hp.add hq using 1
    ext z
    simp only [eval_add, Pi.add_apply]
  | monomial n c =>
    have h : Integrable (fun z : ℝ => ((z ^ n : ℝ) : ℂ)) (gaussianReal 0 1) := by
      have hm : Integrable (fun z : ℝ => z ^ n) (gaussianReal 0 1) := by
        rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
          integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
            (ae_of_all _ fun _ => gaussianPDF_lt_top)]
        simpa only [toReal_gaussianPDF, smul_eq_mul] using
          (integrable_gaussianPDFReal_mul_pow 0 (t := 1) one_ne_zero n)
      exact hm.ofReal
    simpa only [eval_monomial, Complex.ofReal_pow] using h.const_mul c

/-- Powers of a complex-shifted standard Gaussian are integrable, adapted from
`AggarwalHuang.integrable_complexGaussianPower`. -/
theorem integrable_complexGaussianPower (n : ℕ) (x : ℝ) :
    Integrable (fun z : ℝ => ((x : ℂ) + I * (z : ℂ)) ^ n) (gaussianReal 0 1) := by
  -- Evaluate the corresponding affine polynomial raised to the nth power.
  let p : Polynomial ℂ := (C (x : ℂ) + C I * X) ^ n
  convert integrable_eval_complex_gaussian p using 1
  ext z
  simp [p]

private theorem integral_mul_complex_polynomial_eq_derivative_of_real
    (μ : Measure ℝ)
    (hInt : ∀ p : Polynomial ℂ, Integrable (fun x : ℝ => p.eval (x : ℂ)) μ)
    (hReal : ∀ p : Polynomial ℝ,
      Integrable (fun x : ℝ => x * p.eval x) μ ∧
      Integrable (fun x : ℝ => p.derivative.eval x) μ ∧
      (∫ x : ℝ, x * p.eval x ∂μ) = ∫ x : ℝ, p.derivative.eval x ∂μ)
    (p : Polynomial ℂ) :
    Integrable (fun x : ℝ => (x : ℂ) * p.eval (x : ℂ)) μ ∧
    Integrable (fun x : ℝ => p.derivative.eval (x : ℂ)) μ ∧
    (∫ x : ℝ, (x : ℂ) * p.eval (x : ℂ) ∂μ) =
      ∫ x : ℝ, p.derivative.eval (x : ℂ) ∂μ := by
  -- Extend the real identity by polynomial induction.
  refine Polynomial.induction_on' p ?_ ?_
  · intro p q hp hq
    refine ⟨?_, ?_, ?_⟩
    · have h := hp.1.add hq.1
      change Integrable (fun x : ℝ => (x : ℂ) * p.eval (x : ℂ) +
        (x : ℂ) * q.eval (x : ℂ)) μ at h
      simpa only [eval_add, mul_add] using h
    · have h := hp.2.1.add hq.2.1
      change Integrable (fun x : ℝ => p.derivative.eval (x : ℂ) +
        q.derivative.eval (x : ℂ)) μ at h
      simpa only [derivative_add, eval_add] using h
    · calc
        (∫ x : ℝ, (x : ℂ) * (p + q).eval (x : ℂ) ∂μ) =
            ∫ x : ℝ, ((x : ℂ) * p.eval (x : ℂ) +
              (x : ℂ) * q.eval (x : ℂ)) ∂μ := by
                simp [eval_add, mul_add]
        _ = (∫ x : ℝ, (x : ℂ) * p.eval (x : ℂ) ∂μ) +
            ∫ x : ℝ, (x : ℂ) * q.eval (x : ℂ) ∂μ :=
          integral_add hp.1 hq.1
        _ = (∫ x : ℝ, p.derivative.eval (x : ℂ) ∂μ) +
            ∫ x : ℝ, q.derivative.eval (x : ℂ) ∂μ := by
              rw [hp.2.2, hq.2.2]
        _ = ∫ x : ℝ, (p.derivative.eval (x : ℂ) +
            q.derivative.eval (x : ℂ)) ∂μ :=
          (integral_add hp.2.1 hq.2.1).symm
        _ = ∫ x : ℝ, (p + q).derivative.eval (x : ℂ) ∂μ := by simp
  · intro n a
    refine ⟨?_, hInt _, ?_⟩
    · convert hInt (X * monomial n a) using 1
      ext x
      simp [pow_succ, mul_left_comm, mul_comm]
    · -- Reduce a complex monomial to its real counterpart.
      have hbase0 :
          (∫ x : ℝ, ((x * (monomial n (1 : ℝ)).eval x : ℝ) : ℂ) ∂μ) =
            ∫ x : ℝ, (((monomial n (1 : ℝ)).derivative.eval x : ℝ) : ℂ) ∂μ := by
        simp only [integral_complex_ofReal]
        exact congrArg (fun z : ℝ => (z : ℂ)) ((hReal (monomial n (1 : ℝ))).2.2)
      have hbase :
          (∫ x : ℝ, (x : ℂ) * (x : ℂ) ^ n ∂μ) =
            ∫ x : ℝ, (n : ℂ) * (x : ℂ) ^ (n - 1) ∂μ := by
        simpa [eval_monomial, derivative_monomial] using hbase0
      simp only [eval_monomial, derivative_monomial]
      calc
        (∫ x : ℝ, (x : ℂ) * (a * (x : ℂ) ^ n) ∂μ) =
            a * ∫ x : ℝ, (x : ℂ) * (x : ℂ) ^ n ∂μ := by
              rw [← integral_const_mul]
              apply integral_congr_ae
              filter_upwards with x
              ring
        _ = a * ∫ x : ℝ, (n : ℂ) * (x : ℂ) ^ (n - 1) ∂μ := by rw [hbase]
        _ = ∫ x : ℝ, a * ((n : ℂ) * (x : ℂ) ^ (n - 1)) ∂μ := by
              simp only [integral_const_mul]
        _ = ∫ x : ℝ, (a * (n : ℂ)) * (x : ℂ) ^ (n - 1) ∂μ := by
              apply integral_congr_ae
              filter_upwards with x
              ring

/-- Complex Gaussian integration by parts, adapted from
`AggarwalHuang.integral_mul_eval_complex_eq_derivative`. -/
theorem integral_mul_eval_complex_eq_derivative (p : Polynomial ℂ) :
    Integrable (fun x : ℝ => (x : ℂ) * p.eval (x : ℂ)) (gaussianReal 0 1) ∧
    Integrable (fun x : ℝ => p.derivative.eval (x : ℂ)) (gaussianReal 0 1) ∧
    (∫ x : ℝ, (x : ℂ) * p.eval (x : ℂ) ∂gaussianReal 0 1) =
      ∫ x : ℝ, p.derivative.eval (x : ℂ) ∂gaussianReal 0 1 := by
  -- Normalize the weighted integration-by-parts identity by the Gaussian density.
  apply integral_mul_complex_polynomial_eq_derivative_of_real _ integrable_eval_complex_gaussian
  intro q
  -- Transfer both weighted integrability certificates to the Gaussian law.
  have hWeighted := integral_polynomial_derivative_mul_standard_gaussian q
  refine ⟨?_, ?_, ?_⟩
  · rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
        (ae_of_all _ fun _ => gaussianPDF_lt_top)]
    simp only [toReal_gaussianPDF, smul_eq_mul]
    simpa [gaussianPDFReal_def, mul_assoc, mul_comm, mul_left_comm, neg_div] using
      hWeighted.2.1.const_mul (Real.sqrt (2 * Real.pi))⁻¹
  · rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
        (ae_of_all _ fun _ => gaussianPDF_lt_top)]
    simp only [toReal_gaussianPDF, smul_eq_mul]
    simpa [gaussianPDFReal_def, mul_assoc, mul_comm, mul_left_comm, neg_div] using
      hWeighted.1.const_mul (Real.sqrt (2 * Real.pi))⁻¹
  · rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
      integral_gaussianReal_eq_integral_smul one_ne_zero]
    have h := (integral_polynomial_derivative_mul_standard_gaussian q).2.2.symm
    calc
      (∫ x : ℝ, gaussianPDFReal 0 1 x • (x * q.eval x)) =
          (Real.sqrt (2 * Real.pi))⁻¹ *
            ∫ x : ℝ, x * q.eval x * Real.exp (-(x ^ 2 / 2)) := by
              rw [← integral_const_mul]
              apply integral_congr_ae
              filter_upwards with x
              simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul,
                neg_div]
              ring
      _ = (Real.sqrt (2 * Real.pi))⁻¹ *
            ∫ x : ℝ, q.derivative.eval x * Real.exp (-(x ^ 2 / 2)) := by rw [h]
      _ = ∫ x : ℝ, gaussianPDFReal 0 1 x • q.derivative.eval x := by
              rw [← integral_const_mul]
              apply integral_congr_ae
              filter_upwards with x
              simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul,
                neg_div]
              ring

/-- The signed recurrence for shifted complex Gaussian moments, adapted from
`AggarwalHuang.complexGaussianPower_recurrence`. -/
theorem complexGaussianPower_recurrence (n : ℕ) (x : ℝ) :
    Integrable (fun z : ℝ => ((x:ℂ)+I*(z:ℂ))^(n+2)) (gaussianReal 0 1) ∧
    Integrable (fun z : ℝ => ((x:ℂ)+I*(z:ℂ))^(n+1)) (gaussianReal 0 1) ∧
    Integrable (fun z : ℝ => ((x:ℂ)+I*(z:ℂ))^n) (gaussianReal 0 1) ∧
    (∫ z : ℝ, ((x:ℂ)+I*(z:ℂ))^(n+2) ∂gaussianReal 0 1) =
      (x:ℂ)*(∫ z : ℝ, ((x:ℂ)+I*(z:ℂ))^(n+1) ∂gaussianReal 0 1) -
      ((n:ℂ)+1)*(∫ z : ℝ, ((x:ℂ)+I*(z:ℂ))^n ∂gaussianReal 0 1) := by
  -- Record the three Gaussian moment certificates.
  refine ⟨integrable_complexGaussianPower _ _, integrable_complexGaussianPower _ _,
    integrable_complexGaussianPower _ _, ?_⟩
  -- Apply complex Gaussian integration by parts to the affine power.
  let B : Polynomial ℂ := C (x:ℂ)+C I*X
  have he : derivative B = C I := by simp [B]
  have h := (integral_mul_eval_complex_eq_derivative (B^(n+1))).2.2
  rw [derivative_pow,he] at h
  simp only [eval_mul,eval_pow,eval_C,add_tsub_cancel_right] at h
  have hB (z : ℝ) : B.eval (z:ℂ) = (x:ℂ)+I*(z:ℂ) := by simp [B]
  simp_rw [hB] at h
  rw [show (fun z : ℝ => ((n+1:ℕ):ℂ)*((x:ℂ)+I*(z:ℂ))^n*I) =
      (fun z : ℝ => (((n:ℂ)+1)*I)*((x:ℂ)+I*(z:ℂ))^n) by push_cast; funext z; ring,
    integral_const_mul] at h
  have hI : Integrable (fun z : ℝ => (z:ℂ)*((x:ℂ)+I*(z:ℂ))^(n+1)) (gaussianReal 0 1) := by
    convert integrable_eval_complex_gaussian (X*B^(n+1)) using 1
    ext z
    simp [Polynomial.eval_mul,B]
  -- Expand the next power and use I² = -1.
  rw [show (fun z : ℝ => ((x:ℂ)+I*(z:ℂ))^(n+2)) =
      (fun z : ℝ => (x:ℂ)*((x:ℂ)+I*(z:ℂ))^(n+1) +
        I*((z:ℂ)*((x:ℂ)+I*(z:ℂ))^(n+1))) by funext z; rw [pow_succ]; ring]
  rw [integral_add ((integrable_complexGaussianPower (n+1) x).const_mul _) (hI.const_mul _),
    integral_const_mul,integral_const_mul,h]
  have hII : I * (((n:ℂ)+1)*I) = -((n:ℂ)+1) := by
    rw [mul_comm ((n:ℂ)+1) I,← mul_assoc,I_mul_I,neg_one_mul]
  rw [← mul_assoc,hII]
  ring

/-- The complex shifted Gaussian moment equals the native probabilists' Hermite
polynomial, adapted from `AggarwalHuang.integral_complexGaussianPower`. -/
theorem integral_complexGaussianPower (n : ℕ) (x : ℝ) :
    Integrable (fun z : ℝ => ((x : ℂ) + I * (z : ℂ)) ^ n) (gaussianReal 0 1) ∧
    (∫ z : ℝ, ((x : ℂ) + I * (z : ℂ)) ^ n ∂gaussianReal 0 1) =
      ((aeval x (hermite n) : ℝ) : ℂ) := by
  -- Record integrability before identifying the moment.
  refine ⟨integrable_complexGaussianPower n x, ?_⟩
  -- The initial moments are the constant and the centered Gaussian mean.
  induction n using Nat.twoStepInduction with
  | zero => simp [hermite_zero]
  | one =>
    simp only [hermite_one, aeval_X, pow_one]
    have hZ : Integrable (fun z : ℝ => (z : ℂ)) (gaussianReal 0 1) := by
      simpa only [eval_X] using (integrable_eval_complex_gaussian X)
    have hm : (∫ z : ℝ, (z : ℂ) ∂gaussianReal 0 1) = 0 := by
      rw [integral_complex_ofReal, integral_id_gaussianReal, Complex.ofReal_zero]
    rw [integral_add (integrable_const _) (hZ.const_mul _), integral_const_mul, hm]
    simp
  | more n h₀ h₁ =>
    -- Both sequences obey the same signed three-term recurrence.
    rw [(complexGaussianPower_recurrence n x).2.2.2, h₀, h₁, show n + 2 = (n + 1) + 1 by omega,
      hermite_succ (n + 1), derivative_hermite_succ]
    simp [map_sub, map_mul]

private theorem integrable_exp_sq_add_abs_gaussian {r : ℝ} (hr : r < 1) (d : ℝ) :
    Integrable (fun z : ℝ => Real.exp (r*z^2/2+d*|z|)) (gaussianReal 0 1) := by
  -- Express the standard Gaussian law by its density and choose a Gaussian majorant.
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF _ _) (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top)]
  let b := (1-r)/4
  have hb : 0 < b := by dsimp only [b]; linarith only [hr]
  have hI := ((integrable_exp_neg_mul_sq hb).const_mul
    ((Real.sqrt (2*Real.pi))⁻¹ * Real.exp (d^2/(4*b))))
  refine hI.mono' (by
    apply Measurable.aestronglyMeasurable
    exact (measurable_gaussianPDF _ _).ennreal_toReal.smul (by fun_prop)) ?_
  filter_upwards with z
  -- Complete the square to absorb the linear term in the majorant.
  have hY : d*|z| ≤ b*z^2 + d^2/(4*b) := by
    have hSq := sq_nonneg (2*b*|z|-d)
    rw [show (2*b*|z|-d)^2 = 4*b^2*|z|^2 - 4*b*d*|z|+d^2 by ring, sq_abs] at hSq
    have hExp : (b*z^2 + d^2/(4*b))*(4*b) = (b*z^2)*(4*b)+d^2 := by
      rw [add_mul,div_mul_cancel₀ _ (by positivity)]
    have hLe : (d*|z|)*(4*b) ≤ (b*z^2 + d^2/(4*b))*(4*b) := by
      rw [hExp]
      nlinarith only [hSq]
    exact (mul_le_mul_iff_left₀ (show 0 < 4*b by positivity)).mp hLe
  have hExp : -(z^2/2)+(r*z^2/2+d*|z|) ≤ d^2/(4*b)-b*z^2 := by
    dsimp only [b] at hY ⊢
    nlinarith only [hY]
  simp only [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),
    smul_eq_mul,Real.norm_eq_abs,abs_mul,Real.abs_exp,abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
  rw [mul_assoc,← Real.exp_add,mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  linarith only [hExp]

/-- The Gaussian moments in the Mehler exponential have an integrable
absolute-sum bound whenever the correlation lies inside the unit disk, adapted from
`AggarwalHuang.integrable_mehler_absolute_series`. -/
theorem integrable_mehler_absolute_series {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    Integrable (fun z : ℝ × ℝ =>
      Real.exp ‖(ρ:ℂ)*((x:ℂ)+I*(z.1:ℂ))*((y:ℂ)+I*(z.2:ℂ))‖)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  -- Use a product of one-dimensional Gaussian majorants.
  let r := |ρ|
  let a := |y|
  let b := |x|
  have hI :=
    ((integrable_exp_sq_add_abs_gaussian hρ (r*a)).mul_prod
      (integrable_exp_sq_add_abs_gaussian hρ (r*b))).const_mul (Real.exp (r*a*b))
  refine hI.mono' (by fun_prop) ?_
  filter_upwards with z
  -- Bound the complex factors and absorb the mixed product by squares.
  rw [Real.norm_eq_abs,Real.abs_exp]
  have hX : ‖(x:ℂ)+I*(z.1:ℂ)‖ ≤ b+|z.1| := by
    simpa only [b,Complex.norm_real,norm_mul,norm_I,one_mul,Real.norm_eq_abs] using
      norm_add_le (x:ℂ) (I*(z.1:ℂ))
  have hY : ‖(y:ℂ)+I*(z.2:ℂ)‖ ≤ a+|z.2| := by
    simpa only [a,Complex.norm_real,norm_mul,norm_I,one_mul,Real.norm_eq_abs] using
      norm_add_le (y:ℂ) (I*(z.2:ℂ))
  have hZ : |z.1| *|z.2| ≤ (z.1^2+z.2^2)/2 := by
    have h := sq_nonneg (|z.1|-|z.2|)
    rw [show (|z.1|-|z.2|)^2 = |z.1|^2+|z.2|^2-2*|z.1| *|z.2| by ring,sq_abs,sq_abs] at h
    linarith only [h]
  rw [show Real.exp (r*a*b) *
      (Real.exp (r*z.1^2/2+r*a*|z.1|)*Real.exp (r*z.2^2/2+r*b*|z.2|)) =
      Real.exp (r*a*b+(r*z.1^2/2+r*a*|z.1|)+(r*z.2^2/2+r*b*|z.2|)) by
    simp only [Real.exp_add,mul_assoc]]
  apply Real.exp_le_exp.mpr
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  change r*‖(x:ℂ)+I*(z.1:ℂ)‖*‖(y:ℂ)+I*(z.2:ℂ)‖ ≤ _
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hX (abs_nonneg _)) hY (norm_nonneg _)
    (by dsimp only [r,b]; positivity)).trans ?_
  have h := mul_le_mul_of_nonneg_left hZ (abs_nonneg ρ)
  nlinarith only [h]

end

end PathLaws
