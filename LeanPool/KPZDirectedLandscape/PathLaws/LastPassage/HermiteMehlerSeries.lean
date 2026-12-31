/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HermiteMehlerGaussianMoments
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HermiteGaussianTransition
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
Adapted from Yuchen Liao, `AggarwalHuang.HermiteMehler`,
commit f8bbc66a5d513a59247c13ac9effc37bc0d7af61, Apache-2.0.
See `docs/airy-line-uniqueness/UPSTREAM-APACHE-2.0.txt`.
-/

@[expose] public section
namespace PathLaws

open MeasureTheory ProbabilityTheory Complex Polynomial
open scoped ENNReal NNReal

noncomputable section

/-- The product of two complex-shifted Gaussian variables in Liao’s Mehler transform. -/
def complexMehlerArgument (ρ x y : ℝ) (z : ℝ × ℝ) : ℂ :=
  (ρ:ℂ)*((x:ℂ)+I*(z.1:ℂ))*((y:ℂ)+I*(z.2:ℂ))

private theorem integral_cexp_mul_gaussian (c : ℂ) :
    Integrable (fun x : ℝ => Complex.exp (c * (x : ℂ))) (gaussianReal 0 1) ∧
    (∫ x : ℝ, Complex.exp (c*(x:ℂ)) ∂gaussianReal 0 1) = Complex.exp (c^2/2) := by
  -- Specialize the complex Gaussian moment-generating function.
  refine ⟨integrable_cexp_mul_of_re_mem_integrableExpSet (by fun_prop) ?_, ?_⟩
  · rw [integrableExpSet_fun_id_gaussianReal]
    exact Set.mem_univ _
  · simpa [complexMGF] using (complexMGF_id_gaussianReal (μ := 0) (v := 1) c)

private theorem integral_cexp_mehler_quadratic {ρ : ℝ} (hρ : |ρ| < 1) (c d : ℂ) :
    Integrable (fun x : ℝ => Complex.exp (((ρ:ℂ)^2/2)*(x:ℂ)^2 + c*(x:ℂ)+d))
      (gaussianReal 0 1) ∧
    (∫ x : ℝ, Complex.exp (((ρ:ℂ)^2/2)*(x:ℂ)^2 + c*(x:ℂ)+d) ∂gaussianReal 0 1) =
      ((Real.sqrt (1-ρ^2):ℝ):ℂ)⁻¹ * Complex.exp (d + c^2/(2*((1-ρ^2:ℝ):ℂ))) := by
  -- Combine the standard Gaussian density with the quadratic exponential.
  have hv : 0 < 1-ρ^2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr hρ)
  let b : ℂ := -((1-ρ^2:ℝ):ℂ)/2
  have hb : b.re < 0 := by
    have he : b = ((-(1-ρ^2)/2:ℝ):ℂ) := by dsimp only [b]; push_cast; ring
    rw [he,ofReal_re]
    linarith only [hv]
  have he : (fun x : ℝ => Complex.exp (((-x^2/2:ℝ):ℂ) +
      (((ρ:ℂ)^2/2)*(x:ℂ)^2+c*(x:ℂ)+d))) =
      fun x : ℝ => Complex.exp (b*(x:ℂ)^2+c*(x:ℂ)+d) := by
    funext x
    congr 1
    dsimp only [b]
    push_cast
    ring
  -- Transfer quadratic integrability through the Gaussian density.
  refine ⟨?_, ?_⟩
  · rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
        (ae_of_all _ fun _ => gaussianPDF_lt_top)]
    simp only [toReal_gaussianPDF, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero,
      Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_exp]
    simp_rw [mul_assoc, ← Complex.exp_add]
    convert (integrable_cexp_quadratic' hb c d).const_mul
      ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹) using 1
    funext x
    exact congrArg (fun z : ℂ => (↑(Real.sqrt (2 * Real.pi)))⁻¹ * z) (congrFun he x)
  -- Use the Gaussian Fourier integral and simplify its normalization.
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0) ≠ 0)]
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,Complex.real_smul,
    Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_exp]
  simp_rw [mul_assoc,← Complex.exp_add,integral_const_mul]
  rw [he,integral_cexp_quadratic hb]
  have hDen : (((1-ρ^2:ℝ):ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
  have hC : d-c^2/(4*b) = d+c^2/(2*((1-ρ^2:ℝ):ℂ)) := by
    dsimp only [b]
    field_simp
    ring
  rw [hC]
  have hF : ((Real.pi:ℂ)/(-b)) = ((2*Real.pi/(1-ρ^2):ℝ):ℂ) := by
    dsimp only [b]
    push_cast
    have hv' : (1-(ρ:ℂ)^2) ≠ 0 := by exact_mod_cast hv.ne'
    field_simp
  rw [hF,show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num,
    ← Complex.ofReal_cpow (by positivity : 0 ≤ 2*Real.pi/(1-ρ^2))]
  rw [← Real.sqrt_eq_rpow,Real.sqrt_div (by positivity : 0 ≤ 2*Real.pi),Complex.ofReal_div]
  have hπ : ((Real.sqrt (2*Real.pi):ℝ):ℂ) ≠ 0 := by
    norm_cast
    positivity
  rw [← mul_assoc]
  congr 1
  field_simp [hπ]

/-- The complex double Gaussian transform, adapted from
`AggarwalHuang.integral_complexMehlerArgument_exp`. -/
theorem integral_complexMehlerArgument_exp {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    Integrable (fun z => Complex.exp (complexMehlerArgument ρ x y z))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) ∧
    (∫ z, Complex.exp (complexMehlerArgument ρ x y z)
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) = (((Real.sqrt (1 - ρ^2))⁻¹ *
        Real.exp ((2*ρ*x*y-ρ^2*(x^2+y^2))/(2*(1-ρ^2))) : ℝ) : ℂ) := by
  -- Dominate the exponential by the checked absolute Taylor-series majorant.
  have hI : Integrable (fun z => Complex.exp (complexMehlerArgument ρ x y z))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    apply (integrable_mehler_absolute_series hρ x y).mono' (by
      unfold complexMehlerArgument
      fun_prop)
    exact Filter.Eventually.of_forall fun z => by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      exact (Complex.abs_re_le_norm _).trans' (le_abs_self _)
  -- Integrate the second coordinate by the linear Gaussian transform.
  refine ⟨hI, ?_⟩
  rw [integral_prod _ hI]
  let r : ℂ := (ρ:ℂ)
  let c : ℂ := I*(r*(y:ℂ)-r^2*(x:ℂ))
  let d : ℂ := r*(x:ℂ)*(y:ℂ)-r^2*(x:ℂ)^2/2
  have hSquare : (I ^ 2 : ℂ) = -1 := I_sq
  have hInner (a : ℝ) :
      (∫ b : ℝ, Complex.exp (complexMehlerArgument ρ x y (a,b)) ∂gaussianReal 0 1) =
      Complex.exp ((r^2/2)*(a:ℂ)^2+c*(a:ℂ)+d) := by
    let v := r*((x:ℂ)+I*(a:ℂ))
    have he : (fun b : ℝ => Complex.exp (complexMehlerArgument ρ x y (a,b))) =
        fun b : ℝ => Complex.exp (v*(y:ℂ))*Complex.exp ((v*I)*(b:ℂ)) := by
      funext b
      rw [← Complex.exp_add]
      congr 1
      dsimp only [complexMehlerArgument,v,r]
      ring
    rw [he,integral_const_mul,(integral_cexp_mul_gaussian _).2,← Complex.exp_add]
    congr 1
    dsimp only [v,c,d]
    calc
      _ = r*(x:ℂ)*y + r*I*(a:ℂ)*y + (I^2*(r*(x:ℂ))^2 +
          2*I^3*r^2*(x:ℂ)*(a:ℂ)+I^4*(r*(a:ℂ))^2)/2 := by ring
      _ = _ := by rw [show I^3=I^2*I by ring,show I^4=(I^2)^2 by ring,hSquare]; ring
  -- The first coordinate now has a quadratic Gaussian exponent.
  simp_rw [hInner]
  rw [(integral_cexp_mehler_quadratic hρ c d).2]
  push_cast
  congr 1
  congr 1
  have hv : 1-(ρ:ℂ)^2 ≠ 0 := by
    exact_mod_cast (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr hρ)).ne'
  dsimp only [c,d,r]
  rw [mul_pow,hSquare,neg_one_mul]
  field_simp [hv]
  ring


private theorem expSeriesComplex_hasSum (z : ℂ) :
    HasSum (fun n : ℕ => z^n/(n.factorial:ℂ)) (Complex.exp z) := by
  -- Use the normed-algebra Taylor expansion.
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp z

private theorem expSeriesReal_hasSum (x : ℝ) :
    HasSum (fun n : ℕ => x^n/(n.factorial:ℝ)) (Real.exp x) := by
  -- Use the real Taylor expansion for the absolute series.
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

private theorem hasSum_mehler_series_complex {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    let a (n : ℕ) := ((ρ:ℂ))^n *
      ((aeval x (hermite n):ℝ):ℂ)*((aeval y (hermite n):ℝ):ℂ) /
      (n.factorial:ℂ)
    Summable (fun n => ‖a n‖) ∧ HasSum a (((Real.sqrt (1 - ρ^2))⁻¹ *
        Real.exp ((2*ρ*x*y-ρ^2*(x^2+y^2))/(2*(1-ρ^2))) : ℝ) : ℂ) := by
  dsimp only
  -- Identify the Taylor series and its pointwise absolute sum.
  let μ := (gaussianReal 0 1).prod (gaussianReal 0 1)
  let f (n : ℕ) (z : ℝ × ℝ) := (complexMehlerArgument ρ x y z)^n/(n.factorial:ℂ)
  have hf (n : ℕ) : Continuous (f n) := by dsimp only [f,complexMehlerArgument]; fun_prop
  have hExp (z : ℝ × ℝ) : (∑' n : ℕ, f n z) = Complex.exp (complexMehlerArgument ρ x y z) :=
    (expSeriesComplex_hasSum _).tsum_eq
  have hPoint (z : ℝ × ℝ) : HasSum (fun n => ‖f n z‖) (Real.exp ‖complexMehlerArgument ρ x y z‖)
    := by
    simpa only [f,norm_div,norm_pow,Complex.norm_natCast] using
      expSeriesReal_hasSum ‖complexMehlerArgument ρ x y z‖
  -- Bound each finite sum of integrated norms by the same integrable function.
  have hBoundInt : Integrable (fun z => Real.exp ‖complexMehlerArgument ρ x y z‖) μ :=
    integrable_mehler_absolute_series hρ x y
  have hNonneg (n : ℕ) : 0 ≤ ∫ z, ‖f n z‖ ∂μ := integral_nonneg (fun _ => norm_nonneg _)
  have hFn (n : ℕ) : Integrable (f n) μ := by
    apply hBoundInt.mono' (hf n).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun z => by
      have h := (hPoint z).summable.sum_le_tsum {n} (fun _ _ => norm_nonneg _)
      simpa only [Finset.sum_singleton,(hPoint z).tsum_eq] using h
  have hSum : Summable (fun n => ∫ z, ‖f n z‖ ∂μ) := by
    apply summable_of_sum_le hNonneg (c := ∫ z, Real.exp ‖complexMehlerArgument ρ x y z‖ ∂μ)
    intro s
    rw [← integral_finsetSum _ (fun n _ => (hFn n).norm)]
    apply integral_mono (integrable_finsetSum _ (fun n _ => (hFn n).norm)) hBoundInt
    intro z
    have h := (hPoint z).summable.sum_le_tsum s (fun _ _ => norm_nonneg _)
    rwa [(hPoint z).tsum_eq] at h
  -- Exchange integration and summation, then evaluate the exponential integral.
  have hSwap := hasSum_integral_of_summable_integral_norm hFn hSum
  simp_rw [hExp] at hSwap
  rw [(integral_complexMehlerArgument_exp hρ x y).2] at hSwap
  -- Factor each integrated coefficient into the two checked Hermite moments.
  have hfInt (n : ℕ) :
      (∫ z, f n z ∂μ) = (ρ:ℂ)^n * ((aeval x (hermite n):ℝ):ℂ) *
        ((aeval y (hermite n):ℝ):ℂ)/(n.factorial:ℂ) := by
    have he : f n = fun z : ℝ × ℝ => ((ρ:ℂ)^n/(n.factorial:ℂ)) *
        (((x:ℂ)+I*(z.1:ℂ))^n * ((y:ℂ)+I*(z.2:ℂ))^n) := by
      funext z
      simp only [f,complexMehlerArgument,mul_pow]
      ring
    dsimp only [μ]
    rw [he,integral_const_mul,
      integral_prod_mul (fun a : ℝ => ((x:ℂ)+I*(a:ℂ))^n)
        (fun b : ℝ => ((y:ℂ)+I*(b:ℂ))^n),(integral_complexGaussianPower n x).2,
      (integral_complexGaussianPower n y).2]
    ring
  -- The integral norm bound also gives absolute convergence of the coefficients.
  refine ⟨?_, by simpa only [hfInt] using hSwap⟩
  simp_rw [← hfInt]
  exact hSum.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_integral_le_integral_norm _)


/-- The absolutely convergent native Mehler series at positive clock separation
in Adler–van Moerbeke Proposition 7.1, adapted from
`AggarwalHuang.hasSum_gaussianHermite_eq_mehlerKernel`. -/
theorem hasSum_hermiteMode_mehler (d x y : ℝ) (hd : 0 < d) :
    let hr : Real.exp (-d) ^ 2 < 1 :=
      (sq_lt_one_iff_abs_lt_one _).mpr (by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd))
    Summable (fun m : ℕ => |Real.exp (-(m : ℝ) * d) * hermiteMode m x * hermiteMode m y|) ∧
    HasSum (fun m : ℕ => Real.exp (-(m : ℝ) * d) * hermiteMode m x * hermiteMode m y)
      (symmetricGaussianTransition (Real.exp (-d)) x y hr) := by
  intro hr
  -- Take real parts of the polynomial series and restore the stationary weights.
  let r := Real.exp (-d)
  have hr' : |r| < 1 := (sq_lt_one_iff_abs_lt_one _).mp hr
  let S := Real.sqrt (Real.sqrt (2 * Real.pi))
  let w := (S ^ 2)⁻¹ * Real.exp (-(x ^ 2 / 4) - y ^ 2 / 4)
  have hw : 0 ≤ w := by dsimp only [w]; positivity
  have h := hasSum_mehler_series_complex hr' x y
  dsimp only at h
  have hterm (m : ℕ) :
      Real.exp (-(m : ℝ) * d) * hermiteMode m x * hermiteMode m y =
        w * (r ^ m * aeval x (hermite m) * aeval y (hermite m) / (m.factorial : ℝ)) := by
    have hm : Real.sqrt (m.factorial : ℝ) ^ 2 = (m.factorial : ℝ) :=
      Real.sq_sqrt (by positivity)
    have hclock : Real.exp (-(m : ℝ) * d) = r ^ m := by
      rw [show -(m : ℝ) * d = (m : ℝ) * (-d) by ring, Real.exp_natCast_mul]
    rw [hclock, hermiteMode_normalization, hermiteMode_normalization]
    change _ = (S ^ 2)⁻¹ * Real.exp (-(x ^ 2 / 4) - y ^ 2 / 4) * _
    rw [sub_eq_add_neg, Real.exp_add, ← neg_div]
    have hn : Real.sqrt (m.factorial : ℝ) ≠ 0 := by positivity
    have hS : S ≠ 0 := by dsimp only [S]; positivity
    change r ^ m * (_ * (S⁻¹ * _) / _) * (_ * (S⁻¹ * _) / _) = _
    field_simp [hn, hS]
    rw [hm]
    ring
  have habs := h.1.mul_left w
  have hs := (Complex.reCLM.hasSum h.2).mul_left w
  -- Combine the stationary weights with the Mehler prefactor and exponent.
  have hkernel :
      w * ((Real.sqrt (1 - r^2))⁻¹ *
        Real.exp ((2*r*x*y-r^2*(x^2+y^2))/(2*(1-r^2)))) =
        symmetricGaussianTransition r x y hr := by
    have hv : 0 < 1 - r^2 := sub_pos.mpr hr
    unfold symmetricGaussianTransition
    change w * (_ * _) = Real.exp ((y^2-x^2)/4) *
      ((Real.sqrt (2 * Real.pi * (1-r^2)))⁻¹ * Real.exp (-(y-r*x)^2/(2*(1-r^2))))
    dsimp only [w, S]
    rw [Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sqrt_mul (show 0 ≤ 2 * Real.pi by positivity), mul_inv]
    have he : -(x ^ 2 / 4) - y ^ 2 / 4 +
        (2*r*x*y-r^2*(x^2+y^2))/(2*(1-r^2)) =
        (y^2-x^2)/4 + -(y-r*x)^2/(2*(1-r^2)) := by
      field_simp [hv.ne']
      ring
    rw [show ∀ a b c e : ℝ, (a*b)*(c*e) = (a*c)*(b*e) by intros; ring,
      mul_comm (Real.exp ((y^2-x^2)/4)), mul_assoc, ← Real.exp_add, he, Real.exp_add]
    ring
  simp_rw [hterm]
  constructor
  · have habs' : Summable (fun m : ℕ =>
        w * |r^m * aeval x (hermite m) * aeval y (hermite m) / (m.factorial : ℝ)|) := by
      simpa only [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs] using habs
    simpa only [abs_mul, abs_of_nonneg hw] using habs'
  · rw [← hkernel]
    simpa only [Complex.reCLM_apply, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul,
      ← Complex.ofReal_div, ← Complex.ofReal_inv, Complex.ofReal_re] using hs

/-- At positive clock separation the extended Hermite kernel is minus the
unoccupied Hermite tail in Adler–van Moerbeke Proposition 7.1. -/
theorem hermiteExtendedFiniteKernel_eq_neg_tail (N : ℕ) (d x y : ℝ) (hd : 0 < d) :
    hermiteExtendedFiniteKernel N d x y =
      -(∑' k : ℕ, Real.exp (-((k + N : ℕ) : ℝ) * d) *
        hermiteMode (k + N) x * hermiteMode (k + N) y) := by
  -- Subtract the full Mehler sum from the first N terms.
  have h := (hasSum_hermiteMode_mehler d x y hd).2
  have hsplit := h.summable.sum_add_tsum_nat_add N
  rw [h.tsum_eq] at hsplit
  rw [hermiteExtendedFiniteKernel_pos N d x y hd, hermiteOccupied, ← hsplit]
  ring

end

end PathLaws
