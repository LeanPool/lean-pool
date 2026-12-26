/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.Permanent.BlockPermanent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Independence.Integration

/-!
# Complex Gaussian Wick calculus for permanents

This file builds the standard circularly symmetric complex Gaussian, proves Wick's formula for
permanents, and derives the permanent bounds in `paper/paper.tex`.

## Gaussian measure and Wick's formula (`ext:complex-wick`)

* `stdComplexGaussianOne`: the law on `ℂ` whose real and imaginary parts are independent
  `gaussianReal 0 (1 / 2)`; `stdComplexGaussian κ` is its product over a finite type `κ`.
  `integral_stdComplexGaussianOne` gives its density `π⁻¹ exp (-|z|²)`.
* `integral_pow_mul_conj_pow_stdComplexGaussianOne`: `E[z^a conj(z)^b] = δ_{ab} a!`.
* `integral_wick`: `E ∏ i, ⟨x i, z⟩ conj ⟨y i, z⟩ = per (∑ r, x i r * star (y j r))`;
  `integral_prod_norm_sq_eq_permanent(_re)`: `E ∏ i, |η i z|² = per A` for Gram matrices `A`;
  `integral_coord_mul_conj`: `E[z r conj (z s)] = δ_{rs}`.
* `integral_log_mul_exp_neg`: `∫_0^∞ log x e^{-x} dx = -γ`, and
  `integral_log_normSq_stdComplexGaussianOne`: `E log |z|² = -γ`.
* `map_linear_stdComplexGaussian`: `∑ r, w r * g r` has the law of `‖w‖ z`;
  `integral_stdComplexGaussian_tilt`: diagonal change of measure;
  `integral_log_le_log_integral`: Jensen's inequality for `log`.

## Interpolation path

For `A(t) = (1 - t) I + t A` (`pathMat`), `L(t) = log per A(t)` (`pathLogPer`), the deletion
ratios `p_i(t)` (`pathDelRatio`) and `p_{i, i.succAbove j}(t)` (`pathDelRatio₂`), and the
permanent Hessian `H_per(M)_{jk} = per(M_{∖k, ∖j})` (`permHessian`):

* `hasDerivAt_pathLogPer`, `pathDelRatio_le_one`, `deriv_pathLogPer_nonneg`,
  `monotoneOn_pathLogPer`, `one_sub_pathDelRatio_eq`;
* `gaussianGradientFloor`;
* `pathDelRatio₂_ge`;
* `goodSet_deriv_pathLogPer_ge`.

## Localized Gaussian bounds

* `log_permanent_ge_localizedGaussian`.
* `log_permanent_ge_of_rank_le`,
  `le_of_prefix_diag`, `sum_Ioc_exp_div_le` and
  `heavyLight_card_and_tail_le`.
-/

public section

open MeasureTheory ProbabilityTheory Set Finset Matrix
open scoped ComplexOrder RealInnerProductSpace

namespace Lieb


/-- The density of a standard circular complex Gaussian with respect to planar Lebesgue measure. -/
@[expose] noncomputable def complexGaussianPDF (z : ℂ) : ℝ := Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2)

/-- The law of a complex variable with independent real and imaginary `N(0, 1/2)` parts. -/
@[expose] noncomputable def stdComplexGaussianOne : Measure ℂ :=
  ((gaussianReal 0 (1 / 2 : NNReal)).prod (gaussianReal 0 (1 / 2 : NNReal))).map
    Complex.measurableEquivRealProd.symm

theorem integral_stdComplexGaussianOne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) :
    ∫ z, f z ∂stdComplexGaussianOne = ∫ z, complexGaussianPDF z • f z := by
  have hv : (1 / 2 : NNReal) ≠ 0 := by norm_num
  rw [stdComplexGaussianOne,
    Complex.measurableEquivRealProd.symm.measurableEmbedding.integral_map,
    gaussianReal_of_var_ne_zero _ hv,
    prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _),
    ← Measure.volume_eq_prod,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ => by simp [gaussianPDF, ENNReal.mul_lt_top]),
    ← Complex.volume_preserving_equiv_real_prod.integral_comp']
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [MeasurableEquiv.symm_apply_apply]
  congr 1
  have hpi : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  have he : Complex.measurableEquivRealProd w = (w.re, w.im) := rfl
  have h2 : 2 * Real.pi * ((1 / 2 : NNReal) : ℝ) = Real.pi := by push_cast; ring
  have h3 : 2 * ((1 / 2 : NNReal) : ℝ) = 1 := by push_cast; ring
  have h1 : (√Real.pi)⁻¹ * (√Real.pi)⁻¹ = Real.pi⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hpi]
  simp only [gaussianPDF, ENNReal.toReal_mul, gaussianPDFReal_def, h2, h3, complexGaussianPDF,
    he, sub_zero,
    div_one]
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
    Complex.sq_norm, Complex.normSq_apply, ← h1]
  rw [show -(w.re * w.re + w.im * w.im) = -w.re ^ 2 + -w.im ^ 2 by ring, Real.exp_add]
  ring
theorem integral_Ioo_cexp_int_mul (m : ℤ) :
    ∫ θ in Ioo (-Real.pi) Real.pi, Complex.exp (m * Complex.I * θ) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  split_ifs with hm
  · subst hm; simp; ring
  · have hc : (m : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hm) Complex.I_ne_zero
    rw [integral_exp_mul_complex hc]
    have h2 : Complex.exp (m * Complex.I * Real.pi) =
        Complex.exp (m * Complex.I * (-Real.pi : ℝ)) := by
      have := Complex.exp_int_mul_two_pi_mul_I m
      rw [show (m : ℂ) * Complex.I * Real.pi = (m : ℂ) * Complex.I * (-Real.pi : ℝ) +
        m * (2 * Real.pi * Complex.I) by push_cast; ring, Complex.exp_add, this, mul_one]
    rw [h2, sub_self, zero_div]

theorem integral_Ioi_pow_mul_exp_neg_sq (N : ℕ) :
    ∫ r in Ioi (0 : ℝ), r ^ (2 * N + 1) * Real.exp (-r ^ 2) = (N.factorial : ℝ) / 2 := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (2 * N + 1 : ℕ)) (b := 1)
    (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) (2 * N + 1); linarith) (by norm_num)
  simp only [Real.one_rpow, one_mul, neg_mul] at h
  have hq : ((((2 * N + 1 : ℕ) : ℝ) + 1) / 2) = (N : ℝ) + 1 := by push_cast; ring
  rw [hq, Real.Gamma_nat_eq_factorial] at h
  rw [show (N.factorial : ℝ) / 2 = 1 / 2 * N.factorial by ring, ← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  simp only [Real.rpow_natCast, Real.rpow_two]

instance : IsProbabilityMeasure stdComplexGaussianOne := by
  unfold stdComplexGaussianOne; infer_instance

theorem integral_stdComplexGaussianOne_polar {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℂ → E) :
    ∫ z, f z ∂stdComplexGaussianOne =
      ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        (p.1 * Real.pi⁻¹ * Real.exp (-p.1 ^ 2)) • f (Complex.polarCoord.symm p)
          ∂(volume.prod volume) := by
  rw [integral_stdComplexGaussianOne, ← Complex.integral_comp_polarCoord_symm, polarCoord_target,
    ← Measure.volume_eq_prod]
  refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
  have hr : 0 < p.1 := hp.1
  simp only [complexGaussianPDF, Complex.norm_polarCoord_symm, abs_of_pos hr, smul_smul]
  ring_nf

theorem polarCoord_symm_pow_mul_conj_pow (p : ℝ × ℝ) (a b : ℕ) :
    Complex.polarCoord.symm p ^ a * (starRingEnd ℂ) (Complex.polarCoord.symm p) ^ b =
      ((p.1 ^ (a + b) : ℝ) : ℂ) * Complex.exp (((a : ℤ) - (b : ℤ) : ℤ) * Complex.I * p.2) := by
  have hw : Complex.polarCoord.symm p = (p.1 : ℂ) * Complex.exp (p.2 * Complex.I) := by
    rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
  have hc : (starRingEnd ℂ) (Complex.exp (p.2 * Complex.I)) = Complex.exp (-(p.2 * Complex.I)) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  rw [hw, map_mul, Complex.conj_ofReal, hc, mul_pow, mul_pow, ← Complex.exp_natCast_mul,
    ← Complex.exp_natCast_mul]
  have : Complex.exp (((a : ℤ) - (b : ℤ) : ℤ) * Complex.I * p.2) =
      Complex.exp (a * (p.2 * Complex.I)) * Complex.exp (b * -(p.2 * Complex.I)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [this]; push_cast; ring

theorem integral_pow_mul_conj_pow_stdComplexGaussianOne (a b : ℕ) :
    ∫ z, z ^ a * (starRingEnd ℂ) z ^ b ∂stdComplexGaussianOne =
      if a = b then (a.factorial : ℂ) else 0 := by
  rw [integral_stdComplexGaussianOne_polar]
  have hset : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      (p.1 * Real.pi⁻¹ * Real.exp (-p.1 ^ 2)) •
          (Complex.polarCoord.symm p ^ a * (starRingEnd ℂ) (Complex.polarCoord.symm p) ^ b) =
        ((p.1 ^ (a + b + 1) * Real.exp (-p.1 ^ 2) * Real.pi⁻¹ : ℝ) : ℂ) *
          Complex.exp (((a : ℤ) - (b : ℤ) : ℤ) * Complex.I * p.2) := fun p _ => by
    rw [polarCoord_symm_pow_mul_conj_pow, Complex.real_smul]
    push_cast; ring
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hset,
    setIntegral_prod_mul (fun r : ℝ => ((r ^ (a + b + 1) * Real.exp (-r ^ 2) * Real.pi⁻¹ : ℝ) : ℂ))
      (fun θ : ℝ => Complex.exp (((a : ℤ) - (b : ℤ) : ℤ) * Complex.I * θ)),
    integral_Ioo_cexp_int_mul]
  split_ifs with h1 h2 h2
  · subst h2
    rw [integral_complex_ofReal, integral_mul_const,
      show a + a + 1 = 2 * a + 1 by ring, integral_Ioi_pow_mul_exp_neg_sq]
    have : Real.pi ≠ 0 := Real.pi_ne_zero
    push_cast; field_simp
  · exact absurd (by omega) h2
  · exact absurd (by omega) h1
  · rw [mul_zero]

theorem integral_radial_stdComplexGaussianOne (g : ℝ → ℝ) :
    ∫ z, g ‖z‖ ∂stdComplexGaussianOne = 2 * ∫ r in Ioi (0 : ℝ), r * Real.exp (-r ^ 2) * g r := by
  rw [integral_stdComplexGaussianOne_polar]
  have hset : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      (p.1 * Real.pi⁻¹ * Real.exp (-p.1 ^ 2)) • g ‖Complex.polarCoord.symm p‖ =
        (Real.pi⁻¹ * (p.1 * Real.exp (-p.1 ^ 2) * g p.1)) * (fun _ : ℝ => (1 : ℝ)) p.2 :=
    fun p hp => by
      have hr : 0 < p.1 := hp.1
      rw [Complex.norm_polarCoord_symm, abs_of_pos hr, smul_eq_mul]; ring
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hset,
    setIntegral_prod_mul (fun r : ℝ => Real.pi⁻¹ * (r * Real.exp (-r ^ 2) * g r))
      (fun _ : ℝ => (1 : ℝ)), integral_const_mul]
  simp only [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo]
  rw [ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
  have : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp; ring

theorem integral_norm_pow_stdComplexGaussianOne (N : ℕ) :
    ∫ z, ‖z‖ ^ (2 * N) ∂stdComplexGaussianOne = N.factorial := by
  rw [integral_radial_stdComplexGaussianOne (fun r => r ^ (2 * N))]
  have : ∀ r : ℝ, r * Real.exp (-r ^ 2) * r ^ (2 * N) = r ^ (2 * N + 1) * Real.exp (-r ^ 2) :=
    fun r => by ring
  simp_rw [this, integral_Ioi_pow_mul_exp_neg_sq]; ring

theorem integrable_norm_pow_stdComplexGaussianOne (m : ℕ) :
    Integrable (fun z : ℂ => ‖z‖ ^ m) stdComplexGaussianOne := by
  have h2 : ∀ N : ℕ, Integrable (fun z : ℂ => ‖z‖ ^ (2 * N)) stdComplexGaussianOne := fun N =>
    Integrable.of_integral_ne_zero (by
      rw [integral_norm_pow_stdComplexGaussianOne]; exact_mod_cast N.factorial_ne_zero)
  refine ((integrable_const (1 : ℝ)).add (h2 m)).mono' (by fun_prop) (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  rcases le_total ‖z‖ 1 with h | h
  · have : ‖z‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg _) h
    have : 0 ≤ ‖z‖ ^ (2 * m) := by positivity
    simp only [Pi.add_apply]; linarith
  · have : ‖z‖ ^ m ≤ ‖z‖ ^ (2 * m) := pow_le_pow_right₀ h (by omega)
    simp only [Pi.add_apply]; linarith

theorem integrable_pow_mul_conj_pow_stdComplexGaussianOne (a b : ℕ) :
    Integrable (fun z : ℂ => z ^ a * (starRingEnd ℂ) z ^ b) stdComplexGaussianOne := by
  refine (integrable_norm_pow_stdComplexGaussianOne (a + b)).mono' (by fun_prop)
    (ae_of_all _ fun z => ?_)
  simp [norm_pow, pow_add]

theorem integral_log_mul_exp_neg :
    ∫ x in Ioi (0 : ℝ), Real.log x * Real.exp (-x) = -Real.eulerMascheroniConstant := by
  have hG : HasDerivAt Complex.Gamma
      (∫ t : ℝ in Ioi 0, (t : ℂ) ^ ((1 : ℂ) - 1) * (↑(Real.log t) * ↑(Real.exp (-t)))) 1 := by
    refine (Complex.hasDerivAt_GammaIntegral (by norm_num)).congr_of_eventuallyEq ?_
    filter_upwards [(Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds
      (show (1 : ℂ) ∈ Complex.re ⁻¹' Ioi 0 by simp)] with s hs
    exact Complex.Gamma_eq_integral hs
  have huniq := hG.unique Complex.hasDerivAt_Gamma_one
  simp only [sub_self, Complex.cpow_zero, one_mul] at huniq
  have : ∫ t : ℝ in Ioi 0, (↑(Real.log t) * ↑(Real.exp (-t)) : ℂ) =
      ((∫ t : ℝ in Ioi 0, Real.log t * Real.exp (-t) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]; simp
  rw [this] at huniq
  exact_mod_cast huniq

theorem integral_log_normSq_stdComplexGaussianOne :
    ∫ z, Real.log (‖z‖ ^ 2) ∂stdComplexGaussianOne = -Real.eulerMascheroniConstant := by
  rw [integral_radial_stdComplexGaussianOne (fun r => Real.log (r ^ 2)),
    ← integral_log_mul_exp_neg,
    ← integral_comp_rpow_Ioi (fun u => Real.log u * Real.exp (-u)) (p := 2) (by norm_num),
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  simp only [Real.rpow_two, smul_eq_mul, abs_two]
  norm_num; ring
theorem prod_comp_eq_prod_pow_card {ι κ M : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [CommMonoid M] (f : ι → κ) (h : κ → M) :
    ∏ i, h (f i) = ∏ r, h r ^ Fintype.card {i // f i = r} := by
  rw [← Finset.prod_fiberwise univ f (fun i => h (f i))]
  refine prod_congr rfl fun r _ => ?_
  rw [Finset.prod_congr rfl (fun i hi => by rw [(mem_filter.1 hi).2]), prod_const,
    Fintype.card_subtype]

theorem card_perm_comp_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (f g : ι → κ) :
    Fintype.card {σ : Equiv.Perm ι // f ∘ σ = g} =
      ∏ r, if Fintype.card {i // f i = r} = Fintype.card {i // g i = r} then
        (Fintype.card {i // f i = r}).factorial else 0 := by
  by_cases hfg : ∀ r, Fintype.card {i // f i = r} = Fintype.card {i // g i = r}
  · rw [Finset.prod_congr rfl fun r _ => ite_eq_left (hfg r), ← DomMulAct.stabilizer_card f]
    let e : ∀ r, {a // g a = r} ≃ {b // f b = r} := fun r =>
      Fintype.equivOfCardEq (hfg r).symm
    let τ : Equiv.Perm ι := Equiv.ofFiberEquiv e
    have hτ : ∀ a, f (τ a) = g a := Equiv.ofFiberEquiv_map e
    refine Fintype.card_congr (Equiv.subtypeEquiv (Equiv.mulRight τ⁻¹) fun σ => ?_)
    constructor
    · intro h; funext a
      have := congr_fun h (τ⁻¹ a)
      simp only [Function.comp_apply, Equiv.coe_mulRight, Equiv.Perm.coe_mul] at this ⊢
      rw [this, ← hτ]; simp
    · intro h; funext a
      have := congr_fun h (τ a)
      simp only [Function.comp_apply, Equiv.coe_mulRight, Equiv.Perm.coe_mul] at this ⊢
      rw [← hτ, ← this]; simp
  · push Not at hfg
    obtain ⟨r, hr⟩ := hfg
    rw [Finset.prod_eq_zero (mem_univ r) (ite_eq_right hr), Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨σ, hσ⟩ => hr ?_⟩
    rw [← hσ]
    exact (Fintype.card_congr (σ.subtypeEquiv fun i => Iff.rfl)).symm

/-- The product law of independent standard complex Gaussian coordinates indexed by κ. -/
@[expose] noncomputable def stdComplexGaussian (κ : Type*) [Fintype κ] : Measure (κ → ℂ) :=
  Measure.pi fun _ => stdComplexGaussianOne

instance (κ : Type*) [Fintype κ] : IsProbabilityMeasure (stdComplexGaussian κ) := by
  unfold stdComplexGaussian; infer_instance

theorem prod_mul_conj_eq_prod_pow {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (f g : ι → κ) (z : κ → ℂ) :
    ∏ i, z (f i) * (starRingEnd ℂ) (z (g i)) =
      ∏ r, z r ^ Fintype.card {i // f i = r} *
        (starRingEnd ℂ) (z r) ^ Fintype.card {i // g i = r} := by
  rw [prod_mul_distrib, prod_comp_eq_prod_pow_card f z,
    prod_comp_eq_prod_pow_card g (fun r => (starRingEnd ℂ) (z r)), ← prod_mul_distrib]

theorem integrable_prod_mul_conj {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f g : ι → κ) :
    Integrable (fun z : κ → ℂ => ∏ i, z (f i) * (starRingEnd ℂ) (z (g i)))
      (stdComplexGaussian κ) := by
  classical
  simp_rw [prod_mul_conj_eq_prod_pow]
  exact Integrable.fintype_prod (f := fun r (w : ℂ) => w ^ Fintype.card {i // f i = r} *
    (starRingEnd ℂ) w ^ Fintype.card {i // g i = r})
    fun r => integrable_pow_mul_conj_pow_stdComplexGaussianOne _ _

theorem integral_prod_mul_conj {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (f g : ι → κ) :
    ∫ z, ∏ i, z (f i) * (starRingEnd ℂ) (z (g i)) ∂(stdComplexGaussian κ) =
      (Fintype.card {σ : Equiv.Perm ι // f ∘ σ = g} : ℂ) := by
  simp_rw [prod_mul_conj_eq_prod_pow]
  rw [stdComplexGaussian, integral_fintype_prod_eq_prod (f := fun r (w : ℂ) =>
    w ^ Fintype.card {i // f i = r} * (starRingEnd ℂ) w ^ Fintype.card {i // g i = r})]
  simp_rw [integral_pow_mul_conj_pow_stdComplexGaussianOne, card_perm_comp_eq]
  push_cast
  refine prod_congr rfl fun r _ => ?_
  split_ifs <;> simp

theorem wick_integrand_expand {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (x y : ι → κ → ℂ) (z : κ → ℂ) :
    ∏ i, (∑ r, x i r * z r) * star (∑ r, y i r * z r) =
      ∑ f : ι → κ, ∑ g : ι → κ, (∏ i, x i (f i) * star (y i (g i))) *
        ∏ i, z (f i) * (starRingEnd ℂ) (z (g i)) := by
  simp only [star_sum, star_mul', prod_mul_distrib, Fintype.prod_sum, sum_mul_sum]
  refine sum_congr rfl fun f _ => sum_congr rfl fun g _ => ?_
  simp only [Complex.star_def]; ring

/-- Polynomial Wick integrands are integrable against the standard complex Gaussian. -/
theorem integrable_wick {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x y : ι → κ → ℂ) :
    Integrable (fun z => ∏ i, (∑ r, x i r * z r) * star (∑ r, y i r * z r))
      (stdComplexGaussian κ) := by
  classical
  simp_rw [wick_integrand_expand]
  exact integrable_finsetSum _ fun f _ => integrable_finsetSum _ fun g _ =>
    (integrable_prod_mul_conj f g).const_mul _

/-- **Wick's formula** (mixed form): for `x y : ι → κ → ℂ`, the standard complex Gaussian moment
of `∏ i, ⟨x i, z⟩ * conj ⟨y i, z⟩` is the permanent of the cross Gram matrix. -/
theorem integral_wick {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (x y : ι → κ → ℂ) :
    ∫ z, ∏ i, (∑ r, x i r * z r) * star (∑ r, y i r * z r) ∂(stdComplexGaussian κ) =
      (Matrix.of fun i j => ∑ r, x i r * star (y j r)).permanent := by
  classical
  set c : (ι → κ) → (ι → κ) → ℂ := fun f g => ∏ i, x i (f i) * star (y i (g i)) with hc
  have hexp : ∀ z : κ → ℂ, ∏ i, (∑ r, x i r * z r) * star (∑ r, y i r * z r) =
      ∑ f : ι → κ, ∑ g : ι → κ, c f g * ∏ i, z (f i) * (starRingEnd ℂ) (z (g i)) :=
    fun z => wick_integrand_expand x y z
  simp_rw [hexp]
  rw [integral_finsetSum _ fun f _ => integrable_finsetSum _ fun g _ =>
    (integrable_prod_mul_conj f g).const_mul _]
  simp_rw [integral_finsetSum _ fun g _ => (integrable_prod_mul_conj _ g).const_mul _,
    integral_const_mul, integral_prod_mul_conj]
  have hfib : ∀ f : ι → κ,
      ∑ g : ι → κ, c f g * (Fintype.card {σ : Equiv.Perm ι // f ∘ σ = g} : ℂ) =
        ∑ σ : Equiv.Perm ι, c f (f ∘ σ) := by
    intro f
    rw [← Finset.sum_fiberwise univ (fun σ : Equiv.Perm ι => f ∘ σ) (fun σ => c f (f ∘ σ))]
    refine sum_congr rfl fun g _ => ?_
    rw [Finset.sum_congr rfl (fun σ hσ => by rw [(mem_filter.1 hσ).2]), sum_const,
      Fintype.card_subtype, nsmul_eq_mul, mul_comm]
  simp_rw [hfib]
  rw [Finset.sum_comm, ← Matrix.permanent_transpose, Matrix.permanent]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm ι)) _ _ fun σ => ?_
  simp only [hc, Function.comp_apply, Matrix.transpose_apply, Matrix.of_apply, Equiv.inv_apply]
  rw [Fintype.prod_sum (fun j r => x j r * star (y (σ⁻¹ j) r))]
  refine sum_congr rfl fun f _ => ?_
  rw [prod_mul_distrib, prod_mul_distrib]
  congr 1
  exact Fintype.prod_equiv σ _ _ fun i => by simp

/-- **Wick's formula for Gram matrices** (complex form): if `A i j = ∑ r, u i r * star (u j r)`
and `η i z = ∑ r, u i r * z r`, then `∫ ∏ i, ‖η i z‖ ^ 2 = per A`. -/
theorem integral_prod_norm_sq_eq_permanent {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℂ} (u : ι → κ → ℂ)
    (hA : ∀ i j, A i j = ∑ r, u i r * star (u j r)) :
    ((∫ z, ∏ i, ‖∑ r, u i r * z r‖ ^ 2 ∂(stdComplexGaussian κ) : ℝ) : ℂ) = A.permanent := by
  have hA' : A = Matrix.of fun i j => ∑ r, u i r * star (u j r) := by ext i j; exact hA i j
  rw [hA', ← integral_wick, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [Complex.ofReal_prod, Complex.ofReal_pow, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

/-- **Wick's formula for Gram matrices** (real form). -/
theorem integral_prod_norm_sq_eq_permanent_re {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {A : Matrix ι ι ℂ} (u : ι → κ → ℂ)
    (hA : ∀ i j, A i j = ∑ r, u i r * star (u j r)) :
    ∫ z, ∏ i, ‖∑ r, u i r * z r‖ ^ 2 ∂(stdComplexGaussian κ) = A.permanent.re := by
  rw [← integral_prod_norm_sq_eq_permanent u hA, Complex.ofReal_re]

/-- Covariance of the standard complex Gaussian: `E[z r * conj (z s)] = δ_{rs}`. -/
theorem integral_coord_mul_conj {κ : Type*} [Fintype κ] [DecidableEq κ] (r s : κ) :
    ∫ z, z r * star (z s) ∂(stdComplexGaussian κ) = if r = s then 1 else 0 := by
  have h := integral_wick (ι := Unit) (fun _ q => if q = r then (1 : ℂ) else 0)
    (fun _ q => if q = s then (1 : ℂ) else 0)
  have h1 : ∀ z : κ → ℂ, ∏ _i : Unit, (∑ q, (if q = r then (1 : ℂ) else 0) * z q) *
      star (∑ q, (if q = s then (1 : ℂ) else 0) * z q) = z r * star (z s) := fun z => by
    simp
  simp_rw [h1] at h
  rw [h, Matrix.permanent_unique]
  by_cases hrs : r = s
  · subst hrs; simp
  · simp [hrs, Ne.symm hrs]

/-- Border expansion of the permanent along row `0` and column `0`. -/
theorem permanent_border {m : ℕ} (N : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) :
    N.permanent = N 0 0 * (N.submatrix Fin.succ Fin.succ).permanent +
      ∑ j : Fin (m + 1), ∑ k : Fin (m + 1), N 0 j.succ * N k.succ 0 *
        ((N.submatrix Fin.succ Fin.succ).submatrix k.succAbove j.succAbove).permanent := by
  rw [permanent_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove_zero]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [permanent_succ_column_zero, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have h0 : (j.succ).succAbove 0 = 0 := Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def])
  simp only [submatrix_apply, h0, mul_assoc]
  rw [submatrix_submatrix, submatrix_submatrix]
  congr 4
  funext b
  simp [Fin.succ_succAbove_succ]


section PathM2

variable {n : ℕ}

/-- The interpolation path `A(t) = (1 - t) I + t A`. -/
@[expose] noncomputable def pathMat (A : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  ((1 - t : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + (t : ℂ) • A

/-- Principal deletion `M_{∖ i}` of row and column `i`. -/
@[expose] def delMat (i : Fin (n + 1)) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  M.submatrix i.succAbove i.succAbove

/-- Permanent gradient matrix `H_per(M)_{jk} = per(M_{∖ k, ∖ j})`. -/
@[expose] def permHessian (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun j k => (M.submatrix k.succAbove j.succAbove).permanent

/-- Off-diagonal part `u_i = A[ī, i]` of column `i`. -/
@[expose] def offCol (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (i : Fin (n + 1)) : Fin n → ℂ :=
  fun j => A (i.succAbove j) i

theorem pathMat_apply (A : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) (i j : Fin n) :
    pathMat A t i j = (if i = j then ((1 - t : ℝ) : ℂ) else 0) + t * A i j := by
  simp [pathMat, Matrix.one_apply]

theorem pathMat_apply_self {A : Matrix (Fin n) (Fin n) ℂ} (hdiag : ∀ i, A i i = 1) (t : ℝ)
    (i : Fin n) : pathMat A t i i = 1 := by
  simp [pathMat_apply, hdiag]

theorem pathMat_apply_ne (A : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) {i j : Fin n} (h : i ≠ j) :
    pathMat A t i j = t * A i j := by
  simp [pathMat_apply, h]

theorem delMat_pathMat (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (t : ℝ) (i : Fin (n + 1)) :
    delMat i (pathMat A t) = pathMat (delMat i A) t := by
  ext a b
  simp [delMat, pathMat_apply]

theorem posSemidef_pathMat {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : (pathMat A t).PosSemidef :=
  (PosSemidef.one.smul (Complex.zero_le_real.mpr (by linarith))).add
    (hA.smul (Complex.zero_le_real.mpr ht0))

theorem one_le_permanent_pathMat {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    (hdiag : ∀ i, A i i = 1) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 ≤ (pathMat A t).permanent.re :=
  one_le_permanent_of_corr (posSemidef_pathMat hA ht0 ht1) (pathMat_apply_self hdiag t)

/-- Moving index `i` to `0`. -/
theorem permanent_eq_submatrix_cycleRange (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (i : Fin (n + 1)) :
    (M.submatrix i.cycleRange.symm i.cycleRange.symm).permanent = M.permanent :=
  permanent_submatrix_equiv i.cycleRange.symm M

theorem submatrix_cycleRange_succ (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (i : Fin (n + 1)) :
    (M.submatrix i.cycleRange.symm i.cycleRange.symm).submatrix Fin.succ Fin.succ = delMat i M := by
  ext a b; simp [delMat, Fin.cycleRange_symm_succ]

/-- Lieb's inequality for one deleted index: `M_ii per(M_{∖i}) ≤ per(M)`. -/
theorem re_mul_permanent_delMat_le {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hM : M.PosSemidef) (i : Fin (n + 1)) :
    (M i i).re * (delMat i M).permanent.re ≤ M.permanent.re := by
  let N := M.submatrix i.cycleRange.symm i.cycleRange.symm
  have hN : N.PosSemidef := hM.submatrix _
  let e : Unit ⊕ Fin n ≃ Fin (n + 1) :=
    { toFun := Sum.elim (fun _ => 0) Fin.succ
      invFun := Fin.cases (Sum.inl ()) Sum.inr
      left_inv := fun x => by
        cases x with
        | inl u => cases u; simp
        | inr i => simp
      right_inv := fun i => Fin.cases (by simp) (fun j => by simp) i }
  have hblock := permanent_sum_block_le (hN.submatrix e)
  rw [permanent_submatrix_equiv e N] at hblock
  have hL : ((N.submatrix e e).submatrix Sum.inl Sum.inl).permanent = M i i := by
    rw [Matrix.permanent_unique]; simp [N, e, Fin.cycleRange_symm_zero]
  have hR : (N.submatrix e e).submatrix Sum.inr Sum.inr = delMat i M := by
    rw [← submatrix_cycleRange_succ]; ext a b; rfl
  rw [hL, hR, permanent_eq_submatrix_cycleRange] at hblock
  exact hblock

/-- Expansion of the permanent around index `i` with the permanent Hessian of `M_{∖i}`. -/
theorem permanent_eq_delMat_add_hessian {m : ℕ} (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)
    (i : Fin (m + 2)) :
    M.permanent = M i i * (delMat i M).permanent +
      ∑ j : Fin (m + 1), ∑ k : Fin (m + 1),
        M i (i.succAbove j) * M (i.succAbove k) i * permHessian (delMat i M) j k := by
  rw [← permanent_eq_submatrix_cycleRange M i, permanent_border, submatrix_cycleRange_succ]
  simp [Fin.cycleRange_symm_zero, Fin.cycleRange_symm_succ, permHessian]

/-- Quadratic-form version for the interpolation path. -/
theorem permanent_pathMat_eq_hessian {m : ℕ} {A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ}
    (hA : A.IsHermitian) (hdiag : ∀ i, A i i = 1) (t : ℝ) (i : Fin (m + 2)) :
    (pathMat A t).permanent = (delMat i (pathMat A t)).permanent +
      (t : ℂ) ^ 2 *
        (star (offCol A i) ⬝ᵥ (permHessian (delMat i (pathMat A t)) *ᵥ offCol A i)) := by
  rw [permanent_eq_delMat_add_hessian _ i, pathMat_apply_self hdiag, one_mul]
  congr 1
  simp only [dotProduct, mulVec, Pi.star_apply, mul_sum, offCol]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [pathMat_apply_ne _ _ (Fin.succAbove_ne i j).symm, pathMat_apply_ne _ _ (Fin.succAbove_ne i k),
    ← hA.apply i (i.succAbove j)]
  ring


/-- The log-permanent `L(t) = log per(A(t))` along the interpolation path. -/
@[expose] noncomputable def pathLogPer (A : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) : ℝ :=
  Real.log (pathMat A t).permanent.re

/-- One-deletion ratio `p_i(t) = per(A(t)_{∖i}) / per(A(t))`. -/
@[expose] noncomputable def pathDelRatio (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (i : Fin (n + 1))
    (t : ℝ) : ℝ :=
  (delMat i (pathMat A t)).permanent.re / (pathMat A t).permanent.re

theorem permanent_updateCol_eq_sum (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (j : Fin (n + 1))
    (v : Fin (n + 1) → ℂ) :
    (M.updateCol j v).permanent = ∑ p, v p * (M.submatrix p.succAbove j.succAbove).permanent := by
  rw [permanent_eq_sum_minor_col _ j]
  refine sum_congr rfl fun p _ => ?_
  rw [updateCol_self]
  congr 2
  ext a b
  simp

theorem hasDerivAt_permanent_pathMat (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (t : ℝ) :
    HasDerivAt (fun s => (pathMat A s).permanent)
      (∑ j, ∑ p, (A p j - (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) p j) *
        ((pathMat A t).submatrix p.succAbove j.succAbove).permanent) t := by
  set E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := A - 1 with hE
  have hpq : ∀ (s : ℝ) p q, pathMat A s p q = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) p q +
      (s : ℂ) * E p q := fun s p q => by
    simp only [pathMat_apply, hE, Matrix.sub_apply, Matrix.one_apply]
    split_ifs <;> push_cast <;> ring
  have hd : ∀ p q, HasDerivAt (fun s : ℝ => pathMat A s p q) (E p q) t := fun p q => by
    simp_rw [hpq]
    simpa using ((hasDerivAt_id t).ofReal_comp.mul_const (E p q)).const_add
      ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) p q)
  have hsum := HasDerivAt.sum (u := univ) fun (σ : Equiv.Perm (Fin (n + 1))) _ =>
    HasDerivAt.finsetProd (u := univ) fun i _ => hd (σ i) i
  have hfun : (fun s => (pathMat A s).permanent) =
      ∑ σ : Equiv.Perm (Fin (n + 1)), ∏ i, fun s => pathMat A s (σ i) i := by
    funext s; simp [Matrix.permanent, Finset.sum_apply, Finset.prod_apply]
  rw [hfun]
  convert hsum using 1
  refine Eq.trans ?_ Finset.sum_comm
  refine sum_congr rfl fun j _ => ?_
  have hcol := permanent_updateCol_eq_sum (pathMat A t) j (fun p => E p j)
  simp only [hE, Matrix.sub_apply] at hcol
  rw [← hcol, Matrix.permanent]
  refine sum_congr rfl fun σ _ => ?_
  rw [← mul_prod_erase _ _ (mem_univ j), updateCol_self, smul_eq_mul, mul_comm]
  congr 1
  refine prod_congr rfl fun l hl => ?_
  rw [updateCol_ne (ne_of_mem_erase hl)]

theorem ofReal_mul_deriv_permanent_pathMat (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (t : ℝ) :
    (t : ℂ) * ∑ j, ∑ p, (A p j - (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) p j) *
        ((pathMat A t).submatrix p.succAbove j.succAbove).permanent =
      ∑ j, ((pathMat A t).permanent - (delMat j (pathMat A t)).permanent) := by
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum, permanent_eq_sum_minor_col (pathMat A t) j]
  have hdel : (delMat j (pathMat A t)).permanent = ∑ p,
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) p j *
        ((pathMat A t).submatrix p.succAbove j.succAbove).permanent := by
    simp [Matrix.one_apply, delMat]
  rw [hdel, ← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [pathMat_apply, Matrix.one_apply]
  split_ifs <;> push_cast <;> ring

/-- **Path derivative.** -/
theorem hasDerivAt_pathLogPer {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hA : A.PosSemidef)
    (hdiag : ∀ i, A i i = 1) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    HasDerivAt (pathLogPer A) (t⁻¹ * ∑ i, (1 - pathDelRatio A i t)) t := by
  have hP := hasDerivAt_permanent_pathMat A t
  set D := ∑ j, ∑ p, (A p j - (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) p j) *
    ((pathMat A t).submatrix p.succAbove j.succAbove).permanent with hD
  have hre := (Complex.reCLM.hasFDerivAt (x := (pathMat A t).permanent)).comp_hasDerivAt t hP
  have hpos : 0 < (pathMat A t).permanent.re :=
    lt_of_lt_of_le one_pos (one_le_permanent_pathMat hA hdiag ht0.le ht1)
  have hlog := hre.log hpos.ne'
  have hfun : pathLogPer A =
      fun y => Real.log ((⇑Complex.reCLM ∘ fun s => (pathMat A s).permanent) y) := rfl
  rw [hfun]
  convert hlog using 1
  simp only [Function.comp_apply, Complex.reCLM_apply]
  have hmul := congrArg Complex.re (ofReal_mul_deriv_permanent_pathMat A t)
  rw [← hD, Complex.re_ofReal_mul] at hmul
  simp only [Complex.re_sum, Complex.sub_re] at hmul
  have hDre : D.re = t⁻¹ * ∑ j, ((pathMat A t).permanent.re -
      (delMat j (pathMat A t)).permanent.re) := by
    rw [← hmul]; field_simp
  rw [hDre, eq_div_iff hpos.ne', mul_assoc, sum_mul]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [pathDelRatio, sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']

theorem pathDelRatio_le_one {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hA : A.PosSemidef)
    (hdiag : ∀ i, A i i = 1) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (i : Fin (n + 1)) :
    pathDelRatio A i t ≤ 1 := by
  have hpos : 0 < (pathMat A t).permanent.re :=
    lt_of_lt_of_le one_pos (one_le_permanent_pathMat hA hdiag ht0 ht1)
  have h := re_mul_permanent_delMat_le (posSemidef_pathMat hA ht0 ht1) i
  rw [pathMat_apply_self hdiag, Complex.one_re, one_mul] at h
  exact (div_le_one hpos).mpr h

theorem deriv_pathLogPer_nonneg {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hA : A.PosSemidef)
    (hdiag : ∀ i, A i i = 1) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    0 ≤ deriv (pathLogPer A) t := by
  rw [(hasDerivAt_pathLogPer hA hdiag ht0 ht1).deriv]
  exact mul_nonneg (inv_nonneg.mpr ht0.le) (sum_nonneg fun i _ =>
    sub_nonneg.mpr (pathDelRatio_le_one hA hdiag ht0.le ht1 i))

theorem monotoneOn_pathLogPer {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hA : A.PosSemidef)
    (hdiag : ∀ i, A i i = 1) : MonotoneOn (pathLogPer A) (Set.Icc 0 1) := by
  have hcont : Continuous fun s => (pathMat A s).permanent.re := by
    refine Complex.continuous_re.comp ?_
    exact continuous_iff_continuousAt.mpr fun s => (hasDerivAt_permanent_pathMat A s).continuousAt
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
  · refine (hcont.continuousOn).log fun s hs => ?_
    exact (lt_of_lt_of_le one_pos (one_le_permanent_pathMat hA hdiag hs.1 hs.2)).ne'
  · rw [interior_Icc]
    exact fun s hs => (hasDerivAt_pathLogPer hA hdiag hs.1 hs.2.le).differentiableAt
      |>.differentiableWithinAt
  · rw [interior_Icc]
    exact fun s hs => deriv_pathLogPer_nonneg hA hdiag hs.1 hs.2.le

/-- **Row expansion.** -/
theorem one_sub_pathDelRatio_eq {m : ℕ} {A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ}
    (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (i : Fin (m + 2)) :
    1 - pathDelRatio A i t = t ^ 2 *
      (star (offCol A i) ⬝ᵥ (permHessian (delMat i (pathMat A t)) *ᵥ offCol A i)).re /
        (pathMat A t).permanent.re := by
  have hpos : 0 < (pathMat A t).permanent.re :=
    lt_of_lt_of_le one_pos (one_le_permanent_pathMat hA hdiag ht0 ht1)
  have h := congrArg Complex.re (permanent_pathMat_eq_hessian hA.isHermitian hdiag t i)
  rw [Complex.add_re, ← Complex.ofReal_pow, Complex.re_ofReal_mul] at h
  rw [pathDelRatio, eq_div_iff hpos.ne', sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
  linarith


/-- Two-deletion ratio `p_{i,k}(t)` with `k = i.succAbove j`: delete `i`, then the `j`-th of the
remaining indices. -/
@[expose] noncomputable def pathDelRatio₂ (A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ)
    (i : Fin (n + 2))
    (j : Fin (n + 1)) (t : ℝ) : ℝ :=
  (delMat j (delMat i (pathMat A t))).permanent.re / (pathMat A t).permanent.re

theorem permanent_sub_single (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (i : Fin (n + 1))
    (a : ℂ) : (M - Matrix.single i i a).permanent = M.permanent - a * (delMat i M).permanent := by
  rw [permanent_eq_sum_minor _ i, permanent_eq_sum_minor M i]
  have hsub : ∀ q : Fin (n + 1), (M - Matrix.single i i a).submatrix i.succAbove q.succAbove =
      M.submatrix i.succAbove q.succAbove := fun q => by
    ext x y; simp [(Fin.succAbove_ne i x).symm]
  simp only [hsub, Matrix.sub_apply, Matrix.single_apply, true_and, sub_mul, sum_sub_distrib]
  congr 1
  simp [delMat]

theorem delMat_sub_single (M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) (i : Fin (n + 2))
    (j : Fin (n + 1)) (a : ℂ) :
    delMat i (M - Matrix.single (i.succAbove j) (i.succAbove j) a) =
      delMat i M - Matrix.single j j a := by
  ext x y; simp [delMat, Matrix.single_apply]

/-- **Two-deletion lower bound.** -/
theorem pathDelRatio₂_ge {A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ} (hA : A.PosSemidef)
    (hdiag : ∀ i, A i i = 1) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (i : Fin (n + 2))
    (j : Fin (n + 1)) :
    (1 - t)⁻¹ * (pathDelRatio A i t + pathDelRatio A (i.succAbove j) t - (1 - t)⁻¹) ≤
      pathDelRatio₂ A i j t := by
  set c : ℝ := 1 - t with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  set M := pathMat A t with hM
  set k := i.succAbove j with hk
  have hpos : 0 < M.permanent.re :=
    lt_of_lt_of_le one_pos (one_le_permanent_pathMat hA hdiag ht0.le ht1.le)
  have hD : (M - Matrix.single k k (c : ℂ) - Matrix.single i i (c : ℂ)).PosSemidef := by
    have heq : M - Matrix.single k k (c : ℂ) - Matrix.single i i (c : ℂ) =
        (t : ℂ) • A + Matrix.diagonal fun p => if p = i ∨ p = k then (0 : ℂ) else (c : ℂ) := by
      ext p q
      simp only [hM, Matrix.sub_apply, pathMat_apply, Matrix.single_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
      have hki : k ≠ i := Fin.succAbove_ne i j
      by_cases hpq : p = q
      · rw [← hpq]
        by_cases hpi : p = i
        · rw [hpi]; simp [hki, hdiag, hc]
        · by_cases hpk : p = k
          · rw [hpk]; simp [hki, Ne.symm hki, hdiag, hc]
          · simp [hpi, hpk, Ne.symm hpi, Ne.symm hpk, hdiag, hc]
      · have h1 : ¬(k = p ∧ k = q) := fun h => hpq (h.1.symm.trans h.2)
        have h2 : ¬(i = p ∧ i = q) := fun h => hpq (h.1.symm.trans h.2)
        simp [hpq, h1, h2]
    rw [heq]
    refine (hA.smul (Complex.zero_le_real.mpr ht0.le)).add (PosSemidef.diagonal fun p => ?_)
    dsimp only
    split_ifs
    · exact le_rfl
    · exact Complex.zero_le_real.mpr hc0.le
  have hnn := permanent_nonneg_of_posSemidef hD
  rw [permanent_sub_single, permanent_sub_single, delMat_sub_single, permanent_sub_single] at hnn
  simp only [Complex.sub_re, Complex.re_ofReal_mul] at hnn
  rw [pathDelRatio₂, pathDelRatio, pathDelRatio, ← hM, le_div_iff₀ hpos]
  have hc2 : c⁻¹ * c = 1 := inv_mul_cancel₀ hc0.ne'
  have key : c⁻¹ * ((delMat i M).permanent.re / M.permanent.re +
      (delMat k M).permanent.re / M.permanent.re - c⁻¹) * M.permanent.re =
      c⁻¹ * c⁻¹ * (c * (delMat i M).permanent.re + c * (delMat k M).permanent.re -
        M.permanent.re) := by
    field_simp
  rw [key]
  have : c * (delMat i M).permanent.re + c * (delMat k M).permanent.re - M.permanent.re ≤
      c * c * (delMat j (delMat i M)).permanent.re := by linarith
  calc c⁻¹ * c⁻¹ * (c * (delMat i M).permanent.re + c * (delMat k M).permanent.re -
        M.permanent.re)
      ≤ c⁻¹ * c⁻¹ * (c * c * (delMat j (delMat i M)).permanent.re) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = (delMat j (delMat i M)).permanent.re := by field_simp


end PathM2

/-! ### Gaussian gradient floor -/

theorem integral_id_stdComplexGaussianOne : ∫ x, x ∂stdComplexGaussianOne = 0 := by
  simpa using integral_pow_mul_conj_pow_stdComplexGaussianOne 1 0

theorem integral_conj_stdComplexGaussianOne :
    ∫ x, (starRingEnd ℂ) x ∂stdComplexGaussianOne = 0 := by
  simpa using integral_pow_mul_conj_pow_stdComplexGaussianOne 0 1

theorem integral_mul_conj_stdComplexGaussianOne :
    ∫ x, x * (starRingEnd ℂ) x ∂stdComplexGaussianOne = 1 := by
  simpa using integral_pow_mul_conj_pow_stdComplexGaussianOne 1 1

theorem integrable_id_stdComplexGaussianOne :
    Integrable (fun x : ℂ => x) stdComplexGaussianOne := by
  simpa using integrable_pow_mul_conj_pow_stdComplexGaussianOne 1 0

theorem integrable_conj_stdComplexGaussianOne :
    Integrable (fun x : ℂ => (starRingEnd ℂ) x) stdComplexGaussianOne := by
  simpa using integrable_pow_mul_conj_pow_stdComplexGaussianOne 0 1

theorem integrable_mul_conj_stdComplexGaussianOne :
    Integrable (fun x : ℂ => x * (starRingEnd ℂ) x) stdComplexGaussianOne := by
  simpa using integrable_pow_mul_conj_pow_stdComplexGaussianOne 1 1

/-- Expectation of one affine factor `(a + s x) * conj (a + s x)` with optional deletions. -/
theorem integral_affine_factor (a : ℂ) (s : ℝ) (P Q : Prop) [Decidable P] [Decidable Q] :
    ∫ x, (if P then 1 else a + s * x) * (if Q then 1 else star (a + s * x))
        ∂stdComplexGaussianOne =
      (if P then 1 else a) * (if Q then 1 else star a) +
        (if ¬P ∧ ¬Q then ((s ^ 2 : ℝ) : ℂ) else 0) := by
  have hx := integrable_id_stdComplexGaussianOne
  have hcx := integrable_conj_stdComplexGaussianOne
  have hxx := integrable_mul_conj_stdComplexGaussianOne
  by_cases hP : P <;> by_cases hQ : Q
  · simp [hP, hQ]
  · simp only [hP, hQ, ↓reduceIte, one_mul, not_true_eq_false, false_and, add_zero,
      star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [integral_add (integrable_const _) (hcx.const_mul _), integral_const, integral_const_mul,
      integral_conj_stdComplexGaussianOne]
    simp
  · simp only [hP, hQ, ↓reduceIte, mul_one, not_true_eq_false, and_false, add_zero]
    rw [integral_add (integrable_const _) (hx.const_mul _), integral_const, integral_const_mul,
      integral_id_stdComplexGaussianOne]
    simp
  · simp only [hP, hQ, not_false_eq_true, and_self, ↓reduceIte, star_add, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    have hexp : ∀ x : ℂ, (a + s * x) * ((starRingEnd ℂ) a + s * (starRingEnd ℂ) x) =
        a * (starRingEnd ℂ) a + (s * a) * (starRingEnd ℂ) x +
          ((s * (starRingEnd ℂ) a) * x + ((s ^ 2 : ℝ) : ℂ) * (x * (starRingEnd ℂ) x)) := fun x => by
      push_cast; ring
    simp_rw [hexp]
    have h1 : Integrable (fun x : ℂ => a * (starRingEnd ℂ) a + s * a * (starRingEnd ℂ) x)
        stdComplexGaussianOne := (integrable_const _).add (hcx.const_mul _)
    have h2 : Integrable (fun x : ℂ => s * (starRingEnd ℂ) a * x +
        ((s ^ 2 : ℝ) : ℂ) * (x * (starRingEnd ℂ) x)) stdComplexGaussianOne :=
      (hx.const_mul _).add (hxx.const_mul _)
    rw [integral_add h1 h2, integral_add (integrable_const _) (hcx.const_mul _),
      integral_add (hx.const_mul _) (hxx.const_mul _), integral_const, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_conj_stdComplexGaussianOne,
      integral_id_stdComplexGaussianOne, integral_mul_conj_stdComplexGaussianOne]
    simp

/-- Product version of `integral_affine_factor` over independent coordinates. -/
theorem integral_prod_affine_factor {ι : Type*} [Fintype ι] (η : ι → ℂ) (s : ℝ)
    (P Q : ι → Prop) [DecidablePred P] [DecidablePred Q] :
    ∫ ξ, ∏ l, (if P l then 1 else η l + s * ξ l) * (if Q l then 1 else star (η l + s * ξ l))
        ∂stdComplexGaussian ι =
      ∏ l, ((if P l then 1 else η l) * (if Q l then 1 else star (η l)) +
        (if ¬P l ∧ ¬Q l then ((s ^ 2 : ℝ) : ℂ) else 0)) := by
  rw [stdComplexGaussian, integral_fintype_prod_eq_prod (f := fun l x =>
    (if P l then 1 else η l + s * x) * (if Q l then 1 else star (η l + s * x)))]
  exact prod_congr rfl fun l _ => integral_affine_factor _ _ _ _

theorem sumPiEquivProdPi_symm_apply {κ ι : Type*} (z : κ → ℂ) (ξ : ι → ℂ) :
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : κ ⊕ ι => ℂ)).symm (z, ξ) = Sum.elim z ξ := by
  funext x; cases x <;> rfl

theorem integrable_and_integral_stdComplexGaussian_sum {κ ι E : Type*} [Fintype κ] [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : (κ ⊕ ι → ℂ) → E}
    (hF : Integrable F (stdComplexGaussian (κ ⊕ ι))) :
    Integrable (fun z => ∫ ξ, F (Sum.elim z ξ) ∂stdComplexGaussian ι) (stdComplexGaussian κ) ∧
      ∫ w, F w ∂stdComplexGaussian (κ ⊕ ι) =
        ∫ z, ∫ ξ, F (Sum.elim z ξ) ∂stdComplexGaussian ι ∂stdComplexGaussian κ := by
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : κ ⊕ ι => ℂ)
  have hmp : MeasurePreserving e (stdComplexGaussian (κ ⊕ ι))
      ((stdComplexGaussian κ).prod (stdComplexGaussian ι)) :=
    measurePreserving_sumPiEquivProdPi _
  have hFe : Integrable (F ∘ e.symm) ((stdComplexGaussian κ).prod (stdComplexGaussian ι)) :=
    (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hF
  have hpt : ∀ z ξ, (F ∘ e.symm) (z, ξ) = F (Sum.elim z ξ) := fun z ξ => by
    simp only [Function.comp_apply, e, sumPiEquivProdPi_symm_apply]
  refine ⟨?_, ?_⟩
  · simpa only [hpt] using hFe.integral_prod_left
  · have hpt' : ∀ z ξ, F (e.symm (z, ξ)) = F (Sum.elim z ξ) := hpt
    rw [← hmp.symm.integral_comp' F]
    simpa only [Function.comp_apply, hpt'] using integral_prod _ hFe


section AugGram

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Augmented Gram vectors `(b p, s e_p)`, realizing `s ^ 2 I + B` for `B = Gram(b)`. -/
@[expose] def augGram (b : ι → κ → ℂ) (s : ℝ) : ι → κ ⊕ ι → ℂ :=
  fun p => Sum.elim (b p) (fun l => if l = p then (s : ℂ) else 0)

theorem augGram_gram (b : ι → κ → ℂ) (s : ℝ) (p q : ι) :
    ∑ r, augGram b s p r * star (augGram b s q r) =
      (∑ r, b p r * star (b q r)) + if p = q then ((s ^ 2 : ℝ) : ℂ) else 0 := by
  rw [Fintype.sum_sum_type]
  congr 1
  simp only [augGram, Sum.elim_inr, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  by_cases h : p = q
  · subst h; simp [sq]
  · simp [h]

theorem augGram_apply_elim (b : ι → κ → ℂ) (s : ℝ) (p : ι) (z : κ → ℂ) (ξ : ι → ℂ) :
    ∑ r, augGram b s p r * Sum.elim z ξ r = (∑ r, b p r * z r) + s * ξ p := by
  rw [Fintype.sum_sum_type]
  simp [augGram]

/-- Integrating out the `s e_p` coordinates of the augmented Gaussian. -/
theorem integral_augGram_split (b : ι → κ → ℂ) (s : ℝ) (P Q : ι → Prop) [DecidablePred P]
    [DecidablePred Q]
    (hint : Integrable (fun w : κ ⊕ ι → ℂ => ∏ l, (if P l then 1 else ∑ r, augGram b s l r * w r) *
      (if Q l then 1 else star (∑ r, augGram b s l r * w r))) (stdComplexGaussian (κ ⊕ ι))) :
    Integrable (fun z : κ → ℂ => ∏ l, ((if P l then 1 else ∑ r, b l r * z r) *
        (if Q l then 1 else star (∑ r, b l r * z r)) +
          (if ¬P l ∧ ¬Q l then ((s ^ 2 : ℝ) : ℂ) else 0))) (stdComplexGaussian κ) ∧
      ∫ w, (∏ l, (if P l then 1 else ∑ r, augGram b s l r * w r) *
        (if Q l then 1 else star (∑ r, augGram b s l r * w r))) ∂stdComplexGaussian (κ ⊕ ι) =
      ∫ z, ∏ l, ((if P l then 1 else ∑ r, b l r * z r) *
        (if Q l then 1 else star (∑ r, b l r * z r)) +
          (if ¬P l ∧ ¬Q l then ((s ^ 2 : ℝ) : ℂ) else 0)) ∂stdComplexGaussian κ := by
  obtain ⟨hi, he⟩ := integrable_and_integral_stdComplexGaussian_sum hint
  have hin : ∀ z : κ → ℂ, ∫ ξ, (∏ l, (if P l then 1 else ∑ r, augGram b s l r * Sum.elim z ξ r) *
      (if Q l then 1 else star (∑ r, augGram b s l r * Sum.elim z ξ r))) ∂stdComplexGaussian ι =
      ∏ l, ((if P l then 1 else ∑ r, b l r * z r) *
        (if Q l then 1 else star (∑ r, b l r * z r)) +
          (if ¬P l ∧ ¬Q l then ((s ^ 2 : ℝ) : ℂ) else 0)) := fun z => by
    simp_rw [augGram_apply_elim]
    exact integral_prod_affine_factor (fun l => ∑ r, b l r * z r) s P Q
  simp_rw [hin] at hi he
  exact ⟨hi, he⟩

end AugGram


section GradientFloor

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Pointwise product formula behind the Gaussian gradient floor. -/
theorem prod_factor_eq (η : ι → ℂ) {c : ℝ} (hc : 0 < c) (j k : ι) :
    ∏ l, ((if l = k then 1 else η l) * (if l = j then 1 else star (η l)) +
        (if ¬l = k ∧ ¬l = j then (c : ℂ) else 0)) =
      (∏ l, ((‖η l‖ ^ 2 + c : ℝ) : ℂ)) * (η j / ((‖η j‖ ^ 2 + c : ℝ) : ℂ)) *
          star (η k / ((‖η k‖ ^ 2 + c : ℝ) : ℂ)) +
        if j = k then (c : ℂ) * (∏ l, ((‖η l‖ ^ 2 + c : ℝ) : ℂ)) /
          ((‖η j‖ ^ 2 + c : ℝ) : ℂ) ^ 2 else 0 := by
  set W : ι → ℂ := fun l => ((‖η l‖ ^ 2 + c : ℝ) : ℂ) with hW
  have hWne : ∀ l, W l ≠ 0 := fun l => by
    simp only [hW]; exact_mod_cast (by positivity : (0 : ℝ) < ‖η l‖ ^ 2 + c).ne'
  have hWl : ∀ l, η l * star (η l) + c = W l := fun l => by
    simp only [hW, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  have hWs : ∀ l, star (W l) = W l := fun l => by simp [hW, Complex.conj_ofReal]
  have hWj : ∀ l, ((‖η l‖ ^ 2 + c : ℝ) : ℂ) = W l := fun l => by rw [hW]
  simp only [hWj]
  clear_value W
  have hprod : ∏ l, W l = W j * ∏ l ∈ univ.erase j, W l := (mul_prod_erase _ _ (mem_univ j)).symm
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    have hfac : ∀ l, ((if l = j then 1 else η l) * (if l = j then 1 else star (η l)) +
        (if ¬l = j ∧ ¬l = j then (c : ℂ) else 0)) = if l = j then 1 else W l := fun l => by
      by_cases h : l = j
      · simp [h]
      · simp only [h, ↓reduceIte, not_false_eq_true, and_self]; exact hWl l
    rw [prod_congr rfl fun l _ => hfac l, ← mul_prod_erase _ _ (mem_univ j), ite_eq_left rfl,
      one_mul, prod_congr rfl fun l hl => ite_eq_right (ne_of_mem_erase hl), hprod, star_div₀, hWs]
    have hw := hWne j
    set P := ∏ l ∈ univ.erase j, W l
    calc P = P * ((η j * star (η j) + c) / W j) := by rw [hWl j, div_self hw, mul_one]
      _ = W j * P * (η j / W j) * (star (η j) / W j) + c * (W j * P) / W j ^ 2 := by
        field_simp
  · have hfac : ∀ l, ((if l = k then 1 else η l) * (if l = j then 1 else star (η l)) +
        (if ¬l = k ∧ ¬l = j then (c : ℂ) else 0)) =
        W l * ((if l = j then η l / W l else 1) * (if l = k then star (η l) / W l else 1)) :=
      fun l => by
        by_cases h1 : l = j
        · subst h1; simp only [hjk, ↓reduceIte, mul_one, not_true_eq_false, and_false,
            add_zero]; field_simp [hWne l]
        · by_cases h2 : l = k
          · subst h2; simp only [h1, ↓reduceIte, one_mul, not_true_eq_false, false_and,
              add_zero]; field_simp [hWne l]
          · simp only [h1, h2, ↓reduceIte, not_false_eq_true, and_self, mul_one]; exact hWl l
    rw [prod_congr rfl fun l _ => hfac l, prod_mul_distrib, prod_mul_distrib, prod_ite_eq',
      prod_ite_eq', ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _),
      ite_eq_right hjk, add_zero, star_div₀, hWs,
      mul_assoc]

/-- Completing the square in the Gaussian gradient floor. -/
theorem quadratic_prod_factor_ge (η u : ι → ℂ) {c : ℝ} (hc : 0 < c) :
    c * ∑ j, ‖u j‖ ^ 2 * ((∏ l, (‖η l‖ ^ 2 + c)) / (‖η j‖ ^ 2 + c) ^ 2) ≤
      (∑ j, star (u j) * ∑ k, (∏ l, ((if l = k then 1 else η l) *
        (if l = j then 1 else star (η l)) + (if ¬l = k ∧ ¬l = j then (c : ℂ) else 0))) *
          u k).re := by
  simp_rw [prod_factor_eq η hc]
  set w : ι → ℂ := fun l => ((‖η l‖ ^ 2 + c : ℝ) : ℂ) with hw
  set Wc : ℂ := ∏ l, w l with hWc
  have hwj : ∀ l, ((‖η l‖ ^ 2 + c : ℝ) : ℂ) = w l := fun l => rfl
  simp only [hwj]
  set S : ℂ := ∑ k, η k / w k * star (u k) with hS
  have hwne : ∀ l, w l ≠ 0 := fun l => by
    simp only [hw]; exact_mod_cast (by positivity : (0 : ℝ) < ‖η l‖ ^ 2 + c).ne'
  have hstarS : star S = ∑ k, star (η k / w k) * u k := by
    rw [hS, star_sum]
    exact sum_congr rfl fun k _ => by rw [star_mul', star_star, mul_comm]
  have h1 : ∀ j, ∑ k, (Wc * (η j / w j) * star (η k / w k) +
      (if j = k then (c : ℂ) * Wc / w j ^ 2 else 0)) * u k =
      Wc * (η j / w j) * star S + (c : ℂ) * Wc / w j ^ 2 * u j := fun j => by
    simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, hstarS, Finset.mul_sum, mul_assoc]
  simp_rw [h1, mul_add, sum_add_distrib]
  have h2 : ∑ j, star (u j) * (Wc * (η j / w j) * star S) = Wc * S * star S := by
    simp only [hS, Finset.sum_mul, Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_; ring
  have hWreal : Wc = ((∏ l, (‖η l‖ ^ 2 + c) : ℝ) : ℂ) := by simp [hWc, hw]
  have h3 : ∀ j, star (u j) * ((c : ℂ) * Wc / w j ^ 2 * u j) =
      ((c * (‖u j‖ ^ 2 * ((∏ l, (‖η l‖ ^ 2 + c)) / (‖η j‖ ^ 2 + c) ^ 2)) : ℝ) : ℂ) := fun j => by
    rw [hWreal, hw]
    have : star (u j) * u j = (‖u j‖ : ℂ) ^ 2 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    push_cast
    rw [← this]; ring
  have h4 : Wc * S * star S = ((∏ l, (‖η l‖ ^ 2 + c)) * ‖S‖ ^ 2 : ℝ) := by
    rw [hWreal, mul_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  simp_rw [h2, h3, h4]
  rw [Complex.add_re, ← Complex.ofReal_sum, Complex.ofReal_re, Complex.ofReal_re, ← mul_sum]
  have : 0 ≤ (∏ l, (‖η l‖ ^ 2 + c)) * ‖S‖ ^ 2 :=
    mul_nonneg (prod_nonneg fun l _ => by positivity) (sq_nonneg _)
  linarith

theorem prod_factor_self_eq (η : ι → ℂ) {c : ℝ} (hc : 0 < c) (j : ι) :
    ∏ l, ((if l = j then 1 else η l) * (if l = j then 1 else star (η l)) +
        (if ¬l = j ∧ ¬l = j then (c : ℂ) else 0)) =
      (((∏ l, (‖η l‖ ^ 2 + c)) / (‖η j‖ ^ 2 + c) : ℝ) : ℂ) := by
  rw [prod_factor_eq η hc j j, ite_eq_left rfl]
  simp only [star_div₀, Complex.star_def, Complex.conj_ofReal]
  push_cast
  have hne : ((‖η j‖ : ℂ) ^ 2 + c) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < ‖η j‖ ^ 2 + c).ne'
  have hnorm : η j * (starRingEnd ℂ) (η j) = (‖η j‖ : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  set W : ℂ := ∏ l, ((‖η l‖ : ℂ) ^ 2 + c)
  calc W * (η j / ((‖η j‖ : ℂ) ^ 2 + c)) * ((starRingEnd ℂ) (η j) / ((‖η j‖ : ℂ) ^ 2 + c)) +
        c * W / ((‖η j‖ : ℂ) ^ 2 + c) ^ 2
      = W * (η j * (starRingEnd ℂ) (η j) + c) / ((‖η j‖ : ℂ) ^ 2 + c) ^ 2 := by
        field_simp
    _ = W / ((‖η j‖ : ℂ) ^ 2 + c) := by rw [hnorm]; field_simp

/-- Cauchy–Schwarz in the form `(∫ X Y)² / ∫ X ≤ ∫ X Y²` for `X ≥ 0`. -/
theorem sq_integral_mul_div_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {X Y : α → ℝ}
    (hX0 : ∀ a, 0 ≤ X a) (hX : Integrable X μ) (hXY : Integrable (fun a => X a * Y a) μ)
    (hXY2 : Integrable (fun a => X a * Y a ^ 2) μ) (hpos : 0 < ∫ a, X a ∂μ) :
    (∫ a, X a * Y a ∂μ) ^ 2 / ∫ a, X a ∂μ ≤ ∫ a, X a * Y a ^ 2 ∂μ := by
  set lam := (∫ a, X a * Y a ∂μ) / ∫ a, X a ∂μ
  have h0 : 0 ≤ ∫ a, X a * (Y a - lam) ^ 2 ∂μ :=
    integral_nonneg fun a => mul_nonneg (hX0 a) (sq_nonneg _)
  have hexp : ∫ a, X a * (Y a - lam) ^ 2 ∂μ =
      ∫ a, X a * Y a ^ 2 ∂μ - 2 * lam * ∫ a, X a * Y a ∂μ + lam ^ 2 * ∫ a, X a ∂μ := by
    have : ∀ a, X a * (Y a - lam) ^ 2 = X a * Y a ^ 2 - 2 * lam * (X a * Y a) + lam ^ 2 * X a :=
      fun a => by ring
    simp_rw [this]
    have h1 : Integrable (fun a => X a * Y a ^ 2 - 2 * lam * (X a * Y a)) μ :=
      hXY2.sub (hXY.const_mul _)
    rw [integral_add h1 (hX.const_mul _), integral_sub hXY2 (hXY.const_mul _), integral_const_mul,
      integral_const_mul]
  rw [hexp] at h0
  have : lam ^ 2 * ∫ a, X a ∂μ = lam * ∫ a, X a * Y a ∂μ := by
    simp only [lam]; field_simp
  have h2 : (∫ a, X a * Y a ∂μ) ^ 2 / ∫ a, X a ∂μ = lam * ∫ a, X a * Y a ∂μ := by
    simp only [lam]; field_simp
  linarith

end GradientFloor

/-- Gaussian representation of `per(c I + Gram(b))`: integrating out the `√c e_p` directions of
the augmented Gaussian gives `per(c I + B) = E ∏ l, (|η_l|² + c)` with `η_l = ⟨b l, z⟩`. -/
theorem integrable_and_integral_prod_normSq_add {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (b : ι → κ → ℂ) {c : ℝ} (hc : 0 ≤ c) {D : Matrix ι ι ℂ}
    (hD : ∀ p q, D p q = (∑ r, b p r * star (b q r)) + if p = q then (c : ℂ) else 0) :
    Integrable (fun z => ((∏ l, (‖∑ r, b l r * z r‖ ^ 2 + c) : ℝ) : ℂ)) (stdComplexGaussian κ) ∧
      D.permanent = ∫ z, ((∏ l, (‖∑ r, b l r * z r‖ ^ 2 + c) : ℝ) : ℂ) ∂stdComplexGaussian κ := by
  set s : ℝ := Real.sqrt c
  have hs2 : s ^ 2 = c := Real.sq_sqrt hc
  have hDg : ∀ p q, D p q = ∑ r, augGram b s p r * star (augGram b s q r) := fun p q => by
    rw [augGram_gram, hs2, hD]
  have hw := integral_wick (augGram b s) (augGram b s)
  have hiw := integrable_wick (augGram b s) (augGram b s)
  have hM : (Matrix.of fun a a' => ∑ r, augGram b s a r * star (augGram b s a' r)) = D := by
    ext a a'; simp [hDg]
  have hpt : ∀ w : κ ⊕ ι → ℂ,
      ∏ a, (∑ r, augGram b s a r * w r) * star (∑ r, augGram b s a r * w r) =
      ∏ l, (if (fun _ => False) l then 1 else ∑ r, augGram b s l r * w r) *
        (if (fun _ => False) l then 1 else star (∑ r, augGram b s l r * w r)) := by
    intro w; simp
  obtain ⟨hi, he⟩ := integral_augGram_split b s (fun _ => False) (fun _ => False)
    (hiw.congr (ae_of_all _ hpt))
  have hpt2 : ∀ z : κ → ℂ, ∏ l, ((if (fun _ => False) l then 1 else ∑ r, b l r * z r) *
      (if (fun _ => False) l then 1 else star (∑ r, b l r * z r)) +
        (if ¬(fun _ => False) l ∧ ¬(fun _ => False) l then ((s ^ 2 : ℝ) : ℂ) else 0)) =
      ((∏ l, (‖∑ r, b l r * z r‖ ^ 2 + c) : ℝ) : ℂ) := fun z => by
    simp only [↓reduceIte, not_false_eq_true, and_self, hs2, Complex.ofReal_prod]
    refine prod_congr rfl fun l _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  simp_rw [hpt2] at hi he
  refine ⟨hi, ?_⟩
  rw [← hM, ← hw]
  simp_rw [hpt]
  exact he

/-- **Gaussian gradient floor.** For `D = c I + B` with `c > 0` and `B ≽ 0`,
`u^* H_per(D) u / per(D) ≥ c ∑ j, |u j|² (per(D_{∖j}) / per(D))²`. -/
theorem gaussianGradientFloor {m : ℕ} {c : ℝ} (hc : 0 < c)
    {B D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} (hB : B.PosSemidef)
    (hD : D = (c : ℂ) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) + B)
    (u : Fin (m + 1) → ℂ) :
    c * ∑ j, ‖u j‖ ^ 2 * ((delMat j D).permanent.re / D.permanent.re) ^ 2 ≤
      (star u ⬝ᵥ (permHessian D *ᵥ u)).re / D.permanent.re := by
  obtain ⟨b, hb⟩ := exists_gram_of_posSemidef hB
  set s : ℝ := Real.sqrt c with hs
  have hs2 : s ^ 2 = c := Real.sq_sqrt hc.le
  have hDg : ∀ p q, D p q = ∑ r, augGram b s p r * star (augGram b s q r) := by
    intro p q
    rw [augGram_gram, hs2, ← hb, hD]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    split_ifs <;> ring
  set γ := stdComplexGaussian (Fin (m + 1)) with hγ
  set η : (Fin (m + 1) → ℂ) → Fin (m + 1) → ℂ := fun z l => ∑ r, b l r * z r with hη
  set F : Fin (m + 1) → Fin (m + 1) → (Fin (m + 1) → ℂ) → ℂ := fun k j z =>
    ∏ l, ((if l = k then 1 else η z l) * (if l = j then 1 else star (η z l)) +
      (if ¬l = k ∧ ¬l = j then (c : ℂ) else 0)) with hF
  have hminor : ∀ j k, Integrable (F k j) γ ∧
      (D.submatrix k.succAbove j.succAbove).permanent = ∫ z, F k j z ∂γ := by
    intro j k
    have hw := integral_wick (fun a => augGram b s (k.succAbove a))
      (fun a => augGram b s (j.succAbove a))
    have hiw := integrable_wick (fun a => augGram b s (k.succAbove a))
      (fun a => augGram b s (j.succAbove a))
    have hM : (Matrix.of fun a a' => ∑ r, augGram b s (k.succAbove a) r *
        star (augGram b s (j.succAbove a') r)) = D.submatrix k.succAbove j.succAbove := by
      ext a a'; simp [hDg]
    have hpt : ∀ w : Fin (m + 1) ⊕ Fin (m + 1) → ℂ,
        ∏ a, (∑ r, augGram b s (k.succAbove a) r * w r) *
          star (∑ r, augGram b s (j.succAbove a) r * w r) =
        ∏ l, (if l = k then 1 else ∑ r, augGram b s l r * w r) *
          (if l = j then 1 else star (∑ r, augGram b s l r * w r)) := by
      intro w
      rw [prod_mul_distrib, prod_mul_distrib,
        Fin.prod_univ_succAbove (fun l => if l = k then (1 : ℂ) else ∑ r, augGram b s l r * w r) k,
        Fin.prod_univ_succAbove
          (fun l => if l = j then (1 : ℂ) else star (∑ r, augGram b s l r * w r)) j]
      simp [Fin.succAbove_ne]
    obtain ⟨hi, he⟩ := integral_augGram_split b s (· = k) (· = j) (hiw.congr (ae_of_all _ hpt))
    rw [hs2] at hi he
    refine ⟨hi, ?_⟩
    rw [← hM, ← hw]
    simp_rw [hpt]
    exact he
  -- the full permanent
  have hper := integrable_and_integral_prod_normSq_add b hc.le (D := D) fun p q => by
    rw [hD, ← hb]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    split_ifs <;> ring
  set Wr : (Fin (m + 1) → ℂ) → ℝ := fun z => ∏ l, (‖η z l‖ ^ 2 + c) with hWr
  set R : Fin (m + 1) → (Fin (m + 1) → ℂ) → ℝ := fun j z => Wr z / (‖η z j‖ ^ 2 + c) with hR
  set T : Fin (m + 1) → (Fin (m + 1) → ℂ) → ℝ :=
    fun j z => Wr z / (‖η z j‖ ^ 2 + c) ^ 2 with hT
  have hFjj : ∀ j z, F j j z = (R j z : ℂ) := fun j z => prod_factor_self_eq (η z) hc j
  have hWr_int : Integrable Wr γ :=
    hper.1.re.congr (ae_of_all _ fun z => Complex.ofReal_re _)
  have hR_int : ∀ j, Integrable (R j) γ := fun j =>
    (hminor j j).1.re.congr (ae_of_all _ fun z => by
      change (F j j z).re = R j z
      rw [hFjj, Complex.ofReal_re])
  have hT_meas : ∀ j, AEStronglyMeasurable (T j) γ := fun j => by
    refine Measurable.aestronglyMeasurable ?_
    simp only [hT, hWr, hη]
    fun_prop
  have hT_int : ∀ j, Integrable (T j) γ := fun j => by
    refine ((hR_int j).div_const c).mono' (hT_meas j) (ae_of_all _ fun z => ?_)
    have hW0 : 0 ≤ Wr z := prod_nonneg fun l _ => by positivity
    have hw : c ≤ ‖η z j‖ ^ 2 + c := by nlinarith [sq_nonneg ‖η z j‖]
    rw [Real.norm_of_nonneg (by simp only [hT]; positivity)]
    simp only [hT, hR]
    rw [div_div, sq]
    exact div_le_div_of_nonneg_left hW0 (by positivity)
      (mul_le_mul_of_nonneg_left hw (by positivity))
  have hpD : D.permanent.re = ∫ z, Wr z ∂γ := by
    rw [hper.2, integral_complex_ofReal, Complex.ofReal_re]
  have hpj : ∀ j, (delMat j D).permanent.re = ∫ z, R j z ∂γ := fun j => by
    have h := (hminor j j).2
    rw [show delMat j D = D.submatrix j.succAbove j.succAbove from rfl, h]
    simp_rw [hFjj]
    rw [integral_complex_ofReal, Complex.ofReal_re]
  have hWlow : ∀ z, c ^ (m + 1) ≤ Wr z := fun z => by
    calc c ^ (m + 1) = ∏ _l : Fin (m + 1), c := by simp
      _ ≤ Wr z := Finset.prod_le_prod₀ (fun _ _ => hc.le) fun l _ => by
        nlinarith [sq_nonneg ‖η z l‖]
  have hpos : 0 < ∫ z, Wr z ∂γ := by
    have : ∫ _z, c ^ (m + 1) ∂γ ≤ ∫ z, Wr z ∂γ :=
      integral_mono (integrable_const _) hWr_int hWlow
    simp only [integral_const, smul_eq_mul, probReal_univ, one_mul] at this
    exact lt_of_lt_of_le (pow_pos hc _) this
  -- the quadratic form as an integral
  have hQ : star u ⬝ᵥ (permHessian D *ᵥ u) =
      ∫ z, ∑ j, star (u j) * ∑ k, F k j z * u k ∂γ := by
    rw [integral_finsetSum _ fun j _ => (integrable_finsetSum _ fun k _ =>
      ((hminor j k).1.mul_const _)).const_mul _]
    simp only [dotProduct, mulVec, Pi.star_apply, permHessian, Matrix.of_apply]
    refine sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, integral_finsetSum _ fun k _ => (hminor j k).1.mul_const _]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [integral_mul_const, (hminor j k).2]
  have hS_int : Integrable (fun z => ∑ j, star (u j) * ∑ k, F k j z * u k) γ :=
    integrable_finsetSum _ fun j _ => (integrable_finsetSum _ fun k _ =>
      ((hminor j k).1.mul_const _)).const_mul _
  have hQre : c * ∑ j, ‖u j‖ ^ 2 * ∫ z, T j z ∂γ ≤ (star u ⬝ᵥ (permHessian D *ᵥ u)).re := by
    have hre : ∫ z, (∑ j, star (u j) * ∑ k, F k j z * u k).re ∂γ =
        (∫ z, ∑ j, star (u j) * ∑ k, F k j z * u k ∂γ).re := integral_re hS_int
    rw [hQ, ← hre]
    have hG_int : Integrable (fun z => c * ∑ j, ‖u j‖ ^ 2 * T j z) γ :=
      (integrable_finsetSum _ fun j _ => (hT_int j).const_mul _).const_mul _
    calc c * ∑ j, ‖u j‖ ^ 2 * ∫ z, T j z ∂γ = ∫ z, c * ∑ j, ‖u j‖ ^ 2 * T j z ∂γ := by
          rw [integral_const_mul, integral_finsetSum _ fun j _ => (hT_int j).const_mul _]
          simp_rw [integral_const_mul]
      _ ≤ ∫ z, (∑ j, star (u j) * ∑ k, F k j z * u k).re ∂γ :=
          integral_mono hG_int hS_int.re fun z => quadratic_prod_factor_ge (η z) u hc
  have hCS : ∀ j, (∫ z, R j z ∂γ) ^ 2 / ∫ z, Wr z ∂γ ≤ ∫ z, T j z ∂γ := fun j => by
    have h := sq_integral_mul_div_le (μ := γ) (X := Wr) (Y := fun z => 1 / (‖η z j‖ ^ 2 + c))
      (fun z => prod_nonneg fun l _ => by positivity) hWr_int
      ((hR_int j).congr (ae_of_all _ fun z => div_eq_mul_one_div _ _))
      ((hT_int j).congr (ae_of_all _ fun z => by
        change Wr z / (‖η z j‖ ^ 2 + c) ^ 2 = Wr z * (1 / (‖η z j‖ ^ 2 + c)) ^ 2
        rw [_root_.one_div_pow, ← div_eq_mul_one_div]))
      hpos
    have e1 : ∫ z, Wr z * (1 / (‖η z j‖ ^ 2 + c)) ∂γ = ∫ z, R j z ∂γ :=
      integral_congr_ae (ae_of_all _ fun z => (div_eq_mul_one_div _ _).symm)
    have e2 : ∫ z, Wr z * (1 / (‖η z j‖ ^ 2 + c)) ^ 2 ∂γ = ∫ z, T j z ∂γ :=
      integral_congr_ae (ae_of_all _ fun z => by
        change Wr z * (1 / (‖η z j‖ ^ 2 + c)) ^ 2 = Wr z / (‖η z j‖ ^ 2 + c) ^ 2
        rw [_root_.one_div_pow, ← div_eq_mul_one_div])
    rwa [e1, e2] at h
  rw [le_div_iff₀ (hpD ▸ hpos), hpD]
  simp_rw [hpj]
  calc (c * ∑ j, ‖u j‖ ^ 2 * ((∫ z, R j z ∂γ) / ∫ z, Wr z ∂γ) ^ 2) * ∫ z, Wr z ∂γ
      = c * ∑ j, ‖u j‖ ^ 2 * ((∫ z, R j z ∂γ) ^ 2 / ∫ z, Wr z ∂γ) := by
        rw [mul_assoc, sum_mul]
        congr 1
        refine sum_congr rfl fun j _ => ?_
        field_simp
    _ ≤ c * ∑ j, ‖u j‖ ^ 2 * ∫ z, T j z ∂γ :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hCS j) (sq_nonneg _)) hc.le
    _ ≤ _ := hQre

/-! ### Good-set Frobenius differential inequality -/

/-- Per-index good-set bound combining the path-deletion and Gaussian gradient estimates. -/
theorem goodSet_one_sub_pathDelRatio_ge {m : ℕ} {A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ}
    (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1) {t ε : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hγ : 0 ≤ (1 - t)⁻¹ * (2 - 2 * ε - (1 - t)⁻¹)) {G : Finset (Fin (m + 2))}
    (hG : ∀ k ∈ G, 1 - ε ≤ pathDelRatio A k t) {i : Fin (m + 2)} (hi : 1 - ε ≤ pathDelRatio A i t) :
    t ^ 2 * (1 - t) * ((1 - t)⁻¹ * (2 - 2 * ε - (1 - t)⁻¹)) ^ 2 *
        ∑ k ∈ G, (if i = k then 0 else ‖A i k‖ ^ 2) ≤ 1 - pathDelRatio A i t := by
  set c : ℝ := 1 - t with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  set γ := c⁻¹ * (2 - 2 * ε - c⁻¹) with hγdef
  set D := delMat i (pathMat A t) with hDdef
  set u := offCol A i with hu
  have hD : D = (c : ℂ) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) + (t : ℂ) • delMat i A := by
    rw [hDdef, delMat_pathMat]; rfl
  have hB : ((t : ℂ) • delMat i A).PosSemidef :=
    (hA.submatrix _).smul (Complex.zero_le_real.mpr ht0.le)
  have L2 := gaussianGradientFloor hc0 hB hD u
  have L1 := one_sub_pathDelRatio_eq hA hdiag ht0.le ht1.le i
  set P := (pathMat A t).permanent.re with hP
  set Q := (star u ⬝ᵥ (permHessian D *ᵥ u)).re with hQ
  have hPpos : 0 < P := lt_of_lt_of_le one_pos (one_le_permanent_pathMat hA hdiag ht0.le ht1.le)
  have hdiagD : ∀ a, delMat i A a a = 1 := fun a => hdiag _
  have hPD1 : 1 ≤ D.permanent.re := by
    rw [hDdef, delMat_pathMat]
    exact one_le_permanent_pathMat (hA.submatrix _) hdiagD ht0.le ht1.le
  have hPDpos : 0 < D.permanent.re := lt_of_lt_of_le one_pos hPD1
  have hPDle : D.permanent.re ≤ P := by
    have := pathDelRatio_le_one hA hdiag ht0.le ht1.le i
    rwa [pathDelRatio, div_le_one hPpos] at this
  -- Step 1: `Q ≥ c ∑ ‖u j‖² per(D_{∖j})² / P`.
  have hstep1 : c * ∑ j, ‖u j‖ ^ 2 * (delMat j D).permanent.re ^ 2 / P ≤ Q := by
    rw [le_div_iff₀ hPDpos] at L2
    calc c * ∑ j, ‖u j‖ ^ 2 * (delMat j D).permanent.re ^ 2 / P
        ≤ c * ∑ j, ‖u j‖ ^ 2 * (delMat j D).permanent.re ^ 2 / D.permanent.re := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) hc0.le
          exact div_le_div_of_nonneg_left (by positivity) hPDpos hPDle
      _ = (c * ∑ j, ‖u j‖ ^ 2 * ((delMat j D).permanent.re / D.permanent.re) ^ 2) *
            D.permanent.re := by
          rw [mul_assoc, sum_mul]
          congr 1
          refine sum_congr rfl fun j _ => ?_
          field_simp
      _ ≤ Q := L2
  -- Step 2: lower bound on two-deletion ratios.
  have hp2 : ∀ j, i.succAbove j ∈ G → γ ≤ pathDelRatio₂ A i j t := fun j hj => by
    have h3 := pathDelRatio₂_ge hA hdiag ht0 ht1 i j
    have := hG _ hj
    calc γ = c⁻¹ * ((1 - ε) + (1 - ε) - c⁻¹) := by rw [hγdef]; ring
      _ ≤ c⁻¹ * (pathDelRatio A i t + pathDelRatio A (i.succAbove j) t - c⁻¹) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hc0.le)
      _ ≤ _ := h3
  -- Step 3: reindex the Frobenius sum.
  have hreidx : ∑ k ∈ G, (if i = k then 0 else ‖A i k‖ ^ 2) =
      ∑ j, if i.succAbove j ∈ G then ‖u j‖ ^ 2 else 0 := by
    have hnorm : ∀ j, ‖A i (i.succAbove j)‖ = ‖u j‖ := fun j => by
      rw [hu, offCol, ← hA.isHermitian.apply, norm_star]
    calc ∑ k ∈ G, (if i = k then 0 else ‖A i k‖ ^ 2)
        = ∑ k, if k ∈ G then (if i = k then 0 else ‖A i k‖ ^ 2) else 0 := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = _ := by
          rw [Fin.sum_univ_succAbove _ i]
          simp only [↓reduceIte, ite_self, zero_add, hnorm, (Fin.succAbove_ne i _).symm]
  have hp2def : ∀ j, pathDelRatio₂ A i j t = (delMat j D).permanent.re / P := fun j => rfl
  rw [L1, hreidx]
  calc t ^ 2 * c * γ ^ 2 * ∑ j, (if i.succAbove j ∈ G then ‖u j‖ ^ 2 else 0)
      = t ^ 2 * c * ∑ j, (if i.succAbove j ∈ G then ‖u j‖ ^ 2 * γ ^ 2 else 0) := by
        rw [mul_assoc, mul_sum]
        congr 1
        refine sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
    _ ≤ t ^ 2 * c * ∑ j, ‖u j‖ ^ 2 * pathDelRatio₂ A i j t ^ 2 := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (by positivity)
        split_ifs with hj
        · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hγ (hp2 j hj) 2) (by positivity)
        · positivity
    _ = t ^ 2 * (c * ∑ j, ‖u j‖ ^ 2 * (delMat j D).permanent.re ^ 2 / P) / P := by
        simp_rw [hp2def]
        rw [mul_assoc, mul_div_assoc, mul_div_assoc, sum_div]
        congr 2
        refine sum_congr rfl fun j _ => ?_
        field_simp
    _ ≤ t ^ 2 * Q / P := by
        have := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hstep1 hPpos.le)
          (sq_nonneg t)
        rwa [← mul_div_assoc, ← mul_div_assoc] at this

/-- **Good-set Frobenius bound.** With
`G = {i : 1 - ε ≤ p_i(t)}`, `S = Gᶜ`, `c = 1 - t` and `γ = c⁻¹ (2 - 2ε - c⁻¹) ≥ 0`,
`L'(t) ≥ (ε / t) |S| + t c γ² ∑_{i ≠ j ∈ G} |A i j|²`. -/
theorem goodSet_deriv_pathLogPer_ge {m : ℕ} {A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ}
    (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1) {t ε : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hγ : 0 ≤ (1 - t)⁻¹ * (2 - 2 * ε - (1 - t)⁻¹)) :
    ε / t * ((univ.filter fun i => 1 - ε ≤ pathDelRatio A i t)ᶜ).card +
        t * (1 - t) * ((1 - t)⁻¹ * (2 - 2 * ε - (1 - t)⁻¹)) ^ 2 *
          ∑ i ∈ univ.filter (fun i => 1 - ε ≤ pathDelRatio A i t),
            ∑ j ∈ univ.filter (fun i => 1 - ε ≤ pathDelRatio A i t),
              (if i = j then 0 else ‖A i j‖ ^ 2) ≤
      deriv (pathLogPer A) t := by
  rw [(hasDerivAt_pathLogPer hA hdiag ht0 ht1.le).deriv]
  set G := univ.filter fun i => 1 - ε ≤ pathDelRatio A i t with hGdef
  set γ := (1 - t)⁻¹ * (2 - 2 * ε - (1 - t)⁻¹)
  have hG : ∀ k ∈ G, 1 - ε ≤ pathDelRatio A k t := fun k hk => (mem_filter.mp hk).2
  have hS : (Gᶜ.card : ℝ) * ε ≤ ∑ i ∈ Gᶜ, (1 - pathDelRatio A i t) := by
    have := card_nsmul_le_sum Gᶜ (fun i => 1 - pathDelRatio A i t) ε fun i hi => by
      have : ¬(1 - ε ≤ pathDelRatio A i t) := by
        simpa [hGdef] using hi
      linarith
    simpa [nsmul_eq_mul] using this
  have hGsum : t ^ 2 * (1 - t) * γ ^ 2 * ∑ i ∈ G, ∑ j ∈ G, (if i = j then 0 else ‖A i j‖ ^ 2) ≤
      ∑ i ∈ G, (1 - pathDelRatio A i t) := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => goodSet_one_sub_pathDelRatio_ge hA hdiag ht0 ht1 hγ hG (hG i hi)
  rw [← sum_compl_add_sum G, mul_add]
  have ht' : t⁻¹ * (t ^ 2 * (1 - t) * γ ^ 2 * ∑ i ∈ G, ∑ j ∈ G,
      (if i = j then 0 else ‖A i j‖ ^ 2)) =
      t * (1 - t) * γ ^ 2 * ∑ i ∈ G, ∑ j ∈ G, (if i = j then 0 else ‖A i j‖ ^ 2) := by
    field_simp
  have h1 := mul_le_mul_of_nonneg_left hS (inv_nonneg.mpr ht0.le)
  have h2 := mul_le_mul_of_nonneg_left hGsum (inv_nonneg.mpr ht0.le)
  rw [ht'] at h2
  have h3 : ε / t * (Gᶜ.card : ℝ) = t⁻¹ * ((Gᶜ.card : ℝ) * ε) := by ring
  linarith

/-! ### Laws of linear forms, Gaussian tilts, and the rank-`k` Wick–Jensen bound -/

theorem inner_complex_eq (z t : ℂ) : ⟪z, t⟫ = z.re * t.re + z.im * t.im := by
  simp [Complex.inner, mul_comm]

theorem charFun_stdComplexGaussianOne (t : ℂ) :
    charFun stdComplexGaussianOne t = Complex.exp (-(‖t‖ ^ 2 / 4 : ℝ)) := by
  rw [charFun_apply, stdComplexGaussianOne,
    Complex.measurableEquivRealProd.symm.measurableEmbedding.integral_map]
  have hpt : ∀ p : ℝ × ℝ, Complex.exp (⟪Complex.measurableEquivRealProd.symm p, t⟫ * Complex.I) =
      Complex.exp ((p.1 * t.re : ℝ) * Complex.I) * Complex.exp ((p.2 * t.im : ℝ) * Complex.I) :=
    fun p => by
      rw [← Complex.exp_add, inner_complex_eq]
      congr 1
      simp [Complex.measurableEquivRealProd]
      ring
  simp_rw [hpt]
  rw [integral_prod_mul (fun x : ℝ => Complex.exp ((x * t.re : ℝ) * Complex.I))
    (fun y : ℝ => Complex.exp ((y * t.im : ℝ) * Complex.I))]
  have h1 := charFun_gaussianReal (μ := 0) (v := (1 / 2 : NNReal)) t.re
  have h2 := charFun_gaussianReal (μ := 0) (v := (1 / 2 : NNReal)) t.im
  rw [charFun_apply_real] at h1 h2
  simp_rw [mul_comm _ t.re, mul_comm _ t.im]
  simp_rw [Complex.ofReal_mul]
  rw [h1, h2, ← Complex.exp_add, Complex.sq_norm, Complex.normSq_apply]
  congr 1
  push_cast
  ring


theorem inner_mul_left_complex (a x t : ℂ) : ⟪a * x, t⟫ = ⟪x, (starRingEnd ℂ) a * t⟫ := by
  simp only [inner_complex_eq, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

theorem charFun_map_mul_stdComplexGaussianOne (a : ℂ) (t : ℂ) :
    ∫ x, Complex.exp (⟪a * x, t⟫ * Complex.I) ∂stdComplexGaussianOne =
      Complex.exp (-(‖a‖ ^ 2 * ‖t‖ ^ 2 / 4 : ℝ)) := by
  simp_rw [inner_mul_left_complex]
  rw [← charFun_apply, charFun_stdComplexGaussianOne, norm_mul, Complex.norm_conj, mul_pow]

/-- **Law of a linear form of the standard complex Gaussian**: `∑ r, w r * g r` has the law of
`‖w‖ z` with `z` a standard complex Gaussian. -/
theorem map_linear_stdComplexGaussian {κ : Type*} [Fintype κ] (w : κ → ℂ) :
    (stdComplexGaussian κ).map (fun g => ∑ r, w r * g r) =
      stdComplexGaussianOne.map (fun z => ((√(∑ r, ‖w r‖ ^ 2) : ℝ) : ℂ) * z) := by
  apply Measure.ext_of_charFun
  funext t
  have hm1 : Measurable fun g : κ → ℂ => ∑ r, w r * g r := by fun_prop
  have hm2 : Measurable fun z : ℂ => ((√(∑ r, ‖w r‖ ^ 2) : ℝ) : ℂ) * z := by fun_prop
  rw [charFun_apply, charFun_apply, integral_map hm1.aemeasurable (by fun_prop),
    integral_map hm2.aemeasurable (by fun_prop)]
  have hsum : ∀ g : κ → ℂ, Complex.exp (⟪∑ r, w r * g r, t⟫ * Complex.I) =
      ∏ r, Complex.exp (⟪w r * g r, t⟫ * Complex.I) := fun g => by
    rw [sum_inner, Complex.ofReal_sum, sum_mul, Complex.exp_sum]
  simp_rw [hsum]
  rw [stdComplexGaussian, integral_fintype_prod_eq_prod
    (f := fun r x => Complex.exp (⟪w r * x, t⟫ * Complex.I))]
  simp_rw [charFun_map_mul_stdComplexGaussianOne]
  rw [← Complex.exp_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (sum_nonneg fun r _ => by positivity)]
  congr 1
  push_cast
  rw [sum_neg_distrib, sum_mul, sum_div]


theorem stdComplexGaussianOne_singleton_zero : stdComplexGaussianOne {0} = 0 := by
  rw [stdComplexGaussianOne, MeasurableEquiv.map_apply]
  have : Complex.measurableEquivRealProd.symm ⁻¹' {0} = ({0} : Set ℝ) ×ˢ ({0} : Set ℝ) := by
    ext p; simp [Complex.measurableEquivRealProd, Prod.ext_iff]
  have h0 : gaussianReal 0 (1 / 2 : NNReal) {0} = 0 := by
    rw [gaussianReal_of_var_ne_zero _ (by norm_num)]
    exact withDensity_absolutelyContinuous _ _ Real.volume_singleton
  rw [this, Measure.prod_prod, h0, zero_mul]

theorem ae_linear_ne_zero {κ : Type*} [Fintype κ] {w : κ → ℂ} (hw : 0 < ∑ r, ‖w r‖ ^ 2) :
    ∀ᵐ g ∂stdComplexGaussian κ, ∑ r, w r * g r ≠ 0 := by
  have hm1 : Measurable fun g : κ → ℂ => ∑ r, w r * g r := by fun_prop
  have hm2 : Measurable fun z : ℂ => ((√(∑ r, ‖w r‖ ^ 2) : ℝ) : ℂ) * z := by fun_prop
  have hσ : ((√(∑ r, ‖w r‖ ^ 2) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hw).ne'
  rw [ae_iff]
  have h1 : {g : κ → ℂ | ¬∑ r, w r * g r ≠ 0} = (fun g => ∑ r, w r * g r) ⁻¹' {0} := by
    ext g; simp
  rw [h1, ← Measure.map_apply hm1 (measurableSet_singleton 0), map_linear_stdComplexGaussian,
    Measure.map_apply hm2 (measurableSet_singleton 0)]
  have h2 : (fun z : ℂ => ((√(∑ r, ‖w r‖ ^ 2) : ℝ) : ℂ) * z) ⁻¹' {0} = {0} := by
    ext z; simp [hσ]
  rw [h2, stdComplexGaussianOne_singleton_zero]

theorem integral_comp_linear {κ : Type*} [Fintype κ] (w : κ → ℂ) {F : ℂ → ℝ}
    (hF : Measurable F) :
    ∫ g, F (∑ r, w r * g r) ∂stdComplexGaussian κ =
      ∫ z, F (((√(∑ r, ‖w r‖ ^ 2) : ℝ) : ℂ) * z) ∂stdComplexGaussianOne := by
  have hm1 : Measurable fun g : κ → ℂ => ∑ r, w r * g r := by fun_prop
  have hm2 : Measurable fun z : ℂ => ((√(∑ r, ‖w r‖ ^ 2) : ℝ) : ℂ) * z := by fun_prop
  rw [← integral_map hm1.aemeasurable hF.aestronglyMeasurable, map_linear_stdComplexGaussian,
    integral_map hm2.aemeasurable hF.aestronglyMeasurable]

theorem integrable_comp_linear_iff {κ : Type*} [Fintype κ] (w : κ → ℂ) {F : ℂ → ℝ}
    (hF : Measurable F) :
    Integrable (fun g => F (∑ r, w r * g r)) (stdComplexGaussian κ) ↔
      Integrable (fun z => F (((√(∑ r, ‖w r‖ ^ 2) : ℝ) : ℂ) * z)) stdComplexGaussianOne := by
  have hm1 : Measurable fun g : κ → ℂ => ∑ r, w r * g r := by fun_prop
  have hm2 : Measurable fun z : ℂ => ((√(∑ r, ‖w r‖ ^ 2) : ℝ) : ℂ) * z := by fun_prop
  have e1 := integrable_map_measure (μ := stdComplexGaussian κ) hF.aestronglyMeasurable
    hm1.aemeasurable
  have e2 := integrable_map_measure (μ := stdComplexGaussianOne) hF.aestronglyMeasurable
    hm2.aemeasurable
  rw [map_linear_stdComplexGaussian] at e1
  exact e1.symm.trans e2

theorem integrable_log_normSq_stdComplexGaussianOne :
    Integrable (fun z : ℂ => Real.log (‖z‖ ^ 2)) stdComplexGaussianOne :=
  Integrable.of_integral_ne_zero (by
    rw [integral_log_normSq_stdComplexGaussianOne]
    linarith [Real.one_half_lt_eulerMascheroniConstant])

theorem ae_ne_zero_stdComplexGaussianOne : ∀ᵐ z ∂stdComplexGaussianOne, z ≠ 0 := by
  rw [ae_iff]; simpa using stdComplexGaussianOne_singleton_zero

/-- Log-moment of a linear form: `E log |⟨w, g⟩|² = log ‖w‖² - γ`. -/
theorem integrable_and_integral_log_linear {κ : Type*} [Fintype κ] {w : κ → ℂ}
    (hw : 0 < ∑ r, ‖w r‖ ^ 2) :
    Integrable (fun g => Real.log (‖∑ r, w r * g r‖ ^ 2)) (stdComplexGaussian κ) ∧
      ∫ g, Real.log (‖∑ r, w r * g r‖ ^ 2) ∂stdComplexGaussian κ =
        Real.log (∑ r, ‖w r‖ ^ 2) - Real.eulerMascheroniConstant := by
  have hF : Measurable fun z : ℂ => Real.log (‖z‖ ^ 2) := by fun_prop
  set σ : ℝ := √(∑ r, ‖w r‖ ^ 2) with hσ
  have hσ2 : σ ^ 2 = ∑ r, ‖w r‖ ^ 2 := Real.sq_sqrt hw.le
  have hσ0 : σ ≠ 0 := (Real.sqrt_pos.mpr hw).ne'
  have hae : (fun z : ℂ => Real.log (‖(σ : ℂ) * z‖ ^ 2)) =ᵐ[stdComplexGaussianOne]
      fun z => Real.log (σ ^ 2) + Real.log (‖z‖ ^ 2) := by
    filter_upwards [ae_ne_zero_stdComplexGaussianOne] with z hz
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      Real.log_mul (by positivity) (by positivity)]
  have hint : Integrable (fun z : ℂ => Real.log (σ ^ 2) + Real.log (‖z‖ ^ 2))
      stdComplexGaussianOne := (integrable_const _).add integrable_log_normSq_stdComplexGaussianOne
  refine ⟨(integrable_comp_linear_iff w hF).mpr (hint.congr hae.symm), ?_⟩
  rw [integral_comp_linear w hF, integral_congr_ae hae, integral_add (integrable_const _)
    integrable_log_normSq_stdComplexGaussianOne, integral_const,
    integral_log_normSq_stdComplexGaussianOne,
    hσ2]
  simp [sub_eq_add_neg]


theorem stdComplexGaussianOne_eq_withDensity :
    stdComplexGaussianOne = volume.withDensity fun z => ENNReal.ofReal (complexGaussianPDF z) := by
  have hv : (1 / 2 : NNReal) ≠ 0 := by norm_num
  ext A hA
  rw [stdComplexGaussianOne, gaussianReal_of_var_ne_zero _ hv,
    prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _),
    ← Measure.volume_eq_prod, Measure.map_apply Complex.measurableEquivRealProd.symm.measurable hA,
    withDensity_apply _ (Complex.measurableEquivRealProd.symm.measurable hA),
    withDensity_apply _ hA,
    ← MeasurableEquiv.image_eq_preimage_symm,
    ← Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_emb
      Complex.measurableEquivRealProd.measurableEmbedding]
  refine setLIntegral_congr_fun hA fun z _ => ?_
  have he : Complex.measurableEquivRealProd z = (z.re, z.im) := rfl
  have h2 : 2 * Real.pi * ((1 / 2 : NNReal) : ℝ) = Real.pi := by push_cast; ring
  have h3 : 2 * ((1 / 2 : NNReal) : ℝ) = 1 := by push_cast; ring
  simp only [he, gaussianPDF, gaussianPDFReal_def, h2, h3, sub_zero, div_one, complexGaussianPDF]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h1 : (√Real.pi)⁻¹ * (√Real.pi)⁻¹ = Real.pi⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt Real.pi_pos.le]
  rw [Complex.sq_norm, Complex.normSq_apply, ← h1,
    show -(z.re * z.re + z.im * z.im) = -z.re ^ 2 + -z.im ^ 2 by ring, Real.exp_add]
  ring

/-- One-dimensional Gaussian tilt: scaling by `√x` turns `x e^{-(x-1)|z|²} dγ₁` into `γ₁`. -/
theorem map_mul_withDensity_tilt {x : ℝ} (hx : 0 < x) :
    (stdComplexGaussianOne.withDensity
        fun z => ENNReal.ofReal (x * Real.exp (-(x - 1) * ‖z‖ ^ 2))).map
      (fun z => ((√x : ℝ) : ℂ) * z) = stdComplexGaussianOne := by
  have hsx : (√x) ^ 2 = x := Real.sq_sqrt hx.le
  have hf : Measurable fun z : ℂ => ((√x : ℝ) : ℂ) * z := by fun_prop
  have hfs : (fun z : ℂ => ((√x : ℝ) : ℂ) * z) = fun z => (√x : ℝ) • z := by
    funext z; rw [Complex.real_smul]
  have hρ : Measurable fun z : ℂ => ENNReal.ofReal (complexGaussianPDF z) := by
    unfold complexGaussianPDF; fun_prop
  have hτ : Measurable fun z : ℂ => ENNReal.ofReal (x * Real.exp (-(x - 1) * ‖z‖ ^ 2)) := by
    fun_prop
  rw [stdComplexGaussianOne_eq_withDensity, ← withDensity_mul _ hρ hτ]
  ext A hA
  rw [Measure.map_apply hf hA, withDensity_apply _ (hf hA), withDensity_apply _ hA,
    ← lintegral_indicator (hf hA), ← lintegral_indicator hA]
  have hpdf : ∀ {z : ℂ}, 0 ≤ complexGaussianPDF z := fun {z} => by
    unfold complexGaussianPDF; have := Real.pi_pos; positivity
  have hpt : ∀ z : ℂ, ((fun z => ((√x : ℝ) : ℂ) * z) ⁻¹' A).indicator
      ((fun z => ENNReal.ofReal (complexGaussianPDF z)) *
        fun z => ENNReal.ofReal (x * Real.exp (-(x - 1) * ‖z‖ ^ 2))) z =
      ENNReal.ofReal x * A.indicator (fun z => ENNReal.ofReal (complexGaussianPDF z))
        (((√x : ℝ) : ℂ) * z) := fun z => by
    by_cases hz : ((√x : ℝ) : ℂ) * z ∈ A
    · rw [indicator_of_mem (show z ∈ (fun z => ((√x : ℝ) : ℂ) * z) ⁻¹' A from hz),
        indicator_of_mem hz, Pi.mul_apply, ← ENNReal.ofReal_mul hpdf, ← ENNReal.ofReal_mul hx.le]
      congr 1
      simp only [complexGaussianPDF, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg x), mul_pow, hsx]
      rw [show -(x * ‖z‖ ^ 2) = -‖z‖ ^ 2 + -(x - 1) * ‖z‖ ^ 2 by ring, Real.exp_add]
      ring
    · rw [indicator_of_notMem (show z ∉ (fun z => ((√x : ℝ) : ℂ) * z) ⁻¹' A from hz),
        indicator_of_notMem hz, mul_zero]
  simp_rw [hpt]
  have hg : Measurable (A.indicator fun z => ENNReal.ofReal (complexGaussianPDF z)) :=
    hρ.indicator hA
  rw [lintegral_const_mul (ENNReal.ofReal x)
      (f := fun a => A.indicator (fun z => ENNReal.ofReal (complexGaussianPDF z))
        (((√x : ℝ) : ℂ) * a)) (hg.comp hf), ← lintegral_map hg hf, hfs,
    Measure.map_addHaar_smul _ (Real.sqrt_pos.mpr hx).ne', lintegral_smul_measure,
    Complex.finrank_real_complex, hsx, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul hx.le,
    abs_of_pos (inv_pos.mpr hx), mul_inv_cancel₀ hx.ne', ENNReal.ofReal_one, one_mul]


theorem pi_withDensity_eq {κ : Type*} [Fintype κ] {μ : Measure ℂ} [IsProbabilityMeasure μ]
    {f : κ → ℂ → ENNReal} (hf : ∀ r, Measurable (f r))
    [∀ r, SigmaFinite (μ.withDensity (f r))] :
    Measure.pi (fun r => μ.withDensity (f r)) =
      (Measure.pi fun _ : κ => μ).withDensity fun x => ∏ r, f r (x r) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hpt : ∀ x : κ → ℂ, (Set.univ.pi s).indicator (fun x => ∏ r, f r (x r)) x =
      ∏ r, (s r).indicator (f r) (x r) := fun x => by
    by_cases hx : x ∈ Set.univ.pi s
    · rw [indicator_of_mem hx]
      exact prod_congr rfl fun r _ => (indicator_of_mem (hx r (Set.mem_univ r)) _).symm
    · rw [indicator_of_notMem hx]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
      obtain ⟨r, hr⟩ := hx
      exact (prod_eq_zero (Finset.mem_univ r) (indicator_of_notMem hr _)).symm
  simp_rw [hpt]
  have hind := lintegral_prod_eq_prod_lintegral_of_indepFun (μ := Measure.pi fun _ : κ => μ) univ
    (fun r (x : κ → ℂ) => (s r).indicator (f r) (x r))
    (iIndepFun_pi fun r => ((hf r).indicator (hs r)).aemeasurable)
    fun r => ((hf r).indicator (hs r)).comp (measurable_pi_apply r)
  beta_reduce at hind
  rw [hind]
  refine prod_congr rfl fun r _ => ?_
  rw [(measurePreserving_eval (fun _ : κ => μ) r).lintegral_comp ((hf r).indicator (hs r)),
    lintegral_indicator (hs r), withDensity_apply _ (hs r)]

/-- **Diagonal Gaussian tilt** (change of measure): for `x r > 0`,
`E[F(g)] = E[∏ r, x r e^{-(x r - 1)|h r|²} F(√x ⊙ h)]`. -/
theorem integral_stdComplexGaussian_tilt {κ : Type*} [Fintype κ] {x : κ → ℝ}
    (hx : ∀ r, 0 < x r) {F : (κ → ℂ) → ℝ} (hF : Measurable F) :
    ∫ g, F g ∂stdComplexGaussian κ =
      ∫ h, (∏ r, x r * Real.exp (-(x r - 1) * ‖h r‖ ^ 2)) *
        F (fun r => ((√(x r) : ℝ) : ℂ) * h r) ∂stdComplexGaussian κ := by
  set τ : κ → ℂ → ENNReal := fun r z => ENNReal.ofReal (x r * Real.exp (-(x r - 1) * ‖z‖ ^ 2))
  have hτ : ∀ r, Measurable (τ r) := fun r => by simp only [τ]; fun_prop
  have hfm : ∀ r, Measurable fun z : ℂ => ((√(x r) : ℝ) : ℂ) * z := fun r => by fun_prop
  have : ∀ r, SigmaFinite ((stdComplexGaussianOne.withDensity (τ r)).map
      fun z => ((√(x r) : ℝ) : ℂ) * z) := fun r => by
    rw [map_mul_withDensity_tilt (hx r)]; infer_instance
  have hγ : stdComplexGaussian κ = (Measure.pi fun r => stdComplexGaussianOne.withDensity (τ r)).map
      fun h r => ((√(x r) : ℝ) : ℂ) * h r := by
    rw [Measure.pi_map_pi fun r => (hfm r).aemeasurable]
    simp_rw [τ, map_mul_withDensity_tilt (hx _)]
    rfl
  have hφ : Measurable fun (h : κ → ℂ) r => ((√(x r) : ℝ) : ℂ) * h r := by fun_prop
  conv_lhs => rw [hγ]
  rw [integral_map hφ.aemeasurable hF.aestronglyMeasurable, pi_withDensity_eq hτ,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun h => by simp [τ, ENNReal.prod_lt_top])]
  refine integral_congr_ae (ae_of_all _ fun h => ?_)
  simp only [τ, ENNReal.toReal_prod, smul_eq_mul]
  congr 1
  refine prod_congr rfl fun r _ => ENNReal.toReal_ofReal ?_
  have := hx r; positivity


/-- Jensen's inequality for `log`, via `log y ≤ y - 1`. -/
theorem integral_log_le_log_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {G : α → ℝ} (hpos : ∀ᵐ a ∂μ, 0 < G a) (hG : Integrable G μ)
    (hlog : Integrable (fun a => Real.log (G a)) μ) (hI : 0 < ∫ a, G a ∂μ) :
    ∫ a, Real.log (G a) ∂μ ≤ Real.log (∫ a, G a ∂μ) := by
  set I := ∫ a, G a ∂μ
  have hle : ∀ᵐ a ∂μ, Real.log (G a) ≤ Real.log I + (G a / I - 1) := by
    filter_upwards [hpos] with a ha
    have := Real.log_le_sub_one_of_pos (div_pos ha hI)
    rw [Real.log_div ha.ne' hI.ne'] at this
    linarith
  have hint : Integrable (fun a => Real.log I + (G a / I - 1)) μ :=
    (integrable_const _).add ((hG.div_const _).sub (integrable_const _))
  calc ∫ a, Real.log (G a) ∂μ ≤ ∫ a, Real.log I + (G a / I - 1) ∂μ := integral_mono_ae hlog hint hle
    _ = Real.log I := by
      have h1 : Integrable (fun a => G a / I - 1) μ := (hG.div_const _).sub (integrable_const _)
      rw [integral_add (integrable_const _) h1,
        integral_sub (hG.div_const _) (integrable_const _), integral_div]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      rw [show (∫ a, G a ∂μ) = I from rfl, div_self hI.ne', sub_self, add_zero]

theorem integral_normSq_coord {κ : Type*} [Fintype κ] (r : κ) :
    Integrable (fun h : κ → ℂ => ‖h r‖ ^ 2) (stdComplexGaussian κ) ∧
      ∫ h, ‖h r‖ ^ 2 ∂stdComplexGaussian κ = 1 := by
  have hmp := measurePreserving_eval (fun _ : κ => stdComplexGaussianOne) r
  have hm : Measurable fun z : ℂ => ‖z‖ ^ 2 := by fun_prop
  have hi : Integrable (fun z : ℂ => ‖z‖ ^ 2) stdComplexGaussianOne := by
    simpa using integrable_norm_pow_stdComplexGaussianOne 2
  refine ⟨?_, ?_⟩
  · have := (hmp.map_eq ▸ hi).comp_measurable (measurable_pi_apply r)
    exact this
  · have h := integral_map (μ := stdComplexGaussian κ) (measurable_pi_apply r).aemeasurable
      (f := fun z : ℂ => ‖z‖ ^ 2) hm.aestronglyMeasurable
    rw [stdComplexGaussian, hmp.map_eq] at h
    rw [stdComplexGaussian, ← h]
    simpa using integral_norm_pow_stdComplexGaussianOne 1


/-- **Rank-`k` Wick–Jensen permanent lower bound.** If `M = U Uᴴ` with
`U : Matrix (Fin m) (Fin k) ℂ` and `M i i > 0` for all `i`, then
`log per M ≥ ∑ i, log M_ii + (m + k) log (1 + m / k) - (1 + γ) m`. -/
theorem log_permanent_ge_of_rank_le {m k : ℕ} {M : Matrix (Fin m) (Fin m) ℂ}
    {U : Matrix (Fin m) (Fin k) ℂ} (hM : M = U * Uᴴ) (hdiag : ∀ i, 0 < (M i i).re) :
    (∑ i, Real.log (M i i).re) + (m + k) * Real.log (1 + (m : ℝ) / k) -
        (1 + Real.eulerMascheroniConstant) * m ≤ Real.log M.permanent.re := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Matrix.permanent_isEmpty]
  have hgram : ∀ i j, M i j = ∑ r, U i r * star (U j r) := fun i j => by
    rw [hM, Matrix.mul_apply]; simp [Matrix.conjTranspose_apply]
  have hrow : ∀ i, (M i i).re = ∑ r, ‖U i r‖ ^ 2 := fun i => by
    rw [hgram, Complex.re_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have := hdiag ⟨0, hm⟩
    rw [hrow] at this
    simp at this
  set β : ℝ := 1 + (m : ℝ) / k with hβ
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hβpos : 0 < β := by positivity
  have hβk : (β - 1) * k = m := by rw [hβ]; field_simp; ring
  set γ := stdComplexGaussian (Fin k)
  set L : Fin m → (Fin k → ℂ) → ℂ := fun i h => ∑ r, U i r * h r with hL
  -- Wick
  have hper : M.permanent.re = ∫ g, ∏ i, ‖L i g‖ ^ 2 ∂γ :=
    (integral_prod_norm_sq_eq_permanent_re U hgram).symm
  -- tilt
  have hFm : Measurable fun g : Fin k → ℂ => ∏ i, ‖L i g‖ ^ 2 := by simp only [hL]; fun_prop
  have htilt := integral_stdComplexGaussian_tilt (x := fun _ : Fin k => β) (fun _ => hβpos) hFm
  set G : (Fin k → ℂ) → ℝ := fun h => (∏ _r : Fin k, β * Real.exp (-(β - 1) * ‖h _r‖ ^ 2)) *
    ∏ i, ‖L i (fun r => ((√β : ℝ) : ℂ) * h r)‖ ^ 2 with hG
  have hLs : ∀ i h, L i (fun r => ((√β : ℝ) : ℂ) * h r) = ((√β : ℝ) : ℂ) * L i h := fun i h => by
    simp only [hL, mul_sum]; exact sum_congr rfl fun r _ => by ring
  have hsqβ : (√β) ^ 2 = β := Real.sq_sqrt hβpos.le
  have hrowpos : ∀ i, 0 < ∑ r, ‖U i r‖ ^ 2 := fun i => hrow i ▸ hdiag i
  have hae : ∀ᵐ h ∂γ, ∀ i, L i h ≠ 0 := ae_all_iff.mpr fun i => ae_linear_ne_zero (hrowpos i)
  -- pointwise log decomposition
  have hlogG : ∀ᵐ h ∂γ, Real.log (G h) = ∑ r : Fin k, (Real.log β - (β - 1) * ‖h r‖ ^ 2) +
      ∑ i, (Real.log β + Real.log (‖L i h‖ ^ 2)) := by
    filter_upwards [hae] with h hh
    have hpos : ∀ i, 0 < ‖L i h‖ ^ 2 := fun i => pow_pos (norm_pos_iff.mpr (hh i)) 2
    simp only [hG, hLs, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (Real.sqrt_nonneg β), mul_pow, hsqβ]
    rw [Real.log_mul (prod_ne_zero_iff.mpr fun r _ => (mul_pos hβpos (Real.exp_pos _)).ne')
        (prod_ne_zero_iff.mpr fun i _ => (mul_pos hβpos (hpos i)).ne'),
      Real.log_prod (fun r _ => (mul_pos hβpos (Real.exp_pos _)).ne'),
      Real.log_prod (fun i _ => (mul_pos hβpos (hpos i)).ne')]
    congr 1
    · refine sum_congr rfl fun r _ => ?_
      rw [Real.log_mul hβpos.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
    · exact sum_congr rfl fun i _ => Real.log_mul hβpos.ne' (hpos i).ne'
  have hGpos : ∀ᵐ h ∂γ, 0 < G h := by
    filter_upwards [hae] with h hh
    simp only [hG, hLs]
    exact mul_pos (prod_pos fun r _ => mul_pos hβpos (Real.exp_pos _))
      (prod_pos fun i _ => pow_pos (norm_pos_iff.mpr (mul_ne_zero (by
        exact_mod_cast (Real.sqrt_pos.mpr hβpos).ne') (hh i))) 2)
  -- integrability of the log terms
  have hlogL := fun i => integrable_and_integral_log_linear (hrowpos i)
  have hcoord := fun r : Fin k => integral_normSq_coord (κ := Fin k) r
  have hi1 : ∀ r : Fin k, Integrable (fun h : Fin k → ℂ => Real.log β - (β - 1) * ‖h r‖ ^ 2) γ :=
    fun r => (integrable_const _).sub ((hcoord r).1.const_mul _)
  have hi2 : ∀ i, Integrable (fun h => Real.log β + Real.log (‖L i h‖ ^ 2)) γ :=
    fun i => (integrable_const _).add (hlogL i).1
  have hint1 :
      Integrable (fun h : Fin k → ℂ => ∑ r : Fin k, (Real.log β - (β - 1) * ‖h r‖ ^ 2)) γ :=
    integrable_finsetSum _ fun r _ => hi1 r
  have hint2 : Integrable (fun h : Fin k → ℂ => ∑ i, (Real.log β + Real.log (‖L i h‖ ^ 2))) γ :=
    integrable_finsetSum _ fun i _ => hi2 i
  have hlogint : Integrable (fun h => Real.log (G h)) γ :=
    (hint1.add hint2).congr (hlogG.mono fun h hh => hh.symm)
  have hGint : Integrable G γ := by
    refine Integrable.of_integral_ne_zero ?_
    rw [← htilt, ← hper]
    exact (lt_of_lt_of_le (prod_pos fun i _ => hdiag i)
      (prod_diag_le_permanent_of_posSemidef (hM ▸ posSemidef_self_mul_conjTranspose U))).ne'
  have hI : 0 < ∫ h, G h ∂γ := by
    rw [← htilt, ← hper]
    exact lt_of_lt_of_le (prod_pos fun i _ => hdiag i)
      (prod_diag_le_permanent_of_posSemidef (hM ▸ posSemidef_self_mul_conjTranspose U))
  have hJ := integral_log_le_log_integral hGpos hGint hlogint hI
  rw [← htilt, ← hper] at hJ
  -- evaluate the integral of `log G`
  have heval : ∫ h, Real.log (G h) ∂γ = (k : ℝ) * Real.log β - (β - 1) * k +
      (m * Real.log β + ∑ i, (Real.log (M i i).re - Real.eulerMascheroniConstant)) := by
    have e1 : ∀ r : Fin k, ∫ h, (Real.log β - (β - 1) * ‖h r‖ ^ 2) ∂γ = Real.log β - (β - 1) :=
      fun r => by
        rw [integral_sub (integrable_const _) ((hcoord r).1.const_mul _), integral_const_mul,
          (hcoord r).2]
        simp
    have e2 : ∀ i, ∫ h, (Real.log β + Real.log (‖L i h‖ ^ 2)) ∂γ =
        Real.log β + (Real.log (M i i).re - Real.eulerMascheroniConstant) := fun i => by
      rw [integral_add (integrable_const _) (hlogL i).1, (hlogL i).2, ← hrow]
      simp
    rw [integral_congr_ae hlogG, integral_add hint1 hint2,
      integral_finsetSum _ fun r _ => hi1 r, integral_finsetSum _ fun i _ => hi2 i]
    simp_rw [e1, e2]
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [heval] at hJ
  have : (∑ i, Real.log (M i i).re) + (m + k) * Real.log β -
      (1 + Real.eulerMascheroniConstant) * m =
      (k : ℝ) * Real.log β - (β - 1) * k + (m * Real.log β + ∑ i, (Real.log (M i i).re -
        Real.eulerMascheroniConstant)) := by
    rw [hβk, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [this]; exact hJ

/-! ### The exponential log-moment `ψ_c(y) = E log(c + y|z|²)` -/

/-- `ψ_c(y) = E log(c + y |z|²)` for `z` standard complex Gaussian (`|z|² ~ Exp(1)`). -/
@[expose] noncomputable def logGaussMoment (c y : ℝ) : ℝ :=
  ∫ z, Real.log (c + y * ‖z‖ ^ 2) ∂stdComplexGaussianOne

theorem integrable_normSq_stdComplexGaussianOne :
    Integrable (fun z : ℂ => ‖z‖ ^ 2) stdComplexGaussianOne := by
  simpa using integrable_norm_pow_stdComplexGaussianOne 2

theorem integrable_log_add_mul_normSq {c y : ℝ} (hc : 0 < c) (hy : 0 ≤ y) :
    Integrable (fun z : ℂ => Real.log (c + y * ‖z‖ ^ 2)) stdComplexGaussianOne := by
  refine ((integrable_const |Real.log c|).add
    (integrable_normSq_stdComplexGaussianOne.const_mul (y / c))).mono'
    (Measurable.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun z => ?_)
  have hu : 0 ≤ y * ‖z‖ ^ 2 := by positivity
  have hlo : Real.log c ≤ Real.log (c + y * ‖z‖ ^ 2) := Real.log_le_log hc (by linarith)
  have hhi : Real.log (c + y * ‖z‖ ^ 2) ≤ Real.log c + y * ‖z‖ ^ 2 / c := by
    have := Real.log_le_sub_one_of_pos (show 0 < (c + y * ‖z‖ ^ 2) / c by positivity)
    rw [Real.log_div (by positivity) hc.ne'] at this
    have e : (c + y * ‖z‖ ^ 2) / c - 1 = y * ‖z‖ ^ 2 / c := by field_simp; ring
    linarith
  rw [Real.norm_eq_abs, abs_le]
  have h1 := le_abs_self (Real.log c)
  have h2 := neg_abs_le (Real.log c)
  have e : y / c * ‖z‖ ^ 2 = y * ‖z‖ ^ 2 / c := by ring
  simp only [Pi.add_apply]
  constructor <;> nlinarith [div_nonneg hu hc.le]

theorem integral_normSq_stdComplexGaussianOne : ∫ z, ‖z‖ ^ 2 ∂stdComplexGaussianOne = 1 := by
  simpa using integral_norm_pow_stdComplexGaussianOne 1

theorem logGaussMoment_le_zero {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    logGaussMoment (1 - t) t ≤ 0 := by
  have hle : ∀ z : ℂ, Real.log (1 - t + t * ‖z‖ ^ 2) ≤ t * ‖z‖ ^ 2 - t := fun z => by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 - t + t * ‖z‖ ^ 2 by nlinarith [sq_nonneg ‖z‖])
    linarith
  calc logGaussMoment (1 - t) t ≤ ∫ z, (t * ‖z‖ ^ 2 - t) ∂stdComplexGaussianOne :=
        integral_mono (integrable_log_add_mul_normSq (by linarith) ht0.le)
          ((integrable_normSq_stdComplexGaussianOne.const_mul t).sub (integrable_const t)) hle
    _ = 0 := by
        rw [integral_sub (integrable_normSq_stdComplexGaussianOne.const_mul t) (integrable_const t),
          integral_const_mul, integral_normSq_stdComplexGaussianOne]
        simp

theorem log_sub_eulerMascheroni_le_logGaussMoment {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    Real.log y - Real.eulerMascheroniConstant ≤ logGaussMoment c y := by
  have hint : Integrable (fun z : ℂ => Real.log y + Real.log (‖z‖ ^ 2)) stdComplexGaussianOne :=
    (integrable_const _).add integrable_log_normSq_stdComplexGaussianOne
  have hle : ∀ᵐ z ∂stdComplexGaussianOne,
      Real.log y + Real.log (‖z‖ ^ 2) ≤ Real.log (c + y * ‖z‖ ^ 2) := by
    filter_upwards [ae_ne_zero_stdComplexGaussianOne] with z hz
    have hz2 : 0 < ‖z‖ ^ 2 := by positivity
    rw [← Real.log_mul hy.ne' hz2.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  have := integral_mono_ae hint (integrable_log_add_mul_normSq hc hy.le) hle
  rw [integral_add (integrable_const _) integrable_log_normSq_stdComplexGaussianOne,
    integral_const, integral_log_normSq_stdComplexGaussianOne] at this
  unfold logGaussMoment
  simpa [sub_eq_add_neg] using this

/-- Pointwise inequality behind `φ_t(1) ≥ t + log(1 - t)`. -/
theorem log_one_sub_add_mul_ge {t Z : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (hZ : 0 ≤ Z) :
    t * (Z - 1) + (Z - 1) ^ 2 * (t + Real.log (1 - t)) ≤ Real.log (1 - t + t * Z) := by
  let φ : ℝ → ℝ := fun s => Real.log (1 - s + s * Z) - s * (Z - 1) -
    (Z - 1) ^ 2 * (s + Real.log (1 - s))
  have hD : ∀ s, 0 ≤ s → s < 1 → 0 < 1 - s + s * Z := fun s hs0 hs1 => by nlinarith
  have hderiv : ∀ s, 0 ≤ s → s < 1 → HasDerivAt φ ((Z - 1) / (1 - s + s * Z) - (Z - 1) -
      (Z - 1) ^ 2 * (1 + (-1) / (1 - s))) s := fun s hs0 hs1 => by
    have h1 : HasDerivAt (fun s => 1 - s + s * Z) (-1 + Z) s := by
      convert ((hasDerivAt_id s).const_sub 1).add ((hasDerivAt_id s).mul_const Z) using 1
      · rfl
      · ring
    have h2 : HasDerivAt (fun s => 1 - s) (-1) s := by
      convert (hasDerivAt_id s).const_sub 1 using 1; rfl
    have := ((h1.log (hD s hs0 hs1).ne').sub ((hasDerivAt_id s).mul_const (Z - 1))).sub
      (((hasDerivAt_id s).add (h2.log (by linarith))).const_mul ((Z - 1) ^ 2))
    convert this using 1
    · funext x; simp only [φ, Pi.sub_apply, Pi.add_apply, id]
    · ring
  have hmono : MonotoneOn φ (Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
    · exact fun s hs => (hderiv s hs.1 (lt_of_le_of_lt hs.2 ht1)).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      exact fun s hs =>
        (hderiv s hs.1.le (lt_trans hs.2 ht1)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      have hs0 := hs.1.le
      have hs1 := lt_trans hs.2 ht1
      rw [(hderiv s hs0 hs1).deriv]
      have hDs := hD s hs0 hs1
      have hE : 0 < 1 - s := by linarith
      have key : (Z - 1) / (1 - s + s * Z) - (Z - 1) - (Z - 1) ^ 2 * (1 + (-1) / (1 - s)) =
          s * (Z - 1) ^ 2 * (1 / (1 - s) - 1 / (1 - s + s * Z)) := by
        field_simp; ring
      rw [key]
      refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
      exact one_div_le_one_div_of_le hE (by nlinarith)
  have h := hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  simp only [φ, sub_zero, zero_mul, add_zero, Real.log_one, mul_zero, sub_self] at h
  linarith

theorem logGaussMoment_ge {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    t + Real.log (1 - t) ≤ logGaussMoment (1 - t) t := by
  have hZ := integrable_normSq_stdComplexGaussianOne
  have hZ2 : Integrable (fun z : ℂ => (‖z‖ ^ 2) ^ 2) stdComplexGaussianOne := by
    simpa [← pow_mul] using integrable_norm_pow_stdComplexGaussianOne 4
  have hEZ2 : ∫ z, (‖z‖ ^ 2) ^ 2 ∂stdComplexGaussianOne = 2 := by
    simpa [← pow_mul] using integral_norm_pow_stdComplexGaussianOne 2
  have hexp : ∀ z : ℂ, t * (‖z‖ ^ 2 - 1) + (‖z‖ ^ 2 - 1) ^ 2 * (t + Real.log (1 - t)) =
      (t + Real.log (1 - t)) * (‖z‖ ^ 2) ^ 2 +
        ((t - 2 * (t + Real.log (1 - t))) * ‖z‖ ^ 2 + (Real.log (1 - t))) := fun z => by ring
  have hi1 : Integrable (fun z : ℂ => (t - 2 * (t + Real.log (1 - t))) * ‖z‖ ^ 2 +
      Real.log (1 - t)) stdComplexGaussianOne := (hZ.const_mul _).add (integrable_const _)
  have hint : Integrable (fun z : ℂ => (t + Real.log (1 - t)) * (‖z‖ ^ 2) ^ 2 +
      ((t - 2 * (t + Real.log (1 - t))) * ‖z‖ ^ 2 + Real.log (1 - t))) stdComplexGaussianOne :=
    (hZ2.const_mul _).add hi1
  have := integral_mono hint (integrable_log_add_mul_normSq (c := 1 - t) (by linarith) ht0.le)
    fun z => by
      rw [← hexp]; exact log_one_sub_add_mul_ge (Z := ‖z‖ ^ 2) ht0.le ht1 (by positivity)
  rw [integral_add (hZ2.const_mul _) hi1, integral_add (hZ.const_mul _) (integrable_const _),
    integral_const_mul, integral_const_mul, hEZ2, integral_normSq_stdComplexGaussianOne] at this
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at this
  unfold logGaussMoment
  linarith


/-- Row mixing: `∑ p_r ψ(y_r) ≤ ψ(∑ p_r y_r)` (concavity of `ψ_c`). -/
theorem sum_mul_logGaussMoment_le {κ : Type*} (s : Finset κ) {c : ℝ} (hc : 0 < c) {p y : κ → ℝ}
    (hp : ∀ r ∈ s, 0 ≤ p r) (hsum : ∑ r ∈ s, p r = 1) (hy : ∀ r ∈ s, 0 ≤ y r) :
    ∑ r ∈ s, p r * logGaussMoment c (y r) ≤ logGaussMoment c (∑ r ∈ s, p r * y r) := by
  have hint : ∀ r ∈ s, Integrable (fun z : ℂ => p r * Real.log (c + y r * ‖z‖ ^ 2))
      stdComplexGaussianOne := fun r hr => (integrable_log_add_mul_normSq hc (hy r hr)).const_mul _
  unfold logGaussMoment
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ hint]
  refine integral_mono (integrable_finsetSum _ hint)
    (integrable_log_add_mul_normSq hc (sum_nonneg fun r hr => mul_nonneg (hp r hr) (hy r hr)))
    fun z => ?_
  have hpts : ∀ r ∈ s, c + y r * ‖z‖ ^ 2 ∈ Ioi (0 : ℝ) := fun r hr => by
    have := hy r hr; simp only [Set.mem_Ioi]; positivity
  have h := strictConcaveOn_log_Ioi.concaveOn.le_map_sum hp hsum hpts
  simp only [smul_eq_mul] at h
  have e : ∑ r ∈ s, p r * (c + y r * ‖z‖ ^ 2) = c + (∑ r ∈ s, p r * y r) * ‖z‖ ^ 2 := by
    simp only [mul_add, sum_add_distrib, ← sum_mul, ← mul_assoc, hsum]; ring
  rw [e] at h
  exact h

/-! ### Localized-Gaussian upper-tail permanent bound -/

/-- Gram vectors adapted to the eigenbasis of a positive semidefinite matrix. -/
theorem eigen_gram {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) :
    (∀ i j, A i j = ∑ r, ((hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) i r *
        (√(hA.isHermitian.eigenvalues r) : ℂ)) *
        star ((hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) j r *
          (√(hA.isHermitian.eigenvalues r) : ℂ))) ∧
      ∀ r, ∑ i, ‖(hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) i r‖ ^ 2 = 1 := by
  set U : Matrix (Fin n) (Fin n) ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  refine ⟨fun i j => ?_, fun r => ?_⟩
  · have hspec := congr_fun (congr_fun hA.isHermitian.spectral_theorem i) j
    rw [hspec]
    simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hnn : 0 ≤ hA.isHermitian.eigenvalues r := hA.eigenvalues_nonneg r
    have hsq : (Real.sqrt (hA.isHermitian.eigenvalues r) : ℂ) *
        star (Real.sqrt (hA.isHermitian.eigenvalues r) : ℂ) =
          (hA.isHermitian.eigenvalues r : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hnn]
    rw [star_mul, ← hsq]
    simp only [U]; ring
  · have hU := Unitary.star_mul_self_of_mem hA.isHermitian.eigenvectorUnitary.property
    have := congr_fun (congr_fun hU r) r
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at this
    have h2 := congrArg Complex.re this
    rw [Complex.re_sum, Complex.one_re] at h2
    rw [← h2]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]


/-- **Localized-Gaussian upper-tail permanent bound.** For a PSD correlation
matrix `A` with eigenvalues `α`, every `t ∈ (0, 1)` and every threshold `L`,
`log per A ≥ n (t + log (1 - t)) +
∑_{α_j > L} ((1 + α_j) log (1 + α_j) + α_j log t - (1 + γ) α_j)₊`. -/
theorem log_permanent_ge_localizedGaussian {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (L : ℝ) :
    n * (t + Real.log (1 - t)) +
        ∑ j, (if L < hA.isHermitian.eigenvalues j then
          max 0 ((1 + hA.isHermitian.eigenvalues j) * Real.log (1 + hA.isHermitian.eigenvalues j) +
            hA.isHermitian.eigenvalues j * Real.log t -
              (1 + Real.eulerMascheroniConstant) * hA.isHermitian.eigenvalues j) else 0) ≤
      Real.log A.permanent.re := by
  set α := hA.isHermitian.eigenvalues with hαdef
  set c : ℝ := 1 - t with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  set γ := stdComplexGaussian (Fin n)
  set ψ : ℝ → ℝ := logGaussMoment c with hψ
  set E : Fin n → ℝ := fun j => (1 + α j) * Real.log (1 + α j) + α j * Real.log t -
    (1 + Real.eulerMascheroniConstant) * α j with hE
  have hαnn : ∀ r, 0 ≤ α r := hA.eigenvalues_nonneg
  -- Step 0: monotonicity along the path
  have hstep0 : Real.log (pathMat A t).permanent.re ≤ Real.log A.permanent.re := by
    rcases n with _ | n
    · simp [Matrix.permanent_isEmpty]
    · have := monotoneOn_pathLogPer hA hdiag ⟨ht0.le, ht1.le⟩ ⟨zero_le_one, le_rfl⟩ ht1.le
      have h1 : pathMat A 1 = A := by simp [pathMat]
      simpa [pathLogPer, h1] using this
  -- Step 1: Gram vectors in the eigenbasis
  obtain ⟨hspec, hcol⟩ := eigen_gram hA
  set U : Matrix (Fin n) (Fin n) ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  set v : Fin n → Fin n → ℂ := fun i r => U i r * (√(α r) : ℂ) with hvdef
  have hvn : ∀ i r, ‖v i r‖ ^ 2 = ‖U i r‖ ^ 2 * α r := fun i r => by
    simp only [hvdef, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hαnn r)]
  have hrow : ∀ i, ∑ r, ‖v i r‖ ^ 2 = 1 := fun i => by
    have h := congrArg Complex.re ((hspec i i).symm.trans (hdiag i))
    rw [Complex.re_sum, Complex.one_re] at h
    rw [← h]
    refine sum_congr rfl fun r _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hcolsum : ∀ r, ∑ i, ‖v i r‖ ^ 2 = α r := fun r => by
    simp_rw [hvn, ← sum_mul, hcol, one_mul]
  have htrace : ∑ r, α r = n := by
    have h := congrArg Complex.re hA.isHermitian.trace_eq_sum_eigenvalues
    simp only [Matrix.trace, Matrix.diag, hdiag, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Complex.re_sum] at h
    simpa using h.symm
  -- Step 2: Gaussian representation of `per A(t)`
  set b : Fin n → Fin n → ℂ := fun i r => (√t : ℂ) * v i r with hbdef
  have hpath : ∀ p q,
      pathMat A t p q = (∑ r, b p r * star (b q r)) + if p = q then (c : ℂ) else 0 :=
    fun p q => by
      rw [pathMat_apply, hspec, add_comm]
      congr 1
      · simp only [hbdef, mul_sum, star_mul', Complex.star_def, Complex.conj_ofReal]
        refine sum_congr rfl fun r _ => ?_
        rw [show (t : ℂ) = (√t : ℂ) * (√t : ℂ) by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt ht0.le]]
        simp only [hvdef, map_mul, Complex.conj_ofReal]; ring
  obtain ⟨-, hFeq⟩ := integrable_and_integral_prod_normSq_add b hc0.le hpath
  have hper : (pathMat A t).permanent.re = ∫ z, ∏ l, (‖∑ r, b l r * z r‖ ^ 2 + c) ∂γ := by
    rw [hFeq, integral_complex_ofReal, Complex.ofReal_re]
  -- Step 3: tilt by `x_r ∈ {1, 1 + α_r}`
  set T : Finset (Fin n) := univ.filter fun r => L < α r ∧ 0 < E r with hT
  set x : Fin n → ℝ := fun r => if r ∈ T then 1 + α r else 1 with hx
  have hxpos : ∀ r, 0 < x r := fun r => by
    simp only [hx]; split_ifs
    · linarith [hαnn r]
    · norm_num
  have hFm : Measurable fun z : Fin n → ℂ => ∏ l, (‖∑ r, b l r * z r‖ ^ 2 + c) := by fun_prop
  have htilt := integral_stdComplexGaussian_tilt hxpos hFm
  set w : Fin n → Fin n → ℂ := fun l r => b l r * (√(x r) : ℂ) with hwdef
  have hwlin : ∀ l (h : Fin n → ℂ), ∑ r, b l r * ((√(x r) : ℂ) * h r) = ∑ r, w l r * h r :=
    fun l h => sum_congr rfl fun r _ => by simp only [hwdef]; ring
  set G : (Fin n → ℂ) → ℝ := fun h => (∏ r, x r * Real.exp (-(x r - 1) * ‖h r‖ ^ 2)) *
    ∏ l, (‖∑ r, w l r * h r‖ ^ 2 + c) with hG
  have hGeq : ∫ z, ∏ l, (‖∑ r, b l r * z r‖ ^ 2 + c) ∂γ = ∫ h, G h ∂γ := by
    rw [htilt]; simp_rw [hwlin]; rfl
  have hpos1 : ∀ h : Fin n → ℂ, 0 < ∏ r, x r * Real.exp (-(x r - 1) * ‖h r‖ ^ 2) :=
    fun h => prod_pos fun r _ => mul_pos (hxpos r) (Real.exp_pos _)
  have hpos2 : ∀ (h : Fin n → ℂ) l, 0 < ‖∑ r, w l r * h r‖ ^ 2 + c := fun h l => by positivity
  have hGpos : ∀ h, 0 < G h := fun h => mul_pos (hpos1 h) (prod_pos fun l _ => hpos2 h l)
  have hlogG : ∀ h, Real.log (G h) = ∑ r, (Real.log (x r) - (x r - 1) * ‖h r‖ ^ 2) +
      ∑ l, Real.log (‖∑ r, w l r * h r‖ ^ 2 + c) := fun h => by
    rw [Real.log_mul (hpos1 h).ne' (prod_pos fun l _ => hpos2 h l).ne',
      Real.log_prod (fun r _ => (mul_pos (hxpos r) (Real.exp_pos _)).ne'),
      Real.log_prod (fun l _ => (hpos2 h l).ne')]
    congr 1
    refine sum_congr rfl fun r _ => ?_
    rw [Real.log_mul (hxpos r).ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  -- integrability and integrals of the pieces
  have hcoord := fun r : Fin n => integral_normSq_coord (κ := Fin n) r
  have hi1 : ∀ r, Integrable (fun h : Fin n → ℂ => Real.log (x r) - (x r - 1) * ‖h r‖ ^ 2) γ :=
    fun r => (integrable_const _).sub ((hcoord r).1.const_mul _)
  have hwsum : ∀ l, ∑ r, ‖w l r‖ ^ 2 = ∑ r, ‖v l r‖ ^ 2 * (t * x r) := fun l => by
    refine sum_congr rfl fun r _ => ?_
    simp only [hwdef, hbdef, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt ht0.le,
      Real.sq_sqrt (hxpos r).le]
    ring
  have hFl : Measurable fun z : ℂ => Real.log (‖z‖ ^ 2 + c) := by fun_prop
  have hl : ∀ l, Integrable (fun h => Real.log (‖∑ r, w l r * h r‖ ^ 2 + c)) γ ∧
      ∫ h, Real.log (‖∑ r, w l r * h r‖ ^ 2 + c) ∂γ = ψ (∑ r, ‖w l r‖ ^ 2) := fun l => by
    have hσ : ∀ z : ℂ, Real.log (‖((√(∑ r, ‖w l r‖ ^ 2) : ℝ) : ℂ) * z‖ ^ 2 + c) =
        Real.log (c + (∑ r, ‖w l r‖ ^ 2) * ‖z‖ ^ 2) := fun z => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, Real.sq_sqrt (sum_nonneg fun r _ => by positivity), add_comm]
    refine ⟨(integrable_comp_linear_iff (w l) hFl).mpr ?_, ?_⟩
    · simp_rw [hσ]
      exact integrable_log_add_mul_normSq hc0 (sum_nonneg fun r _ => by positivity)
    · rw [integral_comp_linear (w l) hFl]
      simp_rw [hσ]
      rfl
  have hint1 : Integrable (fun h : Fin n → ℂ => ∑ r, (Real.log (x r) - (x r - 1) * ‖h r‖ ^ 2)) γ :=
    integrable_finsetSum _ fun r _ => hi1 r
  have hint2 : Integrable (fun h : Fin n → ℂ => ∑ l, Real.log (‖∑ r, w l r * h r‖ ^ 2 + c)) γ :=
    integrable_finsetSum _ fun l _ => (hl l).1
  have hlogint : Integrable (fun h => Real.log (G h)) γ := by
    simp_rw [hlogG]; exact hint1.add hint2
  have hGint : Integrable G γ := by
    refine Integrable.of_integral_ne_zero ?_
    rw [← hGeq, ← hper]
    exact (lt_of_lt_of_le one_pos (one_le_permanent_pathMat hA hdiag ht0.le ht1.le)).ne'
  have hI : 0 < ∫ h, G h ∂γ := by
    rw [← hGeq, ← hper]
    exact lt_of_lt_of_le one_pos (one_le_permanent_pathMat hA hdiag ht0.le ht1.le)
  have hJ := integral_log_le_log_integral (ae_of_all _ hGpos) hGint hlogint hI
  rw [← hGeq, ← hper] at hJ
  have heval : ∫ h, Real.log (G h) ∂γ = ∑ r, (Real.log (x r) - (x r - 1)) +
      ∑ l, ψ (∑ r, ‖v l r‖ ^ 2 * (t * x r)) := by
    simp_rw [hlogG]
    rw [integral_add hint1 hint2, integral_finsetSum _ fun r _ => hi1 r,
      integral_finsetSum _ fun l _ => (hl l).1]
    congr 1
    · refine sum_congr rfl fun r _ => ?_
      rw [integral_sub (integrable_const _) ((hcoord r).1.const_mul _), integral_const_mul,
        (hcoord r).2]
      simp
    · exact sum_congr rfl fun l _ => by rw [(hl l).2, hwsum]
  -- Step 4: row mixing
  have hmix : ∑ r, α r * ψ (t * x r) ≤ ∑ l, ψ (∑ r, ‖v l r‖ ^ 2 * (t * x r)) := by
    calc ∑ r, α r * ψ (t * x r) = ∑ l, ∑ r, ‖v l r‖ ^ 2 * ψ (t * x r) := by
          rw [sum_comm]; simp_rw [← sum_mul, hcolsum]
      _ ≤ _ := sum_le_sum fun l _ => sum_mul_logGaussMoment_le univ hc0
          (fun r _ => by positivity) (hrow l) fun r _ => (mul_pos ht0 (hxpos r)).le
  -- Step 5: termwise bounds
  have hψt0 : ψ t ≤ 0 := logGaussMoment_le_zero ht0 ht1
  have hψt1 : t + Real.log (1 - t) ≤ ψ t := logGaussMoment_ge ht0 ht1
  have hterm : ∀ r, (if L < α r then max 0 (E r) else 0) + (if r ∈ T then 0 else α r * ψ t) ≤
      Real.log (x r) - (x r - 1) + α r * ψ (t * x r) := fun r => by
    by_cases hr : r ∈ T
    · have hr' := (mem_filter.mp hr).2
      have hlog := log_sub_eulerMascheroni_le_logGaussMoment hc0
        (show 0 < t * (1 + α r) by have := hαnn r; positivity)
      rw [Real.log_mul ht0.ne' (by linarith [hαnn r])] at hlog
      simp only [hx, hr, ↓reduceIte, hr'.1, max_eq_right hr'.2.le, add_zero]
      have := mul_le_mul_of_nonneg_left hlog (hαnn r)
      simp only [hE]
      nlinarith
    · have hE0 : (if L < α r then max 0 (E r) else 0) = 0 := by
        split_ifs with hL
        · exact max_eq_left (not_lt.mp fun hpos => hr (mem_filter.mpr ⟨mem_univ _, hL, hpos⟩))
        · rfl
      simp only [hx, hr, ↓reduceIte, hE0, Real.log_one, sub_self, mul_one, zero_add, le_refl]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun r _ => hterm r
  rw [sum_add_distrib] at hsum
  have hS' : ∑ r, (if r ∈ T then 0 else α r * ψ t) = (∑ r, if r ∈ T then 0 else α r) * ψ t := by
    rw [sum_mul]; exact sum_congr rfl fun r _ => by split_ifs <;> simp
  have hS'le : ∑ r, (if r ∈ T then (0 : ℝ) else α r) ≤ n := by
    rw [← htrace]; exact sum_le_sum fun r _ => by split_ifs <;> simp [hαnn r]
  have hS'nn : 0 ≤ ∑ r, (if r ∈ T then (0 : ℝ) else α r) :=
    sum_nonneg fun r _ => by split_ifs <;> simp [hαnn r]
  rw [hS'] at hsum
  have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hkey : (n : ℝ) * (t + Real.log (1 - t)) ≤ (∑ r, if r ∈ T then 0 else α r) * ψ t := by
    nlinarith
  have hsplit : ∑ r, (Real.log (x r) - (x r - 1) + α r * ψ (t * x r)) =
      ∑ r, (Real.log (x r) - (x r - 1)) + ∑ r, α r * ψ (t * x r) := sum_add_distrib
  rw [heval] at hJ
  linarith

/-! ### Prefix diagonal bound -/

/-- Principal blocks of a PSD correlation matrix have permanent at most the full permanent. -/
theorem permanent_submatrix_le_of_corr {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1) {S : Finset (Fin n)} (e : Fin m ≃ S) :
    (A.submatrix (fun a => (e a).val) fun a => (e a).val).permanent.re ≤ A.permanent.re := by
  have hblock := permanent_block_le hA S
  have hS : (A.submatrix (Subtype.val : S → Fin n) Subtype.val).permanent =
      (A.submatrix (fun a => (e a).val) fun a => (e a).val).permanent := by
    rw [← permanent_submatrix_equiv e (A.submatrix (Subtype.val : S → Fin n) Subtype.val)]; rfl
  set e' := (Fintype.equivFin (Sᶜ : Finset (Fin n))).symm
  have hSc : (A.submatrix (Subtype.val : (Sᶜ : Finset (Fin n)) → Fin n) Subtype.val).permanent =
      (A.submatrix (fun a => (e' a).val) fun a => (e' a).val).permanent := by
    rw [← permanent_submatrix_equiv e' _]; rfl
  have h1 : 1 ≤ (A.submatrix (fun a => (e' a).val) fun a => (e' a).val).permanent.re :=
    one_le_permanent_of_corr (hA.submatrix _) fun a => hdiag _
  have h0 : 0 ≤ (A.submatrix (fun a => (e a).val) fun a => (e a).val).permanent.re :=
    permanent_nonneg_of_posSemidef (hA.submatrix _)
  rw [hS, hSc] at hblock
  nlinarith

/-- **Prefix diagonal bound.** If `A ≽ Q = U Uᴴ ≽ 0` with `A` a PSD
correlation matrix, `rank Q ≤ k`, and `q ≤ Q_ii` for all `i` in a set `S` of size `m ≥ 1`, then
`q ≤ (e^{1+γ} k / m) exp (P / m)` with `P = log per A`. -/
theorem le_of_prefix_diag {n k m : ℕ} {A Q : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    (hdiag : ∀ i, A i i = 1) (hAQ : (A - Q).PosSemidef) {U : Matrix (Fin n) (Fin k) ℂ}
    (hQU : Q = U * Uᴴ) {S : Finset (Fin n)} (hS : S.card = m) (hm : 0 < m) {q : ℝ} (hq : 0 < q)
    (hqS : ∀ i ∈ S, q ≤ (Q i i).re) :
    q ≤ Real.exp (1 + Real.eulerMascheroniConstant) * k / m *
      Real.exp (Real.log A.permanent.re / m) := by
  set e : Fin m ≃ S := (hS ▸ S.equivFin).symm
  set f : Fin m → Fin n := fun a => (e a).val
  set QS := Q.submatrix f f
  set US : Matrix (Fin m) (Fin k) ℂ := U.submatrix f id
  have hQS : QS = US * USᴴ := by
    ext a b; simp [QS, US, hQU, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hqf : ∀ a, q ≤ (QS a a).re := fun a => hqS _ (e a).property
  have hdQS : ∀ a, 0 < (QS a a).re := fun a => lt_of_lt_of_le hq (hqf a)
  have hrank := log_permanent_ge_of_rank_le hQS hdQS
  -- `k ≥ 1`
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have := hdQS ⟨0, hm⟩
    simp [hQS] at this
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  -- `per QS ≤ per A`
  have hQpsd : Q.PosSemidef := hQU ▸ posSemidef_self_mul_conjTranspose U
  have hmono : QS.permanent.re ≤ (A.submatrix f f).permanent.re :=
    permanent_mono_of_le (hQpsd.submatrix f) (by
      have := hAQ.submatrix f
      rwa [Matrix.submatrix_sub] at this)
  have hle := hmono.trans (permanent_submatrix_le_of_corr hA hdiag e)
  have hQSpos : 0 < QS.permanent.re :=
    lt_of_lt_of_le (prod_pos fun a _ => hdQS a) (prod_diag_le_permanent_of_posSemidef
      (hQS ▸ posSemidef_self_mul_conjTranspose US))
  have hlog := Real.log_le_log hQSpos hle
  -- lower bounds on the three terms
  have hsum : (m : ℝ) * Real.log q ≤ ∑ a, Real.log (QS a a).re := by
    calc (m : ℝ) * Real.log q = ∑ _a : Fin m, Real.log q := by simp
      _ ≤ _ := sum_le_sum fun a _ => Real.log_le_log hq (hqf a)
  have hmk : (m : ℝ) * Real.log ((m : ℝ) / k) ≤ (m + k) * Real.log (1 + (m : ℝ) / k) := by
    have h1 : Real.log ((m : ℝ) / k) ≤ Real.log (1 + (m : ℝ) / k) :=
      Real.log_le_log (by positivity) (by linarith)
    have h2 : 0 ≤ Real.log (1 + (m : ℝ) / k) := Real.log_nonneg (by linarith [div_pos hmR hkR])
    nlinarith
  set P := Real.log A.permanent.re
  have hmain :
      Real.log q + Real.log ((m : ℝ) / k) - (1 + Real.eulerMascheroniConstant) ≤ P / m := by
    rw [le_div_iff₀ hmR]; nlinarith
  have hq' :
      q * ((m : ℝ) / k) ≤ Real.exp (1 + Real.eulerMascheroniConstant) * Real.exp (P / m) := by
    rw [← Real.exp_add, ← Real.exp_log (mul_pos hq (div_pos hmR hkR)),
      Real.log_mul hq.ne' (div_pos hmR hkR).ne']
    exact Real.exp_le_exp.mpr (by linarith)
  calc q = q * ((m : ℝ) / k) * (k / m) := by field_simp
    _ ≤ Real.exp (1 + Real.eulerMascheroniConstant) * Real.exp (P / m) * (k / m) :=
        mul_le_mul_of_nonneg_right hq' (by positivity)
    _ = _ := by ring

/-! ### Heavy/light split -/

/-- Majorant `G(u) = 2 e^u / u + e log u` used for the heavy/light tail sum. -/
private noncomputable def tailMaj (u : ℝ) : ℝ := 2 * Real.exp u / u + Real.exp 1 * Real.log u

private theorem exp_div_le_exp_div {a u : ℝ} (ha : 1 ≤ a) (hau : a ≤ u) :
    Real.exp a / a ≤ Real.exp u / u := by
  have ha0 : 0 < a := by linarith
  rw [div_le_div_iff₀ ha0 (by linarith)]
  have h2 : 0 ≤ (a - 1) * (u - a) := mul_nonneg (by linarith) (by linarith)
  have h3 : u ≤ a * Real.exp (u - a) := by nlinarith [Real.add_one_le_exp (u - a)]
  have he : Real.exp u = Real.exp a * Real.exp (u - a) := by rw [← Real.exp_add]; ring_nf
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_left h3 (Real.exp_pos a).le]

private theorem tailMaj_sub_ge {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.exp a / a * (b - a) ≤ tailMaj b - tailMaj a := by
  set k := Real.exp a / a
  have hderiv : ∀ u, 0 < u → HasDerivAt (fun u => tailMaj u - k * u)
      (2 * (Real.exp u * u - Real.exp u * 1) / u ^ 2 + Real.exp 1 * u⁻¹ - k) u := fun u hu => by
    have := (((Real.hasDerivAt_exp u).const_mul 2).div (hasDerivAt_id u) hu.ne').add
      ((Real.hasDerivAt_log hu.ne').const_mul (Real.exp 1))
    convert this.sub ((hasDerivAt_id u).const_mul k) using 1
    · funext x; simp [tailMaj]
    · simp; ring
  have hmono : MonotoneOn (fun u => tailMaj u - k * u) (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) ?_ ?_ ?_
    · exact fun u hu => (hderiv u (by linarith [hu.1])).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      exact fun u hu => (hderiv u (by linarith [hu.1])).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro u hu
      have hu1 : 1 ≤ u := by linarith [hu.1]
      have hu0 : 0 < u := by linarith
      rw [(hderiv u hu0).deriv]
      have hk : k ≤ Real.exp u / u := exp_div_le_exp_div ha hu.1.le
      -- `G'(u) ≥ e^u / u` for `u ≥ 1`
      have hG : Real.exp u / u ≤ 2 * (Real.exp u * u - Real.exp u * 1) / u ^ 2 +
          Real.exp 1 * u⁻¹ := by
        have key : Real.exp u * (2 - u) ≤ Real.exp 1 * u := by
          rcases le_total u 2 with h2 | h2
          · have hs := Real.add_one_le_exp (-(u - 1))
            have he : Real.exp u = Real.exp 1 * Real.exp (u - 1) := by
              rw [← Real.exp_add]; ring_nf
            have hprod : Real.exp (u - 1) * Real.exp (-(u - 1)) = 1 := by
              rw [← Real.exp_add]; simp
            rw [he]
            have : Real.exp (u - 1) * (2 - u) ≤ u := by
              nlinarith [Real.exp_pos (u - 1), Real.exp_pos (-(u - 1))]
            nlinarith [Real.exp_pos 1]
          · nlinarith [Real.exp_pos u, Real.exp_pos 1]
        rw [div_le_iff₀ hu0]
        field_simp
        nlinarith [Real.exp_pos u]
      linarith
  have := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  simp only at this
  linarith


private noncomputable def tailPot (P x : ℝ) : ℝ :=
  tailMaj (max (P / x) 1) - Real.exp 1 * Real.log x

private theorem tailMaj_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) : tailMaj a ≤ tailMaj b := by
  have := tailMaj_sub_ge ha hab
  have : 0 ≤ Real.exp a / a * (b - a) :=
    mul_nonneg (div_nonneg (Real.exp_pos a).le (by linarith)) (by linarith)
  linarith

private theorem exp_div_le_tailPot {P : ℝ} (hP : 0 < P) {m : ℕ} (hm : 2 ≤ m) :
    Real.exp (P / m) / m ≤ tailPot P ((m : ℝ) - 1) - tailPot P m := by
  have ha : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have ha0 : (0 : ℝ) < m := by linarith
  have ha1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hlog : 1 / (m : ℝ) ≤ Real.log m - Real.log ((m : ℝ) - 1) := by
    have := Real.log_le_sub_one_of_pos (show 0 < ((m : ℝ) - 1) / m by positivity)
    rw [Real.log_div ha1.ne' ha0.ne'] at this
    have e : ((m : ℝ) - 1) / m - 1 = -(1 / (m : ℝ)) := by field_simp; ring
    linarith
  have hPP : P / m ≤ P / ((m : ℝ) - 1) := div_le_div_of_nonneg_left hP.le ha1 (by linarith)
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  unfold tailPot
  rcases le_or_gt 1 (P / m) with h1 | h1
  · rw [max_eq_left h1, max_eq_left (h1.trans hPP)]
    have hG := tailMaj_sub_ge h1 hPP
    have hkey : Real.exp (P / m) / m ≤
        Real.exp (P / m) / (P / m) * (P / ((m : ℝ) - 1) - P / m) := by
      have e : Real.exp (P / m) / (P / m) * (P / ((m : ℝ) - 1) - P / m) =
          Real.exp (P / m) / ((m : ℝ) - 1) := by field_simp; ring
      rw [e]
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le ha1 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hlog he.le, div_pos one_pos ha0]
  · rw [max_eq_right h1.le]
    have hG := tailMaj_mono le_rfl (le_max_right (P / ((m : ℝ) - 1)) 1)
    have hexp : Real.exp (P / m) / m ≤ Real.exp 1 / m :=
      div_le_div_of_nonneg_right (Real.exp_le_exp.mpr h1.le) ha0.le
    have : Real.exp 1 / m = Real.exp 1 * (1 / m) := by ring
    nlinarith [mul_le_mul_of_nonneg_left hlog he.le]

private theorem sum_Ioc_le_tailPot {P : ℝ} (hP : 0 < P) {K : ℕ} (hK : 1 ≤ K) :
    ∀ N, K ≤ N → ∑ m ∈ Ioc K N, Real.exp (P / m) / m ≤ tailPot P K - tailPot P N := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hKN ih =>
    rw [Finset.sum_Ioc_succ_top hKN]
    have := exp_div_le_tailPot hP (m := N + 1) (by omega)
    push_cast at this ⊢
    simp only [add_sub_cancel_right] at this
    exact (add_le_add ih this).trans (le_of_eq (by ring))

/-- **Heavy/light tail sum.** For `u₀ ≥ 2` and `P ≥ u₀²`,
`∑_{m = ⌊P/u₀⌋ + 1}^{N} e^{P/m} / m ≤ 3 e^{u₀} / u₀ + e (1 + log N)`. -/
theorem sum_Ioc_exp_div_le {P u₀ : ℝ} (hu : 2 ≤ u₀) (hP : u₀ ^ 2 ≤ P) (N : ℕ) :
    ∑ m ∈ Ioc ⌊P / u₀⌋₊ N, Real.exp (P / m) / m ≤
      3 * Real.exp u₀ / u₀ + Real.exp 1 * (1 + Real.log N) := by
  set M := ⌊P / u₀⌋₊ with hMdef
  have hu0 : 0 < u₀ := by linarith
  have hP0 : 0 < P := by nlinarith
  have hPu : u₀ ≤ P / u₀ := by rw [le_div_iff₀ hu0]; nlinarith
  have hM1 : P / u₀ < M + 1 := Nat.lt_floor_add_one _
  have hMu : u₀ < (M : ℝ) + 1 := lt_of_le_of_lt hPu hM1
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hRHS : 0 ≤ 3 * Real.exp u₀ / u₀ + Real.exp 1 * (1 + Real.log N) := by positivity
  rcases le_or_gt N M with hNM | hNM
  · rw [Finset.Ioc_eq_empty (by omega), sum_empty]; exact hRHS
  have hM2 : 2 ≤ M := Nat.le_floor (by norm_num; linarith)
  rw [← Finset.sum_Ioc_consecutive _ (Nat.le_add_right M 1) (show M + 1 ≤ N by omega),
    Nat.Ioc_succ_singleton, sum_singleton]
  -- first term
  have hM1' : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hfirst : Real.exp (P / ((M + 1 : ℕ) : ℝ)) / ((M + 1 : ℕ) : ℝ) ≤ Real.exp u₀ / u₀ := by
    push_cast
    have h1 : P / ((M : ℝ) + 1) ≤ u₀ := by
      rw [div_le_iff₀ hM1']; rw [div_lt_iff₀ hu0] at hM1; linarith
    calc Real.exp (P / ((M : ℝ) + 1)) / ((M : ℝ) + 1) ≤ Real.exp u₀ / ((M : ℝ) + 1) :=
          div_le_div_of_nonneg_right (Real.exp_le_exp.mpr h1) hM1'.le
      _ ≤ Real.exp u₀ / u₀ := div_le_div_of_nonneg_left (Real.exp_pos _).le hu0 hMu.le
  -- telescoping part
  have htel := sum_Ioc_le_tailPot hP0 (K := M + 1) (by omega) N (by omega)
  have hGtop : tailMaj (max (P / ((M + 1 : ℕ) : ℝ)) 1) ≤ tailMaj u₀ := by
    refine tailMaj_mono (le_max_right _ _) (max_le ?_ (by linarith))
    push_cast; rw [div_le_iff₀ hM1']; rw [div_lt_iff₀ hu0] at hM1; linarith
  have hGbot : tailMaj 1 ≤ tailMaj (max (P / N) 1) := tailMaj_mono le_rfl (le_max_right _ _)
  have hG1 : tailMaj 1 = 2 * Real.exp 1 := by simp [tailMaj]
  have hlogM : Real.log u₀ ≤ Real.log ((M + 1 : ℕ) : ℝ) := by
    push_cast; exact Real.log_le_log hu0 hMu.le
  unfold tailPot at htel
  have hGu : tailMaj u₀ = 2 * Real.exp u₀ / u₀ + Real.exp 1 * Real.log u₀ := rfl
  have h3 : 3 * Real.exp u₀ / u₀ = Real.exp u₀ / u₀ + 2 * Real.exp u₀ / u₀ := by ring
  linarith [mul_le_mul_of_nonneg_left hlogM (Real.exp_pos 1).le, Real.exp_pos 1]


/-- **Heavy/light split.** Let `σ` sort the diagonal of `Q` in
nonincreasing order, `P = log per A ≥ u₀²` with `u₀ ≥ 2`, and `M = ⌊P / u₀⌋`. The heavy set
`H = σ '' {m < M}` has `|H| ≤ P / u₀`, and the light diagonal mass
`T_L = ∑_{m ≥ M} Q_{σ m, σ m}` satisfies `T_L ≤ e^{1+γ} k (3 e^{u₀} / u₀ + e (1 + log n))`. -/
theorem heavyLight_card_and_tail_le {n k : ℕ} {A Q : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1) (hAQ : (A - Q).PosSemidef)
    {U : Matrix (Fin n) (Fin k) ℂ} (hQU : Q = U * Uᴴ) (σ : Fin n ≃ Fin n)
    (hσ : Antitone fun m => (Q (σ m) (σ m)).re) {u₀ : ℝ} (hu : 2 ≤ u₀)
    (hP : u₀ ^ 2 ≤ Real.log A.permanent.re) :
    (((univ.filter fun m : Fin n => (m : ℕ) < ⌊Real.log A.permanent.re / u₀⌋₊).map
        σ.toEmbedding).card : ℝ) ≤ Real.log A.permanent.re / u₀ ∧
      ∑ m ∈ univ.filter (fun m : Fin n => ⌊Real.log A.permanent.re / u₀⌋₊ ≤ (m : ℕ)),
          (Q (σ m) (σ m)).re ≤
        Real.exp (1 + Real.eulerMascheroniConstant) * k *
          (3 * Real.exp u₀ / u₀ + Real.exp 1 * (1 + Real.log n)) := by
  set P := Real.log A.permanent.re with hPdef
  set M := ⌊P / u₀⌋₊ with hM
  set C := Real.exp (1 + Real.eulerMascheroniConstant) * k with hC
  have hu0 : 0 < u₀ := by linarith
  have hPu : 0 ≤ P / u₀ := div_nonneg (by nlinarith) hu0.le
  refine ⟨?_, ?_⟩
  · rw [card_map]
    have hcard : (univ.filter fun m : Fin n => (m : ℕ) < M).card ≤ M := by
      calc (univ.filter fun m : Fin n => (m : ℕ) < M).card ≤ (range M).card :=
            card_le_card_of_injOn (fun m => (m : ℕ)) (fun m hm => by
              simpa using (mem_filter.mp hm).2) (fun a _ b _ h => Fin.ext h)
        _ = M := card_range M
    calc ((univ.filter fun m : Fin n => (m : ℕ) < M).card : ℝ) ≤ M := by exact_mod_cast hcard
      _ ≤ P / u₀ := Nat.floor_le hPu
  · have hC0 : 0 ≤ C := by positivity
    have hterm : ∀ m : Fin n, (Q (σ m) (σ m)).re ≤
        C * (Real.exp (P / ((m : ℕ) + 1 : ℕ)) / ((m : ℕ) + 1 : ℕ)) := fun m => by
      rcases le_or_gt (Q (σ m) (σ m)).re 0 with h0 | h0
      · exact h0.trans (by positivity)
      have hS : ((Finset.Iic m).map σ.toEmbedding).card = (m : ℕ) + 1 := by
        rw [card_map, Fin.card_Iic]
      have h := le_of_prefix_diag hA hdiag hAQ hQU hS (Nat.succ_pos _) h0 fun i hi => by
        obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
        exact hσ (mem_Iic.mp hj)
      rw [hC]
      calc (Q (σ m) (σ m)).re ≤ _ := h
        _ = _ := by ring
    calc ∑ m ∈ univ.filter (fun m : Fin n => M ≤ (m : ℕ)), (Q (σ m) (σ m)).re
        ≤ ∑ m ∈ univ.filter (fun m : Fin n => M ≤ (m : ℕ)),
            C * (Real.exp (P / ((m : ℕ) + 1 : ℕ)) / ((m : ℕ) + 1 : ℕ)) :=
          sum_le_sum fun m _ => hterm m
      _ = C * ∑ j ∈ (univ.filter (fun m : Fin n => M ≤ (m : ℕ))).image
            (fun m : Fin n => (m : ℕ) + 1),
            Real.exp (P / j) / j := by
          rw [← mul_sum, sum_image fun a _ b _ h => Fin.ext (by simpa using h)]
      _ ≤ C * ∑ j ∈ Ioc M n, Real.exp (P / j) / j := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => by
            positivity) hC0
          intro j hj
          obtain ⟨m, hm, rfl⟩ := mem_image.mp hj
          have := (mem_filter.mp hm).2
          exact mem_Ioc.mpr ⟨by omega, by omega⟩
      _ ≤ C * (3 * Real.exp u₀ / u₀ + Real.exp 1 * (1 + Real.log n)) :=
          mul_le_mul_of_nonneg_left (sum_Ioc_exp_div_le hu hP n) hC0

end Lieb
