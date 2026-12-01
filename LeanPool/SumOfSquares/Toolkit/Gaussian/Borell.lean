/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Borell's function

The standard Gaussian density `φ` (`SoS.Gaussian.Borell.density`), distribution function
`Φ(x) = 1/2 + ∫₀ˣ φ` (`SoS.Gaussian.Borell.cdf`), and quantile `Φ⁻¹`
(`SoS.Gaussian.Borell.quantile`); for `-1 < t < 1`, with `σ(t) = √(1 - t²)`
(`SoS.Gaussian.Borell.sigma`), the density `φ_t(u, v) = φ(u) φ((v - t u)/σ)/σ`
(`SoS.Gaussian.Borell.plackett`) of a pair of standard Gaussians with correlation `t`; and
Borell's function `J_t(x, y) = x y + ∫₀ᵗ φ_r(Φ⁻¹(x), Φ⁻¹(y)) dr` (`SoS.Gaussian.Borell.kernel`),
the Gaussian quadrant probability by Plackett's identity (`SoS.Gaussian.quadrant_eq_kernel`).

* `Φ(x) = (1 + erf(x/√2))/2` and `Φ⁻¹(u) = √2 erf⁻¹(2u - 1)` by Tau Ceti's error function, whence
  `Φ` is a strictly increasing bijection onto `(0, 1)` with `Φ(-x) = 1 - Φ(x)`, and
  `(Φ⁻¹)' = 1/φ(Φ⁻¹)` on `(0, 1)` (`SoS.Gaussian.Borell.quantile_deriv`).
* `φ_t(u, v) = e^{-(u² - 2tuv + v²)/(2σ²)}/(2πσ)`, so `φ_t` is symmetric
  (`SoS.Gaussian.Borell.plackett_symm`), and `∂_u φ_t(u, v) = φ_t(u, v) (t v - u)/σ²`
  (`SoS.Gaussian.Borell.plackett_deriv_u`); also `∂_t Φ((v - t u)/σ) = φ((v - t u)/σ) (t v - u)/σ³`
  (`SoS.Gaussian.Borell.conditionalCDF_deriv_t`).
* `J_t(x, y) ≥ x y` for `t ≥ 0`, `J_t(x, y) = J_t(y, x)`, and Sheppard's formula
  `J_t(1/2, 1/2) = 1/4 + arcsin t/(2π)` for `-1 < t < 1` (`SoS.Gaussian.Borell.kernel_half`).
* With `z = Φ⁻¹(x)`, `w = Φ⁻¹(y)`, `J_x = Φ((w - t z)/σ)` (`SoS.Gaussian.Borell.kernelX`), the
  derivatives `∂_x J_x = -t φ_t(z, w)/φ(z)²` (`SoS.Gaussian.Borell.kernelXX`) and
  `∂_y J_x = φ_t(z, w)/(φ(z) φ(w))` (`SoS.Gaussian.Borell.kernelXY`). That `J_x` is the
  derivative of `J` in `x` is `SoS.Gaussian.Borell.kernel_deriv_x`, in
  `SumOfSquares.Toolkit.Gaussian.Borell.Derivatives`.

The definitions and the statements, except `SoS.Gaussian.Borell.integrable_density_mul_cdf`,
follow OpenAI's `openai/math`, file `lean/OAI/Computability/MaxCut/Estimates/Density.lean`, commit
`4eaee87`; the proofs are ours, by the same routes for the elementary calculus (`(Φ⁻¹)'` from `Φ'`,
Sheppard's formula from `arcsin' = 1/σ`, the chain rule for `J_xx` and `J_xy`) and through the
error function and the closed form of `φ_t` for the properties of `Φ`, `Φ⁻¹`, and `φ_t`.
-/

@[expose] public section

namespace SoS

namespace Gaussian

namespace Borell

open MeasureTheory Set Filter Topology
open ProbabilityTheory (gaussianPDFReal)
open TauCeti.Real (erf)

/-! ### The standard Gaussian density -/

/-- The standard Gaussian density `φ(x) = e^{-x²/2}/√(2π)`. -/
noncomputable def density (x : ℝ) : ℝ := gaussianPDFReal 0 1 x

/-- The standard Gaussian distribution function `Φ(x) = 1/2 + ∫₀ˣ φ`. -/
noncomputable def cdf (x : ℝ) : ℝ := (1 / 2 : ℝ) + ∫ t in (0 : ℝ)..x, density t

/-- `φ(x) = e^{-x²/2}/√(2π)`. -/
private theorem density_eq (x : ℝ) :
    density x = (√(2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) :=
  TauCeti.Probability.gaussianPDFReal_zero_one x

/-- The standard Gaussian density is positive. -/
theorem density_pos (x : ℝ) : 0 < density x :=
  ProbabilityTheory.gaussianPDFReal_pos 0 1 x one_ne_zero

/-- The standard Gaussian density is nonnegative. -/
theorem density_nonneg (x : ℝ) : 0 ≤ density x :=
  ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x

/-- The standard Gaussian density is continuous. -/
theorem density_continuous : Continuous density := by
  simp only [funext density_eq]
  fun_prop

/-- The standard Gaussian density is integrable. -/
theorem density_integrable : Integrable density :=
  ProbabilityTheory.integrable_gaussianPDFReal 0 1

/-- `φ'(x) = -x φ(x)`. -/
theorem density_deriv (x : ℝ) : HasDerivAt density (-x * density x) x := by
  have h := TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x
  rw [sub_zero, NNReal.coe_one, div_one] at h
  exact h

/-- `φ(u) φ(v) = φ(0)² e^{-u²/2 - v²/2}`. -/
theorem density_mul (u v : ℝ) : density u * density v =
    density 0 ^ 2 * Real.exp (-u ^ 2 / 2 + -v ^ 2 / 2) := by
  simp only [density_eq, Real.exp_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, neg_zero, Real.exp_zero, mul_one, neg_div]
  ring

/-- `φ(0)² = 1/(2π)`. -/
theorem density_zero_sq : density 0 ^ 2 = (2 * Real.pi)⁻¹ := by
  rw [density_eq, mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
  simp

/-! ### The distribution function -/

/-- `Φ(x) = (1 + erf(x/√2))/2`. -/
private theorem cdf_eq_erf (x : ℝ) : cdf x = (1 + erf (x / √2)) / 2 := by
  have h : ∫ t in (0 : ℝ)..x, gaussianPDFReal 0 1 t = erf (x / √2) / 2 := by
    simpa using TauCeti.Probability.intervalIntegral_gaussianPDFReal 0 (v := 1) 0 x
  rw [cdf, show ∫ t in (0 : ℝ)..x, density t = _ from h]
  ring

/-- `Φ' = φ`. -/
theorem cdf_deriv (x : ℝ) : HasDerivAt cdf (density x) x :=
  ((density_continuous.integral_hasStrictDerivAt 0 x).hasDerivAt).const_add (1 / 2)

/-- `Φ` is continuous. -/
theorem cdf_continuous : Continuous cdf :=
  Differentiable.continuous fun x ↦ (cdf_deriv x).differentiableAt

/-- `Φ` is strictly increasing. -/
theorem cdf_strictMono : StrictMono cdf :=
  strictMono_of_hasDerivAt_pos cdf_deriv density_pos

/-- `Φ(0) = 1/2`. -/
@[simp] theorem cdf_zero : cdf 0 = 1 / 2 := by simp [cdf]

/-- `Φ(x) = ∫_{t ≤ x} φ(t) dt`. -/
theorem cdf_eq_integral (x : ℝ) : cdf x = ∫ t in Iic x, density t := by
  have h := TauCeti.Probability.integral_Iic_gaussianPDFReal 0 one_ne_zero x
  simp only [NNReal.coe_one, mul_one, sub_zero] at h
  exact (cdf_eq_erf x).trans h.symm

/-- `0 < Φ(x) < 1`. -/
theorem cdf_mem_Ioo (x : ℝ) : cdf x ∈ Ioo (0 : ℝ) 1 := by
  rw [cdf_eq_erf]
  constructor <;> linarith [TauCeti.Real.neg_one_lt_erf (x / √2), TauCeti.Real.erf_lt_one (x / √2)]

/-- `Φ(-x) = 1 - Φ(x)`. -/
theorem cdf_neg (x : ℝ) : cdf (-x) = 1 - cdf x := by
  rw [cdf_eq_erf, cdf_eq_erf, neg_div, TauCeti.Real.erf_neg]
  ring

/-- `x ↦ φ(x) Φ(g(x))` is integrable for almost everywhere measurable `g`. -/
theorem integrable_density_mul_cdf {g : ℝ → ℝ} (hg : AEMeasurable g) :
    Integrable fun x ↦ density x * cdf (g x) := by
  refine density_integrable.mono' (density_continuous.measurable.aemeasurable.mul
    (cdf_continuous.measurable.comp_aemeasurable hg)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (density_pos x), abs_of_pos (cdf_mem_Ioo _).1]
  exact mul_le_of_le_one_right (density_nonneg x) (cdf_mem_Ioo _).2.le

/-- `Φ(x) → 1` as `x → ∞`. -/
theorem cdf_tendsto_atTop : Tendsto cdf atTop (𝓝 1) := by
  have h := ((TauCeti.Real.tendsto_erf_atTop.comp
    (tendsto_id.atTop_div_const (Real.sqrt_pos.2 two_pos))).const_add 1).div_const 2
  rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num] at h
  exact h.congr fun x ↦ (cdf_eq_erf x).symm

/-! ### The quantile -/

/-- The standard Gaussian quantile `Φ⁻¹`. -/
noncomputable def quantile : ℝ → ℝ := Function.invFun cdf

/-- `Φ⁻¹(Φ(x)) = x`. -/
@[simp] theorem quantile_cdf (x : ℝ) : quantile (cdf x) = x :=
  Function.leftInverse_invFun cdf_strictMono.injective x

/-- `Φ(√2 erf⁻¹(2u - 1)) = u` for `0 < u < 1`. -/
private theorem cdf_sqrt_two_mul_erfInv {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    cdf (√2 * Real.erfInv (2 * u - 1)) = u := by
  rw [cdf_eq_erf, mul_div_cancel_left₀ _ (Real.sqrt_pos.2 two_pos).ne',
    Real.erf_erfInv ⟨by linarith [hu.1], by linarith [hu.2]⟩]
  ring

/-- `Φ⁻¹(u) = √2 erf⁻¹(2u - 1)` for `0 < u < 1`. -/
private theorem quantile_eq {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    quantile u = √2 * Real.erfInv (2 * u - 1) := by
  conv_lhs => rw [← cdf_sqrt_two_mul_erfInv hu]
  exact quantile_cdf _

/-- `Φ(Φ⁻¹(x)) = x` for `0 < x < 1`. -/
theorem cdf_quantile {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : cdf (quantile x) = x := by
  rw [quantile_eq hx, cdf_sqrt_two_mul_erfInv hx]

/-- `Φ⁻¹` is strictly increasing on `(0, 1)`. -/
theorem quantile_strictMonoOn : StrictMonoOn quantile (Ioo (0 : ℝ) 1) := fun a ha b hb hab ↦ by
  rw [← cdf_strictMono.lt_iff_lt, cdf_quantile ha, cdf_quantile hb]
  exact hab

/-- `(Φ⁻¹)'(x) = 1/φ(Φ⁻¹(x))` for `0 < x < 1`. -/
theorem quantile_deriv {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt quantile (density (quantile x))⁻¹ x := by
  have hn : Ioo (0 : ℝ) 1 ∈ 𝓝 x := Ioo_mem_nhds hx.1 hx.2
  have hc : ContinuousAt (fun u ↦ √2 * Real.erfInv (2 * u - 1)) x :=
    continuousAt_const.mul ((Real.continuousAt_erfInv
      ⟨by linarith [hx.1], by linarith [hx.2]⟩).comp (by fun_prop))
  exact (cdf_deriv (quantile x)).of_local_left_inverse
    (hc.congr (eventually_of_mem hn fun u hu ↦ (quantile_eq hu).symm)) (density_pos _).ne'
    (eventually_of_mem hn fun u hu ↦ cdf_quantile hu)

/-- `Φ⁻¹(1/2) = 0`. -/
theorem quantile_half : quantile (1 / 2) = 0 := by
  rw [← cdf_zero, quantile_cdf]

/-! ### The bivariate density -/

/-- `σ(t) = √(1 - t²)`. -/
noncomputable def sigma (t : ℝ) : ℝ := Real.sqrt (1 - t ^ 2)

/-- The argument `(v - t u)/σ(t)` of the conditional distribution function: `Φ((v - t u)/σ)` is
the probability that `t u + σ Z ≤ v` for a standard Gaussian `Z`. -/
noncomputable def conditionalArg (t u v : ℝ) : ℝ := (v - t * u) / sigma t

/-- The density `φ_t(u, v) = φ(u) φ((v - t u)/σ)/σ` of a pair of standard Gaussians with
correlation `t`. -/
noncomputable def plackett (t u v : ℝ) : ℝ :=
  density u * density (conditionalArg t u v) / sigma t

/-- Borell's function `J_t(x, y) = x y + ∫₀ᵗ φ_r(Φ⁻¹(x), Φ⁻¹(y)) dr`. -/
noncomputable def kernel (t x y : ℝ) : ℝ :=
  x * y + ∫ r in (0 : ℝ)..t, plackett r (quantile x) (quantile y)

/-- `0 < 1 - t²` for `-1 < t < 1`. -/
private theorem one_sub_sq_pos {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : 0 < 1 - t ^ 2 := by
  nlinarith [ht.1, ht.2]

/-- `σ(t) > 0` for `-1 < t < 1`. -/
theorem sigma_pos {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : 0 < sigma t :=
  Real.sqrt_pos.2 (one_sub_sq_pos ht)

/-- `σ(t)² = 1 - t²` for `-1 ≤ t ≤ 1`. -/
theorem sigma_sq {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : (sigma t) ^ 2 = 1 - t ^ 2 :=
  Real.sq_sqrt (by nlinarith [mul_nonneg (sub_nonneg.2 ht.1) (sub_nonneg.2 ht.2)])

/-- `σ(t) = 0` outside `(-1, 1)`. -/
private theorem sigma_eq_zero {t : ℝ} (ht : t ∉ Ioo (-1 : ℝ) 1) : sigma t = 0 := by
  refine Real.sqrt_eq_zero'.2 ?_
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht
  rcases ht with h | h <;> nlinarith

/-- `σ` is continuous. -/
theorem sigma_continuous : Continuous sigma :=
  Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))

/-- `σ'(t) = -t/σ(t)` for `-1 < t < 1`. -/
private theorem sigma_deriv {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt sigma (-t / sigma t) t := by
  refine (((hasDerivAt_pow 2 t).const_sub 1).sqrt (one_sub_sq_pos ht).ne').congr_deriv ?_
  rw [sigma]
  field_simp
  norm_num

/-- `[0, t] ⊆ (-1, 1)` for `-1 < t < 1`. -/
private theorem mem_Ioo_of_mem_uIcc {t r : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (hr : r ∈ uIcc 0 t) :
    r ∈ Ioo (-1 : ℝ) 1 :=
  ordConnected_Ioo.uIcc_subset ⟨by norm_num, by norm_num⟩ ht hr

/-- The bivariate density: `φ(u) φ((v - t u)/σ) = φ(0)² e^{-(u² - 2tuv + v²)/(2(1 - t²))}`. -/
private theorem density_mul_density_conditionalArg {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1)
    (u v : ℝ) : density u * density (conditionalArg t u v) =
      density 0 ^ 2 * Real.exp (-(u ^ 2 - 2 * t * u * v + v ^ 2) / (2 * (1 - t ^ 2))) := by
  have h := (one_sub_sq_pos ht).ne'
  rw [density_mul, conditionalArg, div_pow, sigma_sq (Ioo_subset_Icc_self ht)]
  congr 2
  field_simp
  ring

/-- `φ_t(u, v) ≥ 0`. -/
private theorem plackett_nonneg (t u v : ℝ) : 0 ≤ plackett t u v :=
  div_nonneg (mul_nonneg (density_nonneg u) (density_nonneg _)) (Real.sqrt_nonneg _)

/-- `φ_t(u, v) > 0` for `-1 < t < 1`. -/
theorem plackett_pos {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (u v : ℝ) :
    0 < plackett t u v :=
  div_pos (mul_pos (density_pos u) (density_pos _)) (sigma_pos ht)

/-- `(t, u, v) ↦ φ_t(u, v)` is continuous on `(-1, 1) × ℝ²`. -/
theorem plackett_continuousOn :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => plackett p.1 p.2.1 p.2.2)
      {p | p.1 ∈ Ioo (-1 : ℝ) 1} := by
  have hσ : ∀ p ∈ {p : ℝ × ℝ × ℝ | p.1 ∈ Ioo (-1 : ℝ) 1}, sigma p.1 ≠ 0 :=
    fun p hp ↦ (sigma_pos hp).ne'
  have hd := density_continuous
  have hs := sigma_continuous
  unfold plackett conditionalArg
  fun_prop (disch := assumption)

/-- `φ_t(u, v) = φ_t(v, u)` (outside `(-1, 1)` both sides are `0`, since `σ(t) = 0`). -/
theorem plackett_symm (t u v : ℝ) : plackett t u v = plackett t v u := by
  by_cases ht : t ∈ Ioo (-1 : ℝ) 1
  · rw [plackett, plackett, density_mul_density_conditionalArg ht,
      density_mul_density_conditionalArg ht]
    ring_nf
  · simp [plackett, sigma_eq_zero ht]

/-- `∂_u (v - t u)/σ = -t/σ`. -/
theorem conditionalArg_deriv_u (t u v : ℝ) :
    HasDerivAt (fun z => conditionalArg t z v) (-t / sigma t) u :=
  ((((hasDerivAt_id u).const_mul t).const_sub v).div_const (sigma t)).congr_deriv (by ring)

/-- `∂_v (v - t u)/σ = 1/σ`. -/
theorem conditionalArg_deriv_v (t u v : ℝ) :
    HasDerivAt (conditionalArg t u) (1 / sigma t) v :=
  ((hasDerivAt_id v).sub_const (t * u)).div_const (sigma t)

/-- `∂_t (v - t u)/σ(t) = (t v - u)/σ³`. -/
private theorem conditionalArg_deriv_t {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (u v : ℝ) :
    HasDerivAt (fun r => conditionalArg r u v) ((t * v - u) / sigma t ^ 3) t := by
  have hs := (sigma_pos ht).ne'
  refine (((hasDerivAt_mul_const u).const_sub v).div (sigma_deriv ht) hs).congr_deriv ?_
  field_simp
  linear_combination (-u) * sigma_sq (Ioo_subset_Icc_self ht)

/-- `∂_u φ_t(u, v) = φ_t(u, v) (t v - u)/σ²` (outside `(-1, 1)` both sides are `0`, since
`σ(t) = 0`). -/
theorem plackett_deriv_u (t u v : ℝ) :
    HasDerivAt (fun z => plackett t z v)
      (density u * density (conditionalArg t u v) * (t * v - u) / sigma t ^ 3) u := by
  by_cases ht : t ∈ Ioo (-1 : ℝ) 1
  swap
  · simpa [plackett, sigma_eq_zero ht] using hasDerivAt_const u (0 : ℝ)
  have h1 := (one_sub_sq_pos ht).ne'
  have hs := (sigma_pos ht).ne'
  have hE : HasDerivAt (fun z ↦ -(z ^ 2 - 2 * t * z * v + v ^ 2) / (2 * (1 - t ^ 2)))
      ((t * v - u) / (1 - t ^ 2)) u := by
    have h := (((hasDerivAt_pow 2 u).fun_sub ((hasDerivAt_id u).const_mul (2 * t * v))).add_const
      (v ^ 2)).fun_neg.div_const (2 * (1 - t ^ 2))
    convert h using 1
    · ext z
      simp only [id]
      ring
    · field_simp
      ring
  have hfun : (fun z ↦ plackett t z v) = fun z ↦
      density 0 ^ 2 * Real.exp (-(z ^ 2 - 2 * t * z * v + v ^ 2) / (2 * (1 - t ^ 2))) / sigma t :=
    funext fun z ↦ by rw [plackett, density_mul_density_conditionalArg ht]
  have h3 : sigma t ^ 3 = (1 - t ^ 2) * sigma t := by
    rw [pow_succ, sigma_sq (Ioo_subset_Icc_self ht)]
  rw [hfun, density_mul_density_conditionalArg ht, h3]
  refine ((hE.exp.const_mul (density 0 ^ 2)).div_const (sigma t)).congr_deriv ?_
  field_simp

/-- `∂_t Φ((v - t u)/σ(t)) = φ((v - t u)/σ) (t v - u)/σ³`. -/
theorem conditionalCDF_deriv_t {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (u v : ℝ) :
    HasDerivAt (fun r => cdf (conditionalArg r u v))
      (density (conditionalArg t u v) * (t * v - u) / sigma t ^ 3) t :=
  ((cdf_deriv _).comp t (conditionalArg_deriv_t ht u v)).congr_deriv (mul_div_assoc _ _ _).symm

/-! ### Borell's function -/

/-- `J_t(x, y) ≥ x y` for `t ≥ 0`. -/
theorem kernel_ge_product {t : ℝ} (ht : 0 ≤ t) (x y : ℝ) : x * y ≤ kernel t x y :=
  le_add_of_nonneg_right (intervalIntegral.integral_nonneg ht fun _ _ ↦ plackett_nonneg _ _ _)

/-- `J_t(x, y) = J_t(y, x)`. -/
theorem kernel_symm (t x y : ℝ) : kernel t x y = kernel t y x := by
  rw [kernel, kernel, mul_comm x y,
    intervalIntegral.integral_congr fun r _ ↦ plackett_symm r (quantile x) (quantile y)]

/-- **Sheppard's formula** `J_t(1/2, 1/2) = 1/4 + arcsin t/(2π)` for `-1 < t < 1`. -/
theorem kernel_half {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    kernel t (1 / 2) (1 / 2) = 1 / 4 + Real.arcsin t / (2 * Real.pi) := by
  have hp (r : ℝ) : plackett r 0 0 = (2 * Real.pi)⁻¹ * (1 / sigma r) := by
    rw [plackett, conditionalArg, mul_zero, sub_zero, zero_div, ← sq, density_zero_sq,
      mul_one_div]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Real.arcsin)
    (f' := fun r ↦ 1 / sigma r)
    (fun r hr ↦ Real.hasDerivAt_arcsin (mem_Ioo_of_mem_uIcc ht hr).1.ne'
      (mem_Ioo_of_mem_uIcc ht hr).2.ne)
    (continuousOn_const.div sigma_continuous.continuousOn fun r hr ↦
      (sigma_pos (mem_Ioo_of_mem_uIcc ht hr)).ne').intervalIntegrable
  rw [kernel, quantile_half]
  simp only [hp, intervalIntegral.integral_const_mul, hftc, Real.arcsin_zero, sub_zero]
  ring

/-! ### The first and second derivatives -/

/-- `J_x(x, y) = Φ((Φ⁻¹(y) - t Φ⁻¹(x))/σ)`, the derivative of Borell's function in `x`
(`SoS.Gaussian.Borell.kernel_deriv_x`). -/
noncomputable def kernelX (t x y : ℝ) : ℝ := cdf (conditionalArg t (quantile x) (quantile y))

/-- `J_xx(x, y) = -t φ_t(Φ⁻¹(x), Φ⁻¹(y))/φ(Φ⁻¹(x))²`, the derivative of `J_x` in `x`. -/
noncomputable def kernelXX (t x y : ℝ) : ℝ :=
  -t * plackett t (quantile x) (quantile y) / density (quantile x) ^ 2

/-- `J_xy(x, y) = φ_t(Φ⁻¹(x), Φ⁻¹(y))/(φ(Φ⁻¹(x)) φ(Φ⁻¹(y)))`, the derivative of `J_x` in `y`. -/
noncomputable def kernelXY (t x y : ℝ) : ℝ :=
  plackett t (quantile x) (quantile y) / (density (quantile x) * density (quantile y))

/-- `∂_x J_x = J_xx` at `x ∈ (0, 1)`. -/
theorem kernelX_deriv_x {t x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun z => kernelX t z y) (kernelXX t x y) x := by
  refine ((cdf_deriv _).comp x ((conditionalArg_deriv_u t _ _).comp x
    (quantile_deriv hx))).congr_deriv ?_
  simp only [kernelXX, plackett, Function.comp_apply]
  field_simp [(density_pos (quantile x)).ne']

/-- `∂_y J_x = J_xy` at `y ∈ (0, 1)`. -/
theorem kernelX_deriv_y {t x y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (kernelX t x) (kernelXY t x y) y := by
  refine ((cdf_deriv _).comp y ((conditionalArg_deriv_v t _ _).comp y
    (quantile_deriv hy))).congr_deriv ?_
  simp only [kernelXY, plackett, Function.comp_apply]
  field_simp [(density_pos (quantile x)).ne', (density_pos (quantile y)).ne']

end Borell

end Gaussian

end SoS
