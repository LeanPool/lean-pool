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

public import LeanPool.SumOfSquares.Toolkit.Basic
public import LeanPool.SumOfSquares.Toolkit.Gaussian.Borell
public import Mathlib.Probability.CDF
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# The Gaussian quadrant probability

For standard Gaussians `G₁ = Z₁` and `G₂ = ρ Z₁ + √(1 - ρ²) Z₂` with correlation `ρ`, where
`Z₁, Z₂` are independent with law `gaussianReal 0 1` and distribution function `Φ`, the quadrant
probability is `J_ρ(μ, ν) = P[Φ(G₁) ≤ μ, Φ(G₂) ≤ ν]` (`SoS.Gaussian.quadrant`); for
`0 < μ, ν < 1` it is `P[G₁ ≤ Φ⁻¹(μ), G₂ ≤ Φ⁻¹(ν)]`.

* **Plackett's identity** (`SoS.Gaussian.quadrant_eq_kernel`): for `-1 < ρ < 1` and
  `0 < μ, ν < 1`, `J_ρ(μ, ν) = μ ν + ∫₀^ρ φ_r(Φ⁻¹(μ), Φ⁻¹(ν)) dr`, Borell's function
  `SoS.Gaussian.Borell.kernel ρ μ ν`, with `φ_r` the density of a pair of standard Gaussians with
  correlation `r`; equivalently, `J_ρ(μ, ν) = ∫_{x ≤ Φ⁻¹(μ)} φ(x) Φ((Φ⁻¹(ν) - ρ x)/σ) dx` with
  `σ = √(1 - ρ²)` (`SoS.Gaussian.kernel_eq_setIntegral`).
* `J_ρ(μ, ν) ≥ μ ν` for `0 ≤ ρ < 1` and `μ, ν ∈ [0, 1]` (`SoS.Gaussian.mul_le_quadrant`), and
  Sheppard's formula `J_ρ(1/2, 1/2) = 1/4 + arcsin ρ/(2π)` (`SoS.Gaussian.quadrant_half`).

**Proof of Plackett's identity.** The distribution function `SoS.Gaussian.Borell.cdf` is
Mathlib's (`SoS.Gaussian.cdf_eq`). Conditioning on `Z₁` (Tonelli on the product measure),
`J_ρ = ∫_{x ≤ z} φ(x) Φ((w - ρ x)/σ) dx` with `z = Φ⁻¹(μ)`, `w = Φ⁻¹(ν)`, and `σ = √(1 - ρ²)`.
Differentiating under the integral sign (the derivatives are dominated on compact subintervals of
`(-1, 1)` by a multiple of `(1 + |x|) φ(x)`), `∂_ρ J_ρ = ∫_{x ≤ z} ∂_x φ_ρ(x, w) dx = φ_ρ(z, w)`,
since `∂_ρ Φ((w - ρx)/σ) = φ((w - ρx)/σ) (ρ w - x)/σ³` and `∂_x φ_ρ(x, w) = φ_ρ(x, w) (ρ w - x)/σ²`.
At `ρ = 0`, `J_0 = μ ν` by independence. The kernel has the same value at `0` and the same
derivative in `ρ`.
-/

@[expose] public section

namespace SoS

namespace Gaussian

open MeasureTheory ProbabilityTheory

/-- The Gaussian quadrant probability `J_ρ(μ, ν) = P[Φ(G₁) ≤ μ, Φ(G₂) ≤ ν]` for the standard
Gaussians `G₁ = Z₁` and `G₂ = ρ Z₁ + √(1 - ρ²) Z₂` with correlation `ρ`, where `Z₁, Z₂` are
independent standard Gaussians and `Φ` is their distribution function. -/
noncomputable def quadrant (ρ μ ν : ℝ) : ℝ :=
  ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
    {p : ℝ × ℝ | cdf (gaussianReal 0 1) p.1 ≤ μ ∧
      cdf (gaussianReal 0 1) (ρ * p.1 + √(1 - ρ ^ 2) * p.2) ≤ ν}

/-- The standard Gaussian distribution function `1/2 + ∫₀ˣ φ` of `SoS.Gaussian.Borell` is
Mathlib's. -/
theorem cdf_eq (x : ℝ) : Borell.cdf x = cdf (gaussianReal 0 1) x := by
  rw [cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ gaussianPDFReal_nonneg _ _ _),
    Borell.cdf_eq_integral]
  rfl

open Set Filter Topology

open Borell hiding cdf

/-- The standard Gaussian distribution function `SoS.Gaussian.Borell.cdf`. -/
local notation "Φ" => Borell.cdf

/-! ### The standard Gaussian density -/

/-- The standard Gaussian density is at most `1`. -/
private lemma density_le_one (x : ℝ) : density x ≤ 1 := by
  have h1 : 1 ≤ √(2 * Real.pi * ((1 : NNReal) : ℝ)) := by
    rw [NNReal.coe_one, mul_one, Real.one_le_sqrt]
    linarith [Real.two_le_pi]
  have h2 : -(x - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  rw [density, gaussianPDFReal]
  calc _ ≤ 1 * 1 := mul_le_mul (inv_le_one_of_one_le₀ h1) (Real.exp_le_one_iff.mpr h2)
        (Real.exp_pos _).le zero_le_one
    _ = 1 := one_mul 1

/-- The standard Gaussian density tends to `0` at `-∞`. -/
private lemma tendsto_density_atBot : Tendsto density atBot (𝓝 0) := by
  have h : Tendsto (fun x : ℝ ↦ -((-x) ^ 2 / 2)) atBot atBot :=
    tendsto_neg_atTop_atBot.comp
      (((tendsto_pow_atTop two_ne_zero).comp tendsto_neg_atBot_atTop).atTop_div_const two_pos)
  have h' := (Real.tendsto_exp_atBot.comp h).const_mul (√(2 * Real.pi))⁻¹
  rw [mul_zero] at h'
  refine h'.congr fun x ↦ ?_
  simp [density, gaussianPDFReal, neg_div]

/-- `x ↦ |x| φ(x)` is integrable. -/
private lemma integrable_abs_mul_density : Integrable fun x ↦ |x| * density x := by
  have h := ((integrable_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).const_mul
    (√(2 * Real.pi))⁻¹).norm
  refine h.congr (ae_of_all _ fun x ↦ ?_)
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), density, gaussianPDFReal,
    NNReal.coe_one, mul_one]
  ring_nf

/-- The conditional argument `(w - t x)/σ(t)` is continuous in `x`. -/
private lemma continuous_conditionalArg (t w : ℝ) : Continuous fun x ↦ conditionalArg t x w := by
  unfold conditionalArg
  fun_prop

/-! ### Conditioning on the first coordinate -/

/-- For `0 < μ < 1`, `Φ(a) ≤ μ` if and only if `a ≤ Φ⁻¹(μ)`. -/
private lemma cdf_le_iff {μ : ℝ} (hμ : μ ∈ Ioo 0 1) (a : ℝ) :
    cdf (gaussianReal 0 1) a ≤ μ ↔ a ≤ quantile μ := by
  calc cdf (gaussianReal 0 1) a ≤ μ ↔ Φ a ≤ Φ (quantile μ) := by rw [cdf_quantile hμ, cdf_eq]
    _ ↔ a ≤ quantile μ := cdf_strictMono.le_iff_le

/-- For `-1 < ρ < 1`, `ρ x + σ y ≤ w` if and only if `y ≤ (w - ρ x)/σ`. -/
private lemma add_le_iff_le_conditionalArg {ρ : ℝ} (hρ : ρ ∈ Ioo (-1) 1) (x y w : ℝ) :
    ρ * x + √(1 - ρ ^ 2) * y ≤ w ↔ y ≤ conditionalArg ρ x w := by
  have hσ : 0 < √(1 - ρ ^ 2) := sigma_pos hρ
  rw [conditionalArg, sigma, le_div_iff₀ hσ, mul_comm y]
  constructor <;> intro h <;> linarith

/-- The section of `{x ≤ z, y ≤ g(x)}` at `x` has Gaussian measure `1_{x ≤ z} Φ(g(x))`. -/
private lemma gaussianReal_preimage_mk (g : ℝ → ℝ) (z x : ℝ) :
    gaussianReal 0 1 (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 ≤ z ∧ p.2 ≤ g p.1}) =
      (Iic z).indicator (fun x ↦ ENNReal.ofReal (Φ (g x))) x := by
  by_cases hx : x ≤ z
  · rw [indicator_of_mem (show x ∈ Iic z from hx), cdf_eq, ofReal_cdf]
    congr 1
    ext y
    simp [hx]
  · rw [indicator_of_notMem (show x ∉ Iic z from hx)]
    convert measure_empty (μ := gaussianReal 0 1)
    ext y
    simp [hx]

/-- Tonelli: the Gaussian measure of `{x ≤ z, y ≤ g(x)}` is `∫_{x ≤ z} φ(x) Φ(g(x)) dx`. -/
private lemma measureReal_prod_eq_setIntegral {g : ℝ → ℝ} (hg : Measurable g) (z : ℝ) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).real {p : ℝ × ℝ | p.1 ≤ z ∧ p.2 ≤ g p.1} =
      ∫ x in Iic z, density x * Φ (g x) := by
  have hS : MeasurableSet {p : ℝ × ℝ | p.1 ≤ z ∧ p.2 ≤ g p.1} :=
    (measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le measurable_snd (hg.comp measurable_fst))
  have hint := (integrable_density_mul_cdf hg.aemeasurable).integrableOn (s := Iic z)
  have hnn : 0 ≤ᵐ[volume.restrict (Iic z)] fun x ↦ density x * Φ (g x) :=
    ae_of_all _ fun x ↦ mul_nonneg (density_nonneg x) (cdf_mem_Ioo _).1.le
  have hmul (x : ℝ) : (gaussianPDF 0 1 * fun x ↦ ENNReal.ofReal (Φ (g x))) x =
      ENNReal.ofReal (density x * Φ (g x)) := by
    rw [Pi.mul_apply, gaussianPDF, ENNReal.ofReal_mul (density_nonneg x)]
    rfl
  rw [measureReal_def, Measure.prod_apply hS]
  simp only [gaussianReal_preimage_mk]
  rw [lintegral_indicator measurableSet_Iic, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    setLIntegral_withDensity_eq_setLIntegral_mul _ (g := fun x ↦ ENNReal.ofReal (Φ (g x)))
      (measurable_gaussianPDF 0 1) (cdf_continuous.measurable.comp hg).ennreal_ofReal
      measurableSet_Iic]
  simp only [hmul]
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]

/-- For `0 < μ, ν < 1`, `J_ρ(μ, ν) = ∫_{x ≤ Φ⁻¹(μ)} φ(x) Φ((Φ⁻¹(ν) - ρ x)/σ) dx`. -/
private lemma quadrant_eq_setIntegral {ρ μ ν : ℝ} (hρ : ρ ∈ Ioo (-1) 1) (hμ : μ ∈ Ioo 0 1)
    (hν : ν ∈ Ioo 0 1) :
    quadrant ρ μ ν = ∫ x in Iic (quantile μ), density x * Φ (conditionalArg ρ x (quantile ν)) := by
  have hset : {p : ℝ × ℝ | cdf (gaussianReal 0 1) p.1 ≤ μ ∧
      cdf (gaussianReal 0 1) (ρ * p.1 + √(1 - ρ ^ 2) * p.2) ≤ ν} =
      {p | p.1 ≤ quantile μ ∧ p.2 ≤ conditionalArg ρ p.1 (quantile ν)} := by
    ext p
    simp only [mem_ofPred_eq, cdf_le_iff hμ, cdf_le_iff hν, add_le_iff_le_conditionalArg hρ]
  rw [quadrant, hset]
  exact measureReal_prod_eq_setIntegral (continuous_conditionalArg ρ _).measurable _

/-! ### Differentiation in the correlation -/

/-- The derivative in `t` of `φ(x) Φ((w - t x)/σ(t))`. -/
private lemma hasDerivAt_density_mul_cdf {t : ℝ} (ht : t ∈ Ioo (-1) 1) (x w : ℝ) :
    HasDerivAt (fun r ↦ density x * Φ (conditionalArg r x w))
      (density x * density (conditionalArg t x w) * (t * w - x) / sigma t ^ 3) t := by
  convert (conditionalCDF_deriv_t ht x w).const_mul (density x) using 1
  ring

/-- The numerator of the derivative is bounded by `(|w| + |x|) φ(x)` for `|t| ≤ 1`. -/
private lemma norm_deriv_le {t : ℝ} (ht : |t| ≤ 1) (x w : ℝ) :
    ‖density x * density (conditionalArg t x w) * (t * w - x)‖ ≤ (|w| + |x|) * density x := by
  have h1 : |t * w| ≤ |w| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg w) ht
  have h2 : |t * w - x| ≤ |w| + |x| := by
    have := abs_le.mp h1
    exact abs_le.mpr ⟨by linarith [le_abs_self x], by linarith [neg_abs_le x]⟩
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (density_pos x), abs_of_pos (density_pos _)]
  calc density x * density (conditionalArg t x w) * |t * w - x|
      ≤ density x * 1 * (|w| + |x|) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (density_le_one _) (density_nonneg x)) h2
          (abs_nonneg _) (mul_nonneg (density_nonneg x) zero_le_one)
    _ = (|w| + |x|) * density x := by ring

/-- Differentiation under the integral sign of `t ↦ ∫_{x ≤ z} φ(x) Φ((w - t x)/σ(t)) dx`. -/
private lemma hasDerivAt_setIntegral_aux {ρ : ℝ} (hρ : ρ ∈ Ioo (-1) 1) (z w : ℝ) :
    IntegrableOn
        (fun x ↦ density x * density (conditionalArg ρ x w) * (ρ * w - x) / sigma ρ ^ 3)
        (Iic z) ∧
      HasDerivAt (fun t ↦ ∫ x in Iic z, density x * Φ (conditionalArg t x w))
        (∫ x in Iic z, density x * density (conditionalArg ρ x w) * (ρ * w - x) / sigma ρ ^ 3)
        ρ := by
  have hK (t : ℝ) (ht : t ∈ Icc ((ρ - 1) / 2) ((ρ + 1) / 2)) : t ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [ht.1, hρ.1], by linarith [ht.2, hρ.2]⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((sigma_continuous.pow 3).continuousOn.inv₀ fun t ht ↦ pow_ne_zero 3 (sigma_pos (hK t ht)).ne')
  have hb : Integrable (fun x ↦ (|w| + |x|) * density x * C) := by
    refine (((density_integrable.const_mul |w|).add integrable_abs_mul_density).mul_const C).congr
      (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.add_apply]
    ring
  have hcw := continuous_conditionalArg ρ w
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun x ↦ (|w| + |x|) * density x * C)
    (Icc_mem_nhds (by linarith [hρ.1]) (by linarith [hρ.2]))
    (Eventually.of_forall fun t ↦ (density_continuous.mul
      (cdf_continuous.comp (continuous_conditionalArg t w))).aestronglyMeasurable)
    (integrable_density_mul_cdf hcw.aemeasurable).integrableOn ?_ ?_ hb.integrableOn
    (ae_of_all _ fun x t ht ↦ hasDerivAt_density_mul_cdf (hK t ht) x w)
  · exact (((density_continuous.mul (density_continuous.comp hcw)).mul
      (continuous_const.sub continuous_id)).div_const _).aestronglyMeasurable
  · refine ae_of_all _ fun x t ht ↦ ?_
    rw [div_eq_mul_inv, norm_mul]
    exact mul_le_mul (norm_deriv_le (abs_le.mpr ⟨(hK t ht).1.le, (hK t ht).2.le⟩) x w) (hC t ht)
      (norm_nonneg _) (mul_nonneg (by positivity) (density_nonneg x))

/-- The bivariate density `φ_ρ(u, w)` tends to `0` as `u → -∞`. -/
private lemma tendsto_plackett_atBot {ρ : ℝ} (hρ : ρ ∈ Ioo (-1) 1) (w : ℝ) :
    Tendsto (fun u ↦ plackett ρ u w) atBot (𝓝 0) := by
  have h := tendsto_density_atBot.div_const (sigma ρ)
  rw [zero_div] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun u ↦ (plackett_pos hρ u w).le) fun u ↦ ?_
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (density_nonneg u) (density_le_one _))
    (sigma_pos hρ).le

/-- `∫_{x ≤ z} ∂_x φ_ρ(x, w) dx = φ_ρ(z, w)`. -/
private lemma setIntegral_deriv_eq_plackett {ρ : ℝ} (hρ : ρ ∈ Ioo (-1) 1) (z w : ℝ)
    (hint : IntegrableOn
      (fun x ↦ density x * density (conditionalArg ρ x w) * (ρ * w - x) / sigma ρ ^ 3) (Iic z)) :
    ∫ x in Iic z, density x * density (conditionalArg ρ x w) * (ρ * w - x) / sigma ρ ^ 3 =
      plackett ρ z w := by
  rw [integral_Iic_of_hasDerivAt_of_tendsto (f := fun u ↦ plackett ρ u w)
    (plackett_deriv_u ρ z w).continuousAt.continuousWithinAt
    (fun x _ ↦ plackett_deriv_u ρ x w) hint (tendsto_plackett_atBot hρ w), sub_zero]

/-- `∂_ρ ∫_{x ≤ z} φ(x) Φ((w - ρ x)/σ) dx = φ_ρ(z, w)`. -/
private lemma hasDerivAt_setIntegral {ρ : ℝ} (hρ : ρ ∈ Ioo (-1) 1) (z w : ℝ) :
    HasDerivAt (fun t ↦ ∫ x in Iic z, density x * Φ (conditionalArg t x w))
      (plackett ρ z w) ρ := by
  obtain ⟨hint, hd⟩ := hasDerivAt_setIntegral_aux hρ z w
  rwa [setIntegral_deriv_eq_plackett hρ z w hint] at hd

/-- At correlation `0`, `∫_{x ≤ z} φ(x) Φ(w) dx = Φ(z) Φ(w)`. -/
private lemma setIntegral_zero (z w : ℝ) :
    ∫ x in Iic z, density x * Φ (conditionalArg 0 x w) = Φ z * Φ w := by
  have h (x : ℝ) : conditionalArg 0 x w = w := by simp [conditionalArg, sigma]
  simp only [h]
  rw [integral_mul_const, ← cdf_eq_integral]

/-- `[0, ρ]` lies in `(-1, 1)` for `-1 < ρ < 1`. -/
private lemma uIcc_subset {ρ : ℝ} (hρ : ρ ∈ Ioo (-1) 1) : uIcc 0 ρ ⊆ Ioo (-1) 1 :=
  ordConnected_Ioo.uIcc_subset ⟨by norm_num, by norm_num⟩ hρ

/-- **Plackett's identity**: the Gaussian quadrant probability is Borell's function
`μ ν + ∫₀^ρ φ_r(Φ⁻¹(μ), Φ⁻¹(ν)) dr`. -/
theorem quadrant_eq_kernel {ρ μ ν : ℝ} (hρ : ρ ∈ Set.Ioo (-1) 1) (hμ : μ ∈ Set.Ioo 0 1)
    (hν : ν ∈ Set.Ioo 0 1) : quadrant ρ μ ν = kernel ρ μ ν := by
  have hcont : ContinuousOn (fun r ↦ plackett r (quantile μ) (quantile ν)) (uIcc 0 ρ) := by
    refine plackett_continuousOn.comp (f := fun r : ℝ ↦ (r, quantile μ, quantile ν))
      (by fun_prop) fun r hr ↦ ?_
    exact (show r ∈ Ioo (-1 : ℝ) 1 from uIcc_subset hρ hr)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr ↦ hasDerivAt_setIntegral (uIcc_subset hρ hr) (quantile μ) (quantile ν))
    hcont.intervalIntegrable
  rw [setIntegral_zero, cdf_quantile hμ, cdf_quantile hν] at h
  rw [quadrant_eq_setIntegral hρ hμ hν, kernel]
  linarith

/-- For `-1 < t < 1` and `0 < x, y < 1`, Borell's function is
`J_t(x, y) = ∫_{s ≤ Φ⁻¹(x)} φ(s) Φ((Φ⁻¹(y) - t s)/σ) ds`, by Plackett's identity. -/
theorem kernel_eq_setIntegral {t x y : ℝ} (ht : t ∈ Set.Ioo (-1) 1) (hx : x ∈ Set.Ioo 0 1)
    (hy : y ∈ Set.Ioo 0 1) :
    kernel t x y = ∫ s in Iic (quantile x), density s * Φ (conditionalArg t s (quantile y)) := by
  rw [← quadrant_eq_kernel ht hx hy, quadrant_eq_setIntegral ht hx hy]

/-! ### Consequences -/

/-- The quadrant probability is monotone in `μ` and `ν`. -/
private lemma quadrant_mono {ρ μ μ' ν ν' : ℝ} (hμ : μ ≤ μ') (hν : ν ≤ ν') :
    quadrant ρ μ ν ≤ quadrant ρ μ' ν' :=
  measureReal_mono fun _ hp ↦ ⟨hp.1.trans hμ, hp.2.trans hν⟩

/-- If `a x ≤ y` for all `0 < a < 1`, then `x ≤ y`. -/
private lemma le_of_forall_mul_le {x y : ℝ} (h : ∀ a ∈ Ioo (0 : ℝ) 1, a * x ≤ y) : x ≤ y := by
  have hc : Continuous fun a : ℝ ↦ a * x := by fun_prop
  have ht : Tendsto (fun a : ℝ ↦ a * x) (𝓝[<] 1) (𝓝 x) :=
    tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto' 1 x (one_mul x))
  exact le_of_tendsto ht (Filter.mem_of_superset (Ioo_mem_nhdsLT one_pos) fun a ha ↦ h a ha)

/-- For nonnegative correlation, `J_ρ(μ, ν) ≥ μ ν` on `[0, 1]²`. -/
theorem mul_le_quadrant {ρ μ ν : ℝ} (hρ : ρ ∈ Set.Ico 0 1) (hμ : μ ∈ Set.Icc 0 1)
    (hν : ν ∈ Set.Icc 0 1) : μ * ν ≤ quadrant ρ μ ν := by
  rcases hμ.1.eq_or_lt with rfl | hμ0
  · rw [zero_mul]
    exact measureReal_nonneg
  rcases hν.1.eq_or_lt with rfl | hν0
  · rw [mul_zero]
    exact measureReal_nonneg
  have hin (μ' : ℝ) (hμ' : μ' ∈ Ioo 0 1) (ν' : ℝ) (hν' : ν' ∈ Ioo 0 1) :
      μ' * ν' ≤ quadrant ρ μ' ν' := by
    rw [quadrant_eq_kernel ⟨by linarith [hρ.1], hρ.2⟩ hμ' hν']
    exact kernel_ge_product hρ.1 _ _
  have h1 (μ' : ℝ) (hμ' : μ' ∈ Ioo 0 1) : μ' * ν ≤ quadrant ρ μ' ν :=
    le_of_forall_mul_le fun a ha ↦ calc
      a * (μ' * ν) = μ' * (a * ν) := by ring
      _ ≤ quadrant ρ μ' (a * ν) :=
        hin μ' hμ' _ ⟨mul_pos ha.1 hν0, (mul_lt_of_lt_one_left hν0 ha.2).trans_le hν.2⟩
      _ ≤ quadrant ρ μ' ν := quadrant_mono le_rfl (mul_lt_of_lt_one_left hν0 ha.2).le
  exact le_of_forall_mul_le fun a ha ↦ calc
    a * (μ * ν) = (a * μ) * ν := by ring
    _ ≤ quadrant ρ (a * μ) ν :=
      h1 _ ⟨mul_pos ha.1 hμ0, (mul_lt_of_lt_one_left hμ0 ha.2).trans_le hμ.2⟩
    _ ≤ quadrant ρ μ ν := quadrant_mono (mul_lt_of_lt_one_left hμ0 ha.2).le le_rfl

/-- **Sheppard's formula** `J_ρ(1/2, 1/2) = 1/4 + arcsin ρ/(2π)`. -/
theorem quadrant_half {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1) 1) :
    quadrant ρ (1 / 2) (1 / 2) = 1 / 4 + Real.arcsin ρ / (2 * Real.pi) := by
  have hh : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  rw [quadrant_eq_kernel hρ hh hh, kernel_half hρ]

end Gaussian

end SoS
