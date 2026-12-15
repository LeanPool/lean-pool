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

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Signs of Gaussian vectors

Let `X` be a centered Gaussian vector in `ℝ^ι` with covariance `S` (`multivariateGaussian 0 S`),
and `sgn t = 1` for `t ≥ 0`, `-1` for `t < 0` (`SoS.pmSign`). For coordinates with `Sᵢᵢ = 1`:

* `E[sgn Xᵢ · Xⱼ] = √(2/π) Sᵢⱼ` (`ProbabilityTheory.integral_pmSign_mul_multivariateGaussian`).
* **Sheppard's formula** `E[sgn Xᵢ · sgn Xⱼ] = (2/π) arcsin Sᵢⱼ`
  (`ProbabilityTheory.integral_pmSign_mul_pmSign_multivariateGaussian`), when also `Sⱼⱼ = 1`.

These are the expectations of Gaussian hyperplane rounding. Also: the coordinates of a Gaussian
vector with mean `μ` have means `μᵢ` and second moments `E[Xᵢ Xⱼ] = Sᵢⱼ + μᵢ μⱼ`
(`ProbabilityTheory.integral_eval_multivariateGaussian`,
`ProbabilityTheory.integral_eval_mul_eval_multivariateGaussian`).

**Proof.** With `ρ = Sᵢⱼ`, the pair `(Xᵢ, Xⱼ - ρ Xᵢ)` is Gaussian and uncorrelated, hence
independent, so `(Xᵢ, Xⱼ)` has the law of `(G₁, ρ G₁ + σ G₂)` for independent standard Gaussians
`G₁, G₂` and `σ = √(Sⱼⱼ - ρ²)`. Then `E[sgn G₁ (ρ G₁ + σ G₂)] = ρ E|G₁| + σ E[sgn G₁] E[G₂]
= √(2/π) ρ`. For Sheppard's formula, `σ = √(1 - ρ²)`, and with `θ = arccos ρ`,
`ρ G₁ + σ G₂ = r cos(t - θ)` in polar coordinates `G = (r cos t, r sin t)`; the angle `t` is
uniform on `(-π, π)`, and `sgn(cos t) sgn(cos(t - θ))` averages to `(2π - 4θ) / 2π
= (2/π) arcsin ρ` over a period.
-/

@[expose] public section

open MeasureTheory Real

namespace SoS

/-- The sign `1` for `t ≥ 0` and `-1` for `t < 0`, with values in `{±1}`. -/
noncomputable def pmSign (t : ℝ) : ℝ := if 0 ≤ t then 1 else -1

/-- `sgn t = 1` for `t ≥ 0`. -/
theorem pmSign_of_nonneg {t : ℝ} (ht : 0 ≤ t) : pmSign t = 1 :=
  ite_eq_left_iff.2 fun h ↦ (h ht).elim

/-- `sgn t = -1` for `t < 0`. -/
theorem pmSign_of_neg {t : ℝ} (ht : t < 0) : pmSign t = -1 :=
  ite_eq_right_iff.2 fun h ↦ (ht.not_ge h).elim

private theorem pmSign_mul_self (t : ℝ) : pmSign t * t = |t| := by
  rcases le_or_gt 0 t with ht | ht
  · simp [pmSign_of_nonneg ht, abs_of_nonneg ht]
  · simp [pmSign_of_neg ht, abs_of_neg ht]

private theorem pmSign_mul_of_pos {r : ℝ} (hr : 0 < r) (t : ℝ) : pmSign (r * t) = pmSign t := by
  simp only [pmSign, mul_nonneg_iff_of_pos_left hr]

/-- `|sgn t| = 1`. -/
theorem abs_pmSign (t : ℝ) : |pmSign t| = 1 := by
  unfold pmSign
  split_ifs <;> simp

theorem measurable_pmSign : Measurable pmSign :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

theorem norm_pmSign (t : ℝ) : ‖pmSign t‖ = 1 := by
  rw [Real.norm_eq_abs, abs_pmSign]

end SoS

open SoS Set

namespace Real

/-! ### The angular integral -/

private theorem intervalIntegral_eq_mul_of_forall_mem_Ioo {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Ioo a b, f t = c) : ∫ t in a..b, f t = (b - a) * c := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo h]
  simp [hab]

private theorem intervalIntegrable_pmSign_cos_mul (θ a b : ℝ) :
    IntervalIntegrable (fun t ↦ pmSign (cos t) * pmSign (cos (t - θ))) volume a b := by
  have hm : Measurable fun t ↦ pmSign (cos t) * pmSign (cos (t - θ)) :=
    (measurable_pmSign.comp (by fun_prop)).mul (measurable_pmSign.comp (by fun_prop))
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ ?_)
  simp [abs_pmSign]

/-- `∫_{-π}^{π} sgn(cos t) sgn(cos(t - θ)) dt = 2π - 4θ` for `θ ∈ [0, π]`: over the period
`[-π/2, 3π/2]`, the two signs differ exactly on `(-π/2, θ - π/2)` and `(π/2, θ + π/2)`. -/
private theorem integral_pmSign_cos_mul_pmSign_cos_sub {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    ∫ t in Ioo (-π) π, pmSign (cos t) * pmSign (cos (t - θ)) = 2 * π - 4 * θ := by
  let g := fun t ↦ pmSign (cos t) * pmSign (cos (t - θ))
  have hper : Function.Periodic g (2 * π) := fun t ↦ by
    simp only [g, cos_periodic t, show t + 2 * π - θ = t - θ + 2 * π by ring, cos_periodic (t - θ)]
  have hI := intervalIntegrable_pmSign_cos_mul θ
  have h1 : ∫ t in (-(π / 2))..(θ - π / 2), g t = (θ - π / 2 - -(π / 2)) * -1 := by
    refine intervalIntegral_eq_mul_of_forall_mem_Ioo (by linarith) fun t ht ↦ ?_
    have hc : 0 < cos t := cos_pos_of_mem_Ioo ⟨ht.1, by linarith [ht.2]⟩
    have hc' : cos (t - θ) < 0 := by
      rw [← cos_neg, neg_sub]
      exact cos_neg_of_pi_div_two_lt_of_lt (by linarith [ht.2]) (by linarith [ht.1])
    simp [g, pmSign_of_nonneg hc.le, pmSign_of_neg hc']
  have h2 : ∫ t in (θ - π / 2)..(π / 2), g t = (π / 2 - (θ - π / 2)) * 1 := by
    refine intervalIntegral_eq_mul_of_forall_mem_Ioo (by linarith) fun t ht ↦ ?_
    have hc : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [ht.1], ht.2⟩
    have hc' : 0 < cos (t - θ) := cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simp [g, pmSign_of_nonneg hc.le, pmSign_of_nonneg hc'.le]
  have h3 : ∫ t in (π / 2)..(θ + π / 2), g t = (θ + π / 2 - π / 2) * -1 := by
    refine intervalIntegral_eq_mul_of_forall_mem_Ioo (by linarith) fun t ht ↦ ?_
    have hc : cos t < 0 := cos_neg_of_pi_div_two_lt_of_lt ht.1 (by linarith [ht.2])
    have hc' : 0 < cos (t - θ) := cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simp [g, pmSign_of_neg hc, pmSign_of_nonneg hc'.le]
  have h4 : ∫ t in (θ + π / 2)..(-(π / 2) + 2 * π), g t =
      (-(π / 2) + 2 * π - (θ + π / 2)) * 1 := by
    refine intervalIntegral_eq_mul_of_forall_mem_Ioo (by linarith) fun t ht ↦ ?_
    have hc : cos t < 0 := cos_neg_of_pi_div_two_lt_of_lt (by linarith [ht.1]) (by linarith [ht.2])
    have hc' : cos (t - θ) < 0 :=
      cos_neg_of_pi_div_two_lt_of_lt (by linarith [ht.1]) (by linarith [ht.2])
    simp [g, pmSign_of_neg hc, pmSign_of_neg hc']
  have hshift := hper.intervalIntegral_add_eq (-π) (-(π / 2))
  rw [show -π + 2 * π = π by ring] at hshift
  change ∫ t in Ioo (-π) π, g t = _
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [pi_pos]),
    hshift, ← intervalIntegral.integral_add_adjacent_intervals (hI _ (θ - π / 2)) (hI _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (hI (θ - π / 2) (π / 2)) (hI _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (hI (π / 2) (θ + π / 2)) (hI _ _),
    h1, h2, h3, h4]
  ring

/-- The radial integral `∫_0^∞ r e^{-r²/2} dr = 1`. -/
private theorem integral_Ioi_mul_exp_neg_sq_div_two :
    ∫ r in Ioi (0 : ℝ), r * exp (-(r ^ 2 / 2)) = 1 := by
  have h := integral_mul_cexp_neg_mul_sq (b := 1 / 2) (by norm_num)
  norm_num at h
  rw [← Complex.ofReal_inj, ← integral_complex_ofReal]
  convert h using 3 with r
  push_cast
  ring_nf

end Real

namespace ProbabilityTheory

/-! ### The standard Gaussian measure on `ℝ²` in polar coordinates -/

private theorem gaussianPDFReal_mul_gaussianPDFReal_polar (r t : ℝ) :
    gaussianPDFReal 0 1 (r * cos t) * gaussianPDFReal 0 1 (r * sin t) =
      exp (-(r ^ 2 / 2)) / (2 * π) := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [mul_mul_mul_comm, ← mul_inv, mul_self_sqrt (by positivity), ← exp_add, inv_mul_eq_div]
  congr 2
  linear_combination (-(r ^ 2) / 2) * sin_sq_add_cos_sq t

/-- The integral against the standard Gaussian measure on `ℝ²` of a function that is constant on
each open ray from the origin, `F (r cos t, r sin t) = g t`, is the average of `g` on a period. -/
private theorem integral_prod_gaussianReal_of_forall_pos {F : ℝ × ℝ → ℝ} {g : ℝ → ℝ}
    (hF : ∀ r t, 0 < r → F (r * cos t, r * sin t) = g t) :
    ∫ p, F p ∂(gaussianReal 0 1).prod (gaussianReal 0 1) = (∫ t in Ioo (-π) π, g t) / (2 * π) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, prod_withDensity (measurable_gaussianPDF _ _)
    (measurable_gaussianPDF _ _), ← Measure.volume_eq_prod,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop) (Filter.Eventually.of_forall
      fun _ ↦ ENNReal.mul_lt_top gaussianPDF_lt_top gaussianPDF_lt_top),
    ← integral_comp_polarCoord_symm]
  have hpt : ∀ p ∈ polarCoord.target, p.1 • ((gaussianPDF 0 1 (polarCoord.symm p).1 *
      gaussianPDF 0 1 (polarCoord.symm p).2).toReal • F (polarCoord.symm p)) =
      (p.1 * exp (-(p.1 ^ 2 / 2))) * (g p.2 / (2 * π)) := by
    rintro ⟨r, t⟩ ⟨hr, -⟩
    simp only [polarCoord_symm_apply, gaussianPDF, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),
      gaussianPDFReal_mul_gaussianPDFReal_polar, hF r t hr]
    ring
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hpt, polarCoord_target,
    Measure.volume_eq_prod, setIntegral_prod_mul (fun r ↦ r * exp (-(r ^ 2 / 2)))
      (fun t ↦ g t / (2 * π)), integral_Ioi_mul_exp_neg_sq_div_two, one_mul, integral_div]

/-- Sheppard's formula for `(G₁, ρ G₁ + √(1 - ρ²) G₂)`, with `G₁, G₂` independent standard
Gaussians. -/
private theorem integral_pmSign_mul_pmSign_prod_gaussianReal {ρ : ℝ} (h1 : -1 ≤ ρ) (h2 : ρ ≤ 1) :
    ∫ p, pmSign p.1 * pmSign (ρ * p.1 + √(1 - ρ ^ 2) * p.2)
      ∂(gaussianReal 0 1).prod (gaussianReal 0 1) = 2 / π * arcsin ρ := by
  rw [integral_prod_gaussianReal_of_forall_pos
    (g := fun t ↦ pmSign (cos t) * pmSign (cos (t - arccos ρ))) fun r t hr ↦ ?_,
    integral_pmSign_cos_mul_pmSign_cos_sub (arccos_nonneg ρ) (arccos_le_pi ρ),
    arcsin_eq_pi_div_two_sub_arccos]
  · field_simp
    ring
  · rw [pmSign_mul_of_pos hr, cos_sub, cos_arccos h1 h2, sin_arccos,
      show ρ * (r * cos t) + √(1 - ρ ^ 2) * (r * sin t) =
        r * (cos t * ρ + sin t * √(1 - ρ ^ 2)) by ring, pmSign_mul_of_pos hr]

/-! ### Two coordinates of a Gaussian vector -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coordinates of a Gaussian vector have finite moments of every order. -/
theorem memLp_eval_multivariateGaussian (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (i : ι)
    {p : ENNReal} (hp : p ≠ ⊤) :
    MemLp (fun x : EuclideanSpace ℝ ι ↦ x i) p (multivariateGaussian μ S) :=
  IsGaussian.memLp_dual _ (EuclideanSpace.proj i) p hp

/-- The means `E[Xᵢ] = μᵢ` of a Gaussian vector with mean `μ`. -/
theorem integral_eval_multivariateGaussian (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (i : ι) :
    ∫ x, x i ∂(multivariateGaussian μ S) = μ i := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
    (IsGaussian.integrable_id (μ := multivariateGaussian μ S))
  simpa using h

/-- The second moments `E[Xᵢ Xⱼ] = Sᵢⱼ + μᵢ μⱼ` of a Gaussian vector with mean `μ` and covariance
`S`. -/
theorem integral_eval_mul_eval_multivariateGaussian (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (i j : ι) :
    ∫ x, x i * x j ∂(multivariateGaussian μ S) = S i j + μ i * μ j := by
  have h := covariance_eq_sub (memLp_eval_multivariateGaussian μ S i ENNReal.ofNat_ne_top)
    (memLp_eval_multivariateGaussian μ S j ENNReal.ofNat_ne_top)
  rw [covariance_eval_multivariateGaussian hS, integral_eval_multivariateGaussian μ S,
    integral_eval_multivariateGaussian μ S] at h
  simp only [Pi.mul_apply] at h
  linarith

private theorem hasGaussianLaw_eval_prod_sub (S : Matrix ι ι ℝ) (i j : ι) (c : ℝ) :
    HasGaussianLaw (fun x : EuclideanSpace ℝ ι ↦ (x i, x j - c * x i))
      (multivariateGaussian 0 S) := by
  convert (IsGaussian.hasGaussianLaw_id (μ := multivariateGaussian 0 S)).map_fun
    ((EuclideanSpace.proj (𝕜 := ℝ) i).prod
      (EuclideanSpace.proj j - c • EuclideanSpace.proj i)) using 1
  ext x <;> simp

private theorem covariance_eval_sub {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι) (c : ℝ) :
    cov[fun x ↦ x i, fun x ↦ x j - c * x i; multivariateGaussian 0 S] = S i j - c * S i i := by
  have hi := memLp_eval_multivariateGaussian 0 S i (p := 2) ENNReal.ofNat_ne_top
  rw [covariance_fun_sub_right hi (memLp_eval_multivariateGaussian 0 S j ENNReal.ofNat_ne_top)
    (hi.const_mul c), covariance_const_mul_right, covariance_eval_multivariateGaussian hS,
    covariance_eval_multivariateGaussian hS]

private theorem variance_eval_sub {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι) (c : ℝ) :
    Var[fun x ↦ x j - c * x i; multivariateGaussian 0 S] =
      S j j - 2 * c * S i j + c ^ 2 * S i i := by
  rw [variance_fun_sub (memLp_eval_multivariateGaussian 0 S j ENNReal.ofNat_ne_top)
    ((memLp_eval_multivariateGaussian 0 S i ENNReal.ofNat_ne_top).const_mul c),
    covariance_const_mul_right, covariance_comm, covariance_eval_multivariateGaussian hS,
    variance_const_mul, variance_eval_multivariateGaussian hS,
    variance_eval_multivariateGaussian hS]
  ring

/-- For `Sᵢᵢ = 1`, `(Xᵢ, Xⱼ)` has the law of `(G₁, Sᵢⱼ G₁ + √(Sⱼⱼ - Sᵢⱼ²) G₂)` for independent
standard Gaussians `G₁, G₂`: `Xⱼ - Sᵢⱼ Xᵢ` is uncorrelated with, hence independent of, `Xᵢ`. -/
private theorem map_eval_prod_multivariateGaussian {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {i : ι} (hi : S i i = 1) (j : ι) :
    (multivariateGaussian 0 S).map (fun x ↦ (x i, x j)) =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun p ↦ (p.1, S i j * p.1 + √(S j j - S i j ^ 2) * p.2)) := by
  set μ := multivariateGaussian 0 S
  set ρ := S i j
  have hvar : Var[fun x ↦ x j - ρ * x i; μ] = S j j - ρ ^ 2 := by
    rw [variance_eval_sub hS, hi]; ring
  have hind : IndepFun (fun x : EuclideanSpace ℝ ι ↦ x i) (fun x ↦ x j - ρ * x i) μ :=
    (hasGaussianLaw_eval_prod_sub S i j ρ).indepFun_of_covariance_eq_zero
      (by rw [covariance_eval_sub hS, hi, mul_one, sub_self])
  have h1 : μ.map (fun x ↦ x i) = gaussianReal 0 1 := by
    rw [(measurePreserving_eval_multivariateGaussian hS).map_eq]; simp [hi]
  have h2 : μ.map (fun x ↦ x j - ρ * x i) = (gaussianReal 0 1).map (√(S j j - ρ ^ 2) * ·) := by
    rw [(hasGaussianLaw_eval_prod_sub S i j ρ).snd.map_eq_gaussianReal, gaussianReal_map_const_mul,
      hvar]
    have hnn : 0 ≤ S j j - ρ ^ 2 := hvar ▸ variance_nonneg _ _
    congr 1
    · rw [integral_sub
        ((memLp_eval_multivariateGaussian 0 S j ENNReal.ofNat_ne_top).integrable one_le_two)
        (((memLp_eval_multivariateGaussian 0 S i ENNReal.ofNat_ne_top).integrable
          one_le_two).const_mul ρ),
        integral_const_mul, integral_eval_multivariateGaussian 0 S,
        integral_eval_multivariateGaussian 0 S]
      simp
    · ext
      simp [sq_sqrt hnn, hnn]
  have h3 := Measure.map_prod_map (gaussianReal 0 1) (gaussianReal 0 1) measurable_id
    (measurable_const_mul √(S j j - ρ ^ 2))
  rw [Measure.map_id] at h3
  calc μ.map (fun x ↦ (x i, x j))
      = (μ.map (fun x ↦ (x i, x j - ρ * x i))).map (fun q ↦ (q.1, ρ * q.1 + q.2)) := by
        rw [Measure.map_map (by fun_prop) (by fun_prop)]
        congr with x <;> simp
    _ = _ := by
        rw [(indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).1 hind, h1, h2, h3,
          Measure.map_map (by fun_prop) (by fun_prop)]
        rfl

/-- `E[sgn Xᵢ · Xⱼ] = √(2/π) Sᵢⱼ` for a centered Gaussian vector `X` with covariance `S` and
`Sᵢᵢ = 1`. -/
theorem integral_pmSign_mul_multivariateGaussian {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {i : ι}
    (hi : S i i = 1) (j : ι) :
    ∫ x, SoS.pmSign (x i) * x j ∂(multivariateGaussian 0 S) = √(2 / π) * S i j := by
  set ρ := S i j
  set σ := √(S j j - ρ ^ 2)
  have hm : Measurable fun p : ℝ × ℝ ↦ pmSign p.1 * p.2 :=
    (measurable_pmSign.comp measurable_fst).mul measurable_snd
  have h := integral_map (μ := multivariateGaussian 0 S) (φ := fun x ↦ (x i, x j))
    (f := fun p ↦ pmSign p.1 * p.2) (by fun_prop) hm.aestronglyMeasurable
  rw [map_eval_prod_multivariateGaussian hS hi, integral_map (by fun_prop)
    hm.aestronglyMeasurable] at h
  have hG : Integrable (fun t : ℝ ↦ t) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' 1 ENNReal.one_ne_top).integrable le_rfl
  have hsgn : Integrable pmSign (gaussianReal 0 1) :=
    Integrable.of_bound measurable_pmSign.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun t ↦ (abs_pmSign t).le)
  have hpt : ∀ p : ℝ × ℝ, pmSign p.1 * (ρ * p.1 + σ * p.2) =
      ρ * |p.1| + σ * (pmSign p.1 * p.2) := fun p ↦ by
    rw [← pmSign_mul_self]; ring
  rw [← h, integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_add ((hG.abs.comp_fst _).const_mul ρ) ((hsgn.mul_prod hG).const_mul σ),
    integral_const_mul, integral_const_mul, integral_fun_fst (fun t ↦ |t|),
    integral_prod_mul pmSign (fun t ↦ t), TauCeti.Probability.integral_abs_gaussianReal,
    integral_id_gaussianReal]
  simp [mul_comm]

/-- **Sheppard's formula** `E[sgn Xᵢ · sgn Xⱼ] = (2/π) arcsin Sᵢⱼ` for a centered Gaussian vector
`X` with covariance `S` and `Sᵢᵢ = Sⱼⱼ = 1`. -/
theorem integral_pmSign_mul_pmSign_multivariateGaussian {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {i j : ι} (hi : S i i = 1) (hj : S j j = 1) :
    ∫ x, SoS.pmSign (x i) * SoS.pmSign (x j) ∂(multivariateGaussian 0 S) =
      2 / π * arcsin (S i j) := by
  have hρ : |S i j| ≤ 1 := by
    have h := variance_nonneg (fun x ↦ x j - S i j * x i) (multivariateGaussian 0 S)
    rw [variance_eval_sub hS, hi, hj] at h
    exact (sq_le_one_iff_abs_le_one _).1 (by nlinarith)
  have hm : Measurable fun p : ℝ × ℝ ↦ pmSign p.1 * pmSign p.2 :=
    (measurable_pmSign.comp measurable_fst).mul (measurable_pmSign.comp measurable_snd)
  have h := integral_map (μ := multivariateGaussian 0 S) (φ := fun x ↦ (x i, x j))
    (f := fun p ↦ pmSign p.1 * pmSign p.2) (by fun_prop) hm.aestronglyMeasurable
  rw [map_eval_prod_multivariateGaussian hS hi, integral_map (by fun_prop)
    hm.aestronglyMeasurable, hj] at h
  rw [← h]
  exact integral_pmSign_mul_pmSign_prod_gaussianReal (abs_le.1 hρ).1 (abs_le.1 hρ).2

end ProbabilityTheory
