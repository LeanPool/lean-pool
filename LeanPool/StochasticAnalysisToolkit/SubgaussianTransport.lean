/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Transport inequalities for sub-Gaussian test functions

The Donsker–Varadhan inequality `∫ f dμ - log ∫ e^f dρ ≤ KL(μ ‖ ρ)` (Tau Ceti's
`TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv`), applied to `t f` and optimised in
`t > 0`, turns a sub-Gaussian bound on the moment generating function of `f` under `ρ` into a
bound of the deviation `∫ f dμ - ∫ f dρ` by the relative entropy. This is the easy half of the
Bobkov–Götze characterisation of the transport inequality `W₁ ≤ √(2 c KL)`.

## Main results

* `Real.le_sqrt_of_forall_le_mul_add_div`: if `a ≤ t u + v / t` for every `t > 0`, then
  `a ≤ √(4 u v)`.
* `InformationTheory.integral_sub_integral_le_sqrt_klDiv`: if `f - ∫ f dρ` is sub-Gaussian with
  variance proxy `c` under `ρ`, then `∫ f dμ - ∫ f dρ ≤ √(2 c KL(μ ‖ ρ))` for every probability
  measure `μ` of finite relative entropy against which `f` is integrable.
* `InformationTheory.abs_integral_sub_integral_le_of_mem_Icc`: for `f` with values in `[a, b]`,
  `|∫ f dμ - ∫ f dρ| ≤ (b - a) √(KL(μ ‖ ρ) / 2)`, through Hoeffding's lemma.

## References

* S. G. Bobkov and F. Götze, *Exponential integrability and transportation cost related to
  logarithmic Sobolev inequalities*, J. Funct. Anal. 163 (1999), 1–28,
  doi:10.1006/jfan.1998.3326.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

/-- If `a ≤ t u + v / t` for every `t > 0`, with `u ≥ 0`, then `a ≤ √(4 u v)`. -/
theorem Real.le_sqrt_of_forall_le_mul_add_div {a u v : ℝ} (hu : 0 ≤ u)
    (h : ∀ t : ℝ, 0 < t → a ≤ t * u + v / t) : a ≤ √(4 * u * v) := by
  have h' : ∀ t : ℝ, 0 < t → a * t ≤ t ^ 2 * u + v := fun t ht => by
    have h1 := mul_le_mul_of_nonneg_right (h t ht) ht.le
    have h2 : v / t * t = v := div_mul_cancel₀ v ht.ne'
    nlinarith
  by_cases ha : a ≤ 0
  · exact ha.trans (Real.sqrt_nonneg _)
  rw [not_le] at ha
  rcases hu.eq_or_lt with rfl | hu'
  · have hv : 0 < v + 1 := by have := h' 1 one_pos; nlinarith
    have h1 := h' ((v + 1) / a) (div_pos hv ha)
    have h2 : a * ((v + 1) / a) = v + 1 := mul_div_cancel₀ (v + 1) ha.ne'
    nlinarith
  · refine (le_abs_self a).trans (Real.abs_le_sqrt ?_)
    have ht : 0 < a / (2 * u) := by positivity
    have h1 := h' (a / (2 * u)) ht
    have h2 : a = 2 * u * (a / (2 * u)) := by field_simp
    set t := a / (2 * u)
    have h3 : u * t ^ 2 ≤ v := by nlinarith
    rw [h2]
    nlinarith [mul_le_mul_of_nonneg_left h3 hu'.le]

namespace InformationTheory

variable {α : Type*} {mα : MeasurableSpace α} {μ ρ : Measure α}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]

/-- **Transport inequality for sub-Gaussian test functions**: if `f - ∫ f dρ` is sub-Gaussian
with variance proxy `c` under `ρ`, then `∫ f dμ - ∫ f dρ ≤ √(2 c KL(μ ‖ ρ))`. -/
theorem integral_sub_integral_le_sqrt_klDiv {f : α → ℝ} {c : ℝ≥0} (hfμ : Integrable f μ)
    (hf : HasSubgaussianMGF (fun x ↦ f x - ∫ y, f y ∂ρ) c ρ) (hKL : klDiv μ ρ ≠ ∞) :
    ∫ x, f x ∂μ - ∫ x, f x ∂ρ ≤ √(2 * c * (klDiv μ ρ).toReal) := by
  set m := ∫ x, f x ∂ρ
  set K := (klDiv μ ρ).toReal
  have key : ∀ t : ℝ, 0 < t → ∫ x, f x ∂μ - m ≤ t * (c / 2) + K / t := by
    intro t ht
    have hint : Integrable (fun x ↦ t * (f x - m)) μ := (hfμ.sub (integrable_const m)).const_mul t
    have hDV := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hint (hf.integrable_exp_mul t)
    rw [← ENNReal.ofReal_toReal hKL] at hDV
    have hDV' := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 hDV
    have hmgf : log (∫ x, exp (t * (f x - m)) ∂ρ) ≤ c * t ^ 2 / 2 := by
      have h := hf.mgf_le t
      rw [mgf] at h
      have hpos : 0 < ∫ x, exp (t * (f x - m)) ∂ρ :=
        integral_exp_pos (hf.integrable_exp_mul t)
      calc log (∫ x, exp (t * (f x - m)) ∂ρ) ≤ log (exp (c * t ^ 2 / 2)) :=
            log_le_log hpos h
        _ = c * t ^ 2 / 2 := log_exp _
    rw [integral_const_mul, integral_sub hfμ (integrable_const m), integral_const,
      probReal_univ, one_smul] at hDV'
    have h2 : t * (∫ x, f x ∂μ - m) ≤ t * (t * (c / 2) + K / t) := by
      rw [mul_add, mul_div_cancel₀ _ ht.ne']
      nlinarith
    exact le_of_mul_le_mul_left h2 ht
  have := Real.le_sqrt_of_forall_le_mul_add_div (by positivity) key
  calc ∫ x, f x ∂μ - m ≤ √(4 * (c / 2) * K) := this
    _ = √(2 * c * K) := by ring_nf

omit [IsProbabilityMeasure μ] in
/-- **Pinsker-type bound for bounded functions**: if `a ≤ f ≤ b`, then
`|∫ f dμ - ∫ f dρ| ≤ (b - a) √(KL(μ ‖ ρ) / 2)`. -/
theorem abs_integral_sub_integral_le_of_mem_Icc [IsProbabilityMeasure μ] {f : α → ℝ}
    (hf : Measurable f) {a b : ℝ} (hab : ∀ x, f x ∈ Set.Icc a b) (hKL : klDiv μ ρ ≠ ∞) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ρ| ≤ (b - a) * √((klDiv μ ρ).toReal / 2) := by
  have hle : a ≤ b := by
    have x : α := nonempty_of_isProbabilityMeasure ρ |>.some
    exact (hab x).1.trans (hab x).2
  have hc : ((‖b - a‖₊ / 2) ^ 2 : ℝ≥0) = ((b - a) / 2) ^ 2 := by
    simp [Real.norm_of_nonneg (sub_nonneg.2 hle)]
  have hval : √(2 * ((‖b - a‖₊ / 2) ^ 2 : ℝ≥0) * (klDiv μ ρ).toReal) =
      (b - a) * √((klDiv μ ρ).toReal / 2) := by
    rw [hc, show 2 * (((b - a) / 2) ^ 2) * (klDiv μ ρ).toReal =
        (b - a) ^ 2 * ((klDiv μ ρ).toReal / 2) by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (sub_nonneg.2 hle)]
  have hbdd : ∀ ν : Measure α, IsFiniteMeasure ν → Integrable f ν := fun ν _ =>
    Integrable.of_mem_Icc a b hf.aemeasurable (.of_forall hab)
  have h1 := integral_sub_integral_le_sqrt_klDiv (μ := μ) (hbdd μ inferInstance)
    (hasSubgaussianMGF_of_mem_Icc hf.aemeasurable (.of_forall hab)) hKL
  have hab' : ∀ x, -f x ∈ Set.Icc (-b) (-a) := fun x => ⟨neg_le_neg (hab x).2, neg_le_neg (hab x).1⟩
  have h2 := integral_sub_integral_le_sqrt_klDiv (μ := μ) (f := fun x => -f x)
    ((hbdd μ inferInstance).neg)
    (hasSubgaussianMGF_of_mem_Icc hf.neg.aemeasurable (.of_forall hab')) hKL
  rw [hval] at h1
  rw [show (-a - -b) = b - a by ring, hval, integral_neg, integral_neg] at h2
  exact abs_le.2 ⟨by linarith, h1⟩

end InformationTheory
