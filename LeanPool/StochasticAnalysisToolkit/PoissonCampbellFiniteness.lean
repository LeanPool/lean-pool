/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import TauCeti.Probability.PointProcess.Poisson.Construction
public import TauCeti.Analysis.SpecialFunctions.Exp.Negative
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Campbell's finiteness criterion for Poisson random measures, and bounds on `log φ`

Let `Λ` be a σ-finite measure and `ξ` sampled from the Poisson law `Po(Λ)` (Tau Ceti's
`Measure.poissonLaw`). For a measurable `f : X → [0, ∞)` with `∫ (1 - e^{-f}) dΛ < ∞`,
`∫ f dξ < ∞` for `Po(Λ)`-almost every `ξ` (`ae_lintegral_ne_top_poissonLaw`). The proof uses the
Laplace functional `E e^{-t ∫ f dξ} = exp (-∫ (1 - e^{-t f}) dΛ)` (Tau Ceti's
`laplaceFunctional_poissonLaw`) and lets `t ↓ 0`: the left side is at most `P(∫ f dξ < ∞)` and the
right side tends to `1` by dominated convergence.

The elementary bounds `1 - e^{-|log t|} ≤ |t - 1|`, `|1 - t| ≤ 5 (1 - √t)²` and
`1 ≤ 7 (1 - √t)²` off `{|log t| ≤ 1}`, and `|log t + 1 - t| ≤ 5 (1 - √t)²` on it, control the
terms of Leskelä's likelihood ratio by the Hellinger integrand `(1 - √φ)²`.

## Main results

* `ae_lintegral_ne_top_poissonLaw`: Campbell's finiteness criterion (one direction).
* `one_sub_expNeg_ofReal_abs_log_le`, `abs_one_sub_le_of_one_lt_abs_log`,
  `abs_log_add_one_sub_le_of_abs_log_le`: the elementary bounds.

## References

* J. F. C. Kingman, *Poisson Processes*, Oxford University Press (1993), Section 3.2
  (Campbell's theorem), doi:10.1093/oso/9780198536932.001.0001.
* L. Leskelä, *Information divergences and likelihood ratios of Poisson processes and point
  patterns*, IEEE Trans. Inf. Theory 70 (2024), 9084–9101, doi:10.1109/TIT.2024.3472448,
  arXiv:2404.00294 (inequalities (C.6)–(C.7)).
-/

@[expose] public section

open MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory.MarkedPointProcess

variable {X : Type*} [MeasurableSpace X]

/-- **Campbell's finiteness criterion**: if `f < ∞` satisfies `∫ (1 - e^{-f}) dΛ < ∞`, then
`∫ f dξ < ∞` for `Po(Λ)`-almost every `ξ`. -/
theorem ae_lintegral_ne_top_poissonLaw (Λ : Measure X) [SigmaFinite Λ] {f : X → ℝ≥0∞}
    (hf : Measurable f) (hft : ∀ x, f x ≠ ∞)
    (h : ∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) ∂Λ ≠ ∞) :
    ∀ᵐ ξ ∂Λ.poissonLaw, ∫⁻ x, f x ∂ξ ≠ ∞ := by
  set c : ℕ → ℝ≥0∞ := fun n => ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ with hc_def
  have hc : Tendsto c atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).2 ENNReal.tendsto_inv_nat_nhds_zero
  have hc1 (n : ℕ) : c n ≤ 1 := ENNReal.inv_le_one.2 (by simp)
  have hc0 (n : ℕ) : c n ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
  have hY : Measurable fun ξ => ∫⁻ x, f x ∂ξ :=
    Measure.measurable_lintegral hf
  have hS : MeasurableSet {ξ | ∫⁻ x, f x ∂ξ ≠ ∞} :=
    (hY (measurableSet_singleton ∞)).compl
  have hL (n : ℕ) : ∫⁻ ξ, (ENNReal.expNeg ((∫⁻ x, f x ∂ξ) * c n) : ℝ≥0∞) ∂Λ.poissonLaw =
      ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (f x * c n) : ℝ≥0∞) ∂Λ) := by
    have := laplaceFunctional_poissonLaw Λ (f := fun x => f x * c n) (hf.mul_const _)
    rw [laplaceFunctional_def] at this
    simp only [id_eq] at this
    simp_rw [lintegral_mul_const _ hf] at this
    exact this
  have hlim : Tendsto (fun n => ∫⁻ x, 1 - (ENNReal.expNeg (f x * c n) : ℝ≥0∞) ∂Λ) atTop
      (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence (f := fun _ => 0)
      (fun x => 1 - (ENNReal.expNeg (f x) : ℝ≥0∞)) (fun n => by fun_prop)
      (fun n => .of_forall fun x => ENNReal.monotone_one_sub_expNeg
        (mul_le_of_le_one_right' (hc1 n))) h (.of_forall fun x => ?_)
    · simpa only [lintegral_zero] using this
    have h1 : Tendsto (fun n => f x * c n) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hc (Or.inr (hft x))
    have h2 := ((ENNReal.continuous_coe.comp ENNReal.continuous_expNeg).tendsto 0).comp h1
    have h3 := ENNReal.Tendsto.sub tendsto_const_nhds h2 (Or.inl ENNReal.one_ne_top)
    simpa only [Function.comp_def, ENNReal.expNeg_zero, ENNReal.coe_one, tsub_self] using h3
  have hlim' : Tendsto (fun n => ∫⁻ ξ, (ENNReal.expNeg ((∫⁻ x, f x ∂ξ) * c n) : ℝ≥0∞) ∂Λ.poissonLaw)
      atTop (𝓝 1) := by
    simp_rw [hL]
    have := ((ENNReal.continuous_coe.comp ENNReal.continuous_expNeg).tendsto 0).comp hlim
    simpa only [Function.comp_def, ENNReal.expNeg_zero, ENNReal.coe_one] using this
  have hle (n : ℕ) : ∫⁻ ξ, (ENNReal.expNeg ((∫⁻ x, f x ∂ξ) * c n) : ℝ≥0∞) ∂Λ.poissonLaw ≤
      Λ.poissonLaw {ξ | ∫⁻ x, f x ∂ξ ≠ ∞} := by
    rw [← lintegral_indicator_one hS]
    refine lintegral_mono fun ξ => ?_
    by_cases hξ : ∫⁻ x, f x ∂ξ = ∞
    · rw [hξ, ENNReal.top_mul (hc0 n), ENNReal.expNeg_top, ENNReal.coe_zero]
      exact bot_le
    · rw [indicator_of_mem (show ξ ∈ {ξ | ∫⁻ x, f x ∂ξ ≠ ∞} from hξ), Pi.one_apply]
      exact ENNReal.coe_le_one_iff.2 (ENNReal.expNeg_le_one _)
  have h1 : 1 ≤ Λ.poissonLaw {ξ | ∫⁻ x, f x ∂ξ ≠ ∞} := le_of_tendsto' hlim' hle
  rw [ae_iff_measure_eq hS.nullMeasurableSet, measure_univ]
  exact le_antisymm prob_le_one h1

/-- `1 - e^{-|log t|} ≤ |t - 1|` for `0 < t < ∞`. -/
theorem one_sub_expNeg_ofReal_abs_log_le {t : ℝ≥0∞} (ht0 : t ≠ 0) (htt : t ≠ ∞) :
    1 - (ENNReal.expNeg (ENNReal.ofReal |Real.log t.toReal|) : ℝ≥0∞) ≤
      ENNReal.ofReal |t.toReal - 1| := by
  have hs : 0 < t.toReal := ENNReal.toReal_pos ht0 htt
  set s := t.toReal
  rw [ENNReal.ofReal, ENNReal.expNeg_coe, Real.coe_toNNReal _ (abs_nonneg _),
    ← ENNReal.ofReal.eq_def, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases le_total 1 s with h1 | h1
  · rw [abs_of_nonneg (Real.log_nonneg h1), abs_of_nonneg (sub_nonneg.2 h1), Real.exp_neg,
      Real.exp_log hs]
    have : 0 ≤ (s - 1) * (1 - s⁻¹) := mul_nonneg (sub_nonneg.2 h1)
      (sub_nonneg.2 (inv_le_one_of_one_le₀ h1))
    nlinarith [mul_inv_cancel₀ hs.ne']
  · rw [abs_of_nonpos (Real.log_nonpos hs.le h1), abs_of_nonpos (sub_nonpos.2 h1), neg_neg,
      Real.exp_log hs, neg_sub]

/-- Off `{|log t| ≤ 1}`: `|1 - t| ≤ 5 (1 - √t)²` and `1 ≤ 7 (1 - √t)²`. -/
theorem abs_one_sub_le_of_one_lt_abs_log {t : ℝ} (ht : 0 < t) (h : 1 < |Real.log t|) :
    |1 - t| ≤ 5 * (1 - √t) ^ 2 ∧ 1 ≤ 7 * (1 - √t) ^ 2 := by
  have hs := Real.sq_sqrt ht.le
  have hs0 := Real.sqrt_nonneg t
  have he := Real.exp_one_gt_d9
  rcases lt_abs.1 h with h1 | h1
  · have : Real.exp 1 < t := (Real.lt_log_iff_exp_lt ht).1 h1
    have h16 : 1.6 < √t := by nlinarith
    rw [abs_of_nonpos (by nlinarith)]
    constructor <;> nlinarith
  · have : t < Real.exp (-1) := (Real.log_lt_iff_lt_exp ht).1 (by linarith)
    rw [Real.exp_neg] at this
    have h2 : t * Real.exp 1 < 1 := by
      have := mul_lt_mul_of_pos_right this (Real.exp_pos 1)
      rwa [inv_mul_cancel₀ (Real.exp_pos 1).ne'] at this
    have h061 : √t < 0.61 := by nlinarith
    rw [abs_of_nonneg (by nlinarith)]
    constructor <;> nlinarith

/-- On `{|log t| ≤ 1}`: `|log t + 1 - t| ≤ 5 (1 - √t)²`. -/
theorem abs_log_add_one_sub_le_of_abs_log_le {t : ℝ} (ht : 0 < t) (h : |Real.log t| ≤ 1) :
    |Real.log t + 1 - t| ≤ 5 * (1 - √t) ^ 2 := by
  have hs := Real.sq_sqrt ht.le
  have hsp : 0 < √t := Real.sqrt_pos.2 ht
  have he := Real.exp_one_lt_d9
  have h1 : -1 ≤ Real.log t := (abs_le.1 h).1
  have : Real.exp (-1) ≤ t := by
    rwa [← Real.le_log_iff_exp_le ht]
  rw [Real.exp_neg] at this
  have h2 : 1 ≤ t * Real.exp 1 := by
    have := mul_le_mul_of_nonneg_right this (Real.exp_pos 1).le
    rwa [inv_mul_cancel₀ (Real.exp_pos 1).ne'] at this
  have h06 : 0.6 ≤ √t := by nlinarith
  have hlog : Real.log t = 2 * Real.log √t := by
    rw [← Real.log_rpow hsp, Real.rpow_two, hs]
  have hl := Real.one_sub_inv_le_log_of_pos hsp
  have hl2 := Real.log_le_sub_one_of_pos ht
  rw [abs_of_nonpos (by linarith)]
  have hinv : √t * (√t)⁻¹ = 1 := mul_inv_cancel₀ hsp.ne'
  rw [hlog] at hl2 ⊢
  have : √t * Real.log √t ≥ √t - 1 := by nlinarith
  nlinarith [mul_nonneg (sq_nonneg (√t - 1)) (by linarith : (0:ℝ) ≤ 4 * √t - 2)]

end ProbabilityTheory.MarkedPointProcess
