/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Fourier decay on a compact interval

Source: doi:10.1017/CBO9781139165372
Authors: Michel Hua
Status: verified
Main declarations: `LeanPool.FourierDecayInterval.norm_integral_mul_cexp_le_of_contDiffOn`,
  `LeanPool.FourierDecayInterval.norm_integral_mul_cexp_le_of_lipschitzOn`
Tags: fourier-analysis, integration-by-parts, harmonic-analysis
MSC: 42A38, 42A16, 26A46
-/

@[expose] public section

/-!
## Mathematical overview

For a real-valued `h : ℝ → ℝ` and a compact interval `[a, b]`, consider
`F_h(ω) = ∫_a^b h(y) e^{iωy} dy`. Integrating by parts gives two decay estimates with explicit
constants, valid for every nonzero real frequency `ω`:

* `norm_integral_mul_cexp_le_of_lipschitzOn`: if `a ≤ b` and `h` is `K`-Lipschitz on `[a, b]`,
  then `‖F_h(ω)‖ ≤ 2 (|h(a)| + |h(b)| + K (b - a)) / |ω|`;
* `norm_integral_mul_cexp_le_of_contDiffOn`: if `a < b`, `h` is `C^p` on `[a, b]`, its `p`-th
  derivative within `[a, b]` is `K`-Lipschitz there, and its derivatives within `[a, b]` of
  order `< p` vanish at `a` and `b`, then
  `‖F_h(ω)‖ ≤ 2 (|h^{(p)}(a)| + |h^{(p)}(b)| + K (b - a)) / |ω|^{p+1}`.
  Derivatives are `iteratedDerivWithin` on `[a, b]`, so at the endpoints they are one-sided.

## Relation to Mathlib and Tau Ceti

The integration-by-parts steps are library results: Mathlib's
`AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul` (for the Lipschitz step) and
`intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt` (for the identity
`integral_mul_cexp_eq_of_hasDerivWithinAt`, which is only a helper here). What is added are the
two bounds above, at every nonzero real frequency and with explicit endpoint constants:

* Tau Ceti's `TauCeti.fourierCoeffOn_ae_derivative` gives the same integration by parts for
  absolutely continuous functions, but only at the frequencies `2πn / (b - a)` of
  `fourierCoeffOn` and as an identity, not a bound.
* Mathlib's `Real.one_add_pow_mul_norm_fourier_le` and Tau Ceti's
  `TauCeti.pow_mul_norm_fourier_le_integral_norm_iteratedFDeriv` are whole-line estimates.
  Mathlib assumes global `C^N` regularity. Tau Ceti assumes differentiability below order `N`
  and integrability through order `N`. For `p ≥ 1`, the zero extension need not be `C^p`
  when the `p`-th derivative does not vanish at an endpoint. The interval-local hypotheses
  here suffice for the `|ω|^{-(p+1)}` bound with explicit endpoint constants.

## References

* Y. Katznelson, *An Introduction to Harmonic Analysis*, 3rd ed., Cambridge University Press,
  2004, doi:10.1017/CBO9781139165372, Chapter I, §4 (the order of magnitude of Fourier
  coefficients). Katznelson proves these integration-by-parts estimates for Fourier coefficients
  of periodic functions on the circle; the statements here are adaptations to the Fourier
  integral over a compact interval, where the endpoint terms no longer cancel.
-/

open Set MeasureTheory Complex
open scoped NNReal Interval

namespace LeanPool
namespace FourierDecayInterval

variable {a b : ℝ}

/-- One integration by parts for a `K`-Lipschitz `h` against an absolutely continuous `g`
bounded by `M` on `[a, b]`: `|∫_a^b h g'| ≤ (|h(a)| + |h(b)| + K (b - a)) M`. -/
theorem abs_integral_mul_deriv_le_of_lipschitzOn {h g : ℝ → ℝ} {K : ℝ≥0} {M : ℝ} (hab : a ≤ b)
    (hh : LipschitzOnWith K h (Icc a b)) (hg : AbsolutelyContinuousOnInterval g a b)
    (hM : ∀ x ∈ Icc a b, |g x| ≤ M) :
    |∫ x in a..b, h x * deriv g x| ≤ (|h a| + |h b| + K * (b - a)) * M := by
  have hhac : AbsolutelyContinuousOnInterval h a b :=
    (uIcc_of_le hab ▸ hh).absolutelyContinuousOnInterval
  rw [hhac.integral_mul_deriv_eq_deriv_mul hg]
  -- `|h'| ≤ K` almost everywhere on `(a, b)`
  have hint : ‖∫ x in a..b, deriv h x * g x‖ ≤ K * M * |b - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const_ae (by
      filter_upwards [(Ioo_ae_eq_Ioc (μ := volume) (a := a) (b := b)).mem_iff] with x hx hmem
      rw [uIoc_of_le hab, ← hx] at hmem
      rw [norm_mul]
      exact mul_le_mul (norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hmem.1 hmem.2) hh)
        (hM x (Ioo_subset_Icc_self hmem)) (norm_nonneg _) K.val_nonneg)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hint
  calc _ ≤ |h b| * |g b| + |h a| * |g a| + |∫ x in a..b, deriv h x * g x| := by
        rw [← abs_mul, ← abs_mul]
        exact (abs_sub _ _).trans (by gcongr; exact abs_sub _ _)
    _ ≤ (|h a| + |h b| + K * (b - a)) * M := by
        nlinarith [mul_le_mul_of_nonneg_left (hM a (left_mem_Icc.2 hab)) (abs_nonneg (h a)),
          mul_le_mul_of_nonneg_left (hM b (right_mem_Icc.2 hab)) (abs_nonneg (h b))]

/-- `abs_integral_mul_deriv_le_of_lipschitzOn` for a `g` with a derivative `g'` bounded by `1`
everywhere: then `g` is absolutely continuous and `deriv g = g'`. -/
private theorem abs_integral_mul_le_of_hasDerivAt {h g g' : ℝ → ℝ} {K : ℝ≥0} {M : ℝ}
    (hab : a ≤ b) (hh : LipschitzOnWith K h (Icc a b)) (hg : ∀ x, HasDerivAt g (g' x) x)
    (hg' : ∀ x, |g' x| ≤ 1) (hM : ∀ x ∈ Icc a b, |g x| ≤ M) :
    |∫ x in a..b, h x * g' x| ≤ (|h a| + |h b| + K * (b - a)) * M := by
  have hd : deriv g = g' := funext fun x => (hg x).deriv
  have hac : AbsolutelyContinuousOnInterval g a b := by
    refine (lipschitzWith_of_nnNorm_deriv_le (C := 1) (fun x => (hg x).differentiableAt)
      fun x => ?_).lipschitzOnWith.absolutelyContinuousOnInterval
    rw [hd, ← NNReal.coe_le_coe, coe_nnNorm]
    exact hg' x
  simpa only [hd] using abs_integral_mul_deriv_le_of_lipschitzOn hab hh hac hM

private theorem hasDerivAt_sin_div (ω x : ℝ) (hω : ω ≠ 0) :
    HasDerivAt (fun x => Real.sin (ω * x) / ω) (Real.cos (ω * x)) x := by
  convert ((hasDerivAt_id' x).const_mul ω).sin.div_const ω using 1
  field_simp

private theorem hasDerivAt_neg_cos_div (ω x : ℝ) (hω : ω ≠ 0) :
    HasDerivAt (fun x => -Real.cos (ω * x) / ω) (Real.sin (ω * x)) x := by
  convert (((hasDerivAt_id' x).const_mul ω).cos.neg).div_const ω using 1
  field_simp

/-- **Decay of the Fourier transform of a Lipschitz function on an interval.** Let `a ≤ b` and
let `h : ℝ → ℝ` be `K`-Lipschitz on `[a, b]`. Then for every nonzero real frequency `ω`,
`‖∫_a^b h(y) e^{iωy} dy‖ ≤ 2 (|h(a)| + |h(b)| + K (b - a)) / |ω|`.

Beyond Mathlib's `AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul`, which this
applies to the real and imaginary parts, and Tau Ceti's `TauCeti.fourierCoeffOn_ae_derivative`
(an identity at the frequencies `2πn / (b - a)` only), this gives an explicit bound at every real
frequency. -/
theorem norm_integral_mul_cexp_le_of_lipschitzOn {h : ℝ → ℝ} {K : ℝ≥0} (hab : a ≤ b)
    (hh : LipschitzOnWith K h (Icc a b)) {ω : ℝ} (hω : ω ≠ 0) :
    ‖∫ y in a..b, (h y : ℂ) * exp (ω * y * I)‖ ≤
      2 * (|h a| + |h b| + K * (b - a)) / |ω| := by
  have hcont : ContinuousOn h (uIcc a b) := uIcc_of_le hab ▸ hh.continuousOn
  have hc1 : IntervalIntegrable (fun x => ((h x * Real.cos (ω * x) : ℝ) : ℂ)) volume a b :=
    (continuous_ofReal.comp_continuousOn (hcont.mul (by fun_prop))).intervalIntegrable
  have hc2 : IntervalIntegrable (fun x => ((h x * Real.sin (ω * x) : ℝ) : ℂ)) volume a b :=
    (continuous_ofReal.comp_continuousOn (hcont.mul (by fun_prop))).intervalIntegrable
  have hsplit : ∫ y in a..b, (h y : ℂ) * exp (ω * y * I) =
      ((∫ x in a..b, h x * Real.cos (ω * x) : ℝ) : ℂ) +
      ((∫ x in a..b, h x * Real.sin (ω * x) : ℝ) : ℂ) * I := by
    rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_ofReal,
      ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_add hc1 (hc2.mul_const I)]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [show (ω : ℂ) * x * I = ((ω * x : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I]
    push_cast
    ring
  -- the antiderivatives `sin (ω x) / ω` and `-cos (ω x) / ω` are bounded by `1 / |ω|`
  have hbd (c : ℝ) (hc : |c| ≤ 1) : |c / ω| ≤ 1 / |ω| := by
    rw [abs_div]
    gcongr
  have hA := abs_integral_mul_le_of_hasDerivAt hab hh (fun x => hasDerivAt_sin_div ω x hω)
    (fun x => Real.abs_cos_le_one _) fun x _ => hbd _ (Real.abs_sin_le_one _)
  have hB := abs_integral_mul_le_of_hasDerivAt hab hh (fun x => hasDerivAt_neg_cos_div ω x hω)
    (fun x => Real.abs_sin_le_one _) fun x _ => hbd _ ((abs_neg _).trans_le (Real.abs_cos_le_one _))
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact (add_le_add hA hB).trans_eq (by ring)

private theorem hasDerivAt_cexp_div (ω x : ℝ) (hω : ω ≠ 0) :
    HasDerivAt (fun y : ℝ => exp (ω * y * I) / (ω * I)) (exp (ω * x * I)) x := by
  have h1 : HasDerivAt (fun y : ℝ => (ω : ℂ) * y * I) (ω * I) x := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      ((hasDerivAt_id x).ofReal_comp).const_mul ((ω : ℂ) * I)
  convert h1.cexp.div_const ((ω : ℂ) * I) using 1
  rw [mul_div_cancel_right₀ _ (by simp [hω])]

/-- One integration by parts without boundary terms: let `a ≤ b`, and let `h : ℝ → ℝ` have
derivative `h'` within `[a, b]`, continuous on `[a, b]`, with `h a = h b = 0`. Then for every
nonzero real frequency `ω`, `∫_a^b h(y) e^{iωy} dy = -(iω)⁻¹ ∫_a^b h'(y) e^{iωy} dy`.

This is Mathlib's `intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt` with the
antiderivative `e^{iωy} / (iω)`; it is the induction step of
`norm_integral_mul_cexp_eq_iteratedDerivWithin`. -/
theorem integral_mul_cexp_eq_of_hasDerivWithinAt {h h' : ℝ → ℝ} (hab : a ≤ b)
    (hh : ∀ x ∈ Icc a b, HasDerivWithinAt h (h' x) (Icc a b) x)
    (hh' : ContinuousOn h' (Icc a b)) (ha : h a = 0) (hb : h b = 0) {ω : ℝ} (hω : ω ≠ 0) :
    ∫ y in a..b, (h y : ℂ) * exp (ω * y * I) =
      -((ω : ℂ) * I)⁻¹ * ∫ y in a..b, (h' y : ℂ) * exp (ω * y * I) := by
  have hu : ∀ x ∈ uIcc a b, HasDerivWithinAt (fun y => (h y : ℂ)) (h' x) (uIcc a b) x :=
    fun x hx => (uIcc_of_le hab ▸ hh x (uIcc_of_le hab ▸ hx)).ofReal_comp
  have hv : ∀ x ∈ uIcc a b, HasDerivWithinAt (fun y : ℝ => exp (ω * y * I) / (ω * I))
      (exp (ω * x * I)) (uIcc a b) x :=
    fun x _ => (hasDerivAt_cexp_div ω x hω).hasDerivWithinAt
  have hu' : IntervalIntegrable (fun x => (h' x : ℂ)) volume a b :=
    (continuous_ofReal.comp_continuousOn (uIcc_of_le hab ▸ hh')).intervalIntegrable
  have hv' : IntervalIntegrable (fun x : ℝ => exp (ω * x * I)) volume a b :=
    (by fun_prop : Continuous fun x : ℝ => exp (ω * x * I)).intervalIntegrable _ _
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt hu hv hu' hv', ha, hb,
    ← intervalIntegral.integral_const_mul]
  simp only [ofReal_zero, zero_mul, sub_self, zero_sub, ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun x _ => by ring

/-- `j` integrations by parts: let `a < b`, and let `h : ℝ → ℝ` be `C^p` on `[a, b]` with
derivatives within `[a, b]` of order `< p` vanishing at `a` and `b`. Then for every nonzero real
`ω` and `j ≤ p`, `‖∫_a^b h(y) e^{iωy} dy‖ = ‖∫_a^b h^{(j)}(y) e^{iωy} dy‖ / |ω|^j`. -/
theorem norm_integral_mul_cexp_eq_iteratedDerivWithin {p : ℕ} {h : ℝ → ℝ} (hab : a < b)
    (hc : ContDiffOn ℝ p h (Icc a b))
    (ha : ∀ k < p, iteratedDerivWithin k h (Icc a b) a = 0)
    (hb : ∀ k < p, iteratedDerivWithin k h (Icc a b) b = 0) {ω : ℝ} (hω : ω ≠ 0) :
    ∀ j ≤ p, ‖∫ y in a..b, (h y : ℂ) * exp (ω * y * I)‖ =
      ‖∫ y in a..b, ((iteratedDerivWithin j h (Icc a b) y : ℝ) : ℂ) * exp (ω * y * I)‖ /
        |ω| ^ j := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  intro j hj
  induction j with
  | zero => simp [iteratedDerivWithin_zero]
  | succ j ih =>
    have hjp : j < p := hj
    rw [ih hjp.le]
    have hdiff : DifferentiableOn ℝ (iteratedDerivWithin j h (Icc a b)) (Icc a b) :=
      hc.differentiableOn_iteratedDerivWithin (by exact_mod_cast hjp) hU
    have hstep := integral_mul_cexp_eq_of_hasDerivWithinAt
      (h' := iteratedDerivWithin (j + 1) h (Icc a b)) hab.le
      (fun x hx => (hdiff x hx).hasDerivWithinAt.congr_deriv
        (congr_fun iteratedDerivWithin_succ x).symm)
      (hc.continuousOn_iteratedDerivWithin (by exact_mod_cast hj) hU) (ha j hjp) (hb j hjp) hω
    rw [hstep, norm_mul, norm_neg, norm_inv, norm_mul, norm_I, mul_one, norm_real,
      Real.norm_eq_abs, pow_succ]
    ring

/-- **Decay of the Fourier transform of a `C^p` function on an interval.** Let `a < b`, and let
`h : ℝ → ℝ` be `C^p` on `[a, b]`. Write `h^{(k)}` for the `k`-th derivative of `h` within
`[a, b]` (`iteratedDerivWithin`, one-sided at the endpoints). If `h^{(p)}` is `K`-Lipschitz on
`[a, b]` and `h^{(k)}(a) = h^{(k)}(b) = 0` for `k < p`, then for every nonzero real frequency `ω`,
`‖∫_a^b h(y) e^{iωy} dy‖ ≤ 2 (|h^{(p)}(a)| + |h^{(p)}(b)| + K (b - a)) / |ω|^{p+1}`.

The whole-line decay estimates in Mathlib and Tau Ceti require derivatives on all of `ℝ`.
For `p ≥ 1`, a nonzero `p`-th derivative at an endpoint can prevent the zero extension from
being `C^p`. This bound uses derivatives within the interval and includes the endpoint terms. -/
theorem norm_integral_mul_cexp_le_of_contDiffOn {p : ℕ} {h : ℝ → ℝ} {K : ℝ≥0} (hab : a < b)
    (hc : ContDiffOn ℝ p h (Icc a b))
    (hK : LipschitzOnWith K (iteratedDerivWithin p h (Icc a b)) (Icc a b))
    (ha : ∀ k < p, iteratedDerivWithin k h (Icc a b) a = 0)
    (hb : ∀ k < p, iteratedDerivWithin k h (Icc a b) b = 0) {ω : ℝ} (hω : ω ≠ 0) :
    ‖∫ y in a..b, (h y : ℂ) * exp (ω * y * I)‖ ≤
      2 * (|iteratedDerivWithin p h (Icc a b) a| + |iteratedDerivWithin p h (Icc a b) b| +
        K * (b - a)) / |ω| ^ (p + 1) := by
  rw [norm_integral_mul_cexp_eq_iteratedDerivWithin hab hc ha hb hω p le_rfl, pow_succ',
    ← div_div]
  gcongr
  exact norm_integral_mul_cexp_le_of_lipschitzOn hab.le hK hω

end FourierDecayInterval
end LeanPool
