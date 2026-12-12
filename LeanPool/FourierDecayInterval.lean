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
  `LeanPool.FourierDecayInterval.norm_integral_mul_cexp_le_of_lipschitzOn`,
  `LeanPool.FourierDecayInterval.integral_mul_cexp_eq_of_hasDerivWithinAt`
Tags: fourier-analysis, integration-by-parts, harmonic-analysis
MSC: 42A38, 42A16, 26A46
-/

@[expose] public section

/-!
## Mathematical overview

For `h : ℝ → ℝ` and a compact interval `[a, b]`, consider
`F_h(ω) = ∫_a^b h(y) e^{iωy} dy`. Integrating by parts gives the classical decay estimates:

* `norm_integral_mul_cexp_le_of_lipschitzOn`: if `h` is `K`-Lipschitz on `[a, b]`, then
  `|F_h(ω)| ≤ 2 (|h(a)| + |h(b)| + K (b - a)) / |ω|` for `ω ≠ 0`;
* `integral_mul_cexp_eq_of_hasDerivWithinAt`: if `h` is `C¹` on `[a, b]` and vanishes at both
  ends, `F_h(ω) = -(iω)⁻¹ F_{h'}(ω)`;
* `norm_integral_mul_cexp_le_of_contDiffOn`: if `h` is `C^p` on `[a, b]`, its `p`-th derivative
  is `K`-Lipschitz, and its derivatives of order `< p` vanish at `a` and `b`, then
  `|F_h(ω)| ≤ C |ω|^{-(p+1)}` for `ω ≠ 0`, with
  `C = 2 (|h^{(p)}(a)| + |h^{(p)}(b)| + K (b - a))`.

The Lipschitz step integrates by parts for absolutely continuous functions
(`AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul`), so it needs no derivative
of `h^{(p)}` beyond the almost-everywhere one.

## References

* Y. Katznelson, *An Introduction to Harmonic Analysis*, 3rd ed., Cambridge University Press,
  2004, Chapter I, §4 (the order of magnitude of Fourier coefficients).
-/

open Set MeasureTheory Complex
open scoped NNReal Interval

namespace LeanPool
namespace FourierDecayInterval

variable {a b : ℝ}

/-- Almost every point of `Ι a b` lies in `Ioo a b`. -/
theorem ae_mem_Ioo_of_mem_uIoc (hab : a ≤ b) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Ι a b → x ∈ Ioo a b := by
  filter_upwards [Measure.ae_ne volume b] with x hx hmem
  rw [uIoc_of_le hab] at hmem
  exact ⟨hmem.1, hmem.2.lt_of_ne hx⟩

/-- One integration by parts for a `K`-Lipschitz `h` against an absolutely continuous `g`
bounded by `M`: `|∫_a^b h g'| ≤ (|h(a)| + |h(b)| + K (b - a)) M`. -/
theorem abs_integral_mul_deriv_le_of_lipschitzOn {h g : ℝ → ℝ} {K : ℝ≥0} {M : ℝ} (hab : a ≤ b)
    (hh : LipschitzOnWith K h (Icc a b)) (hg : AbsolutelyContinuousOnInterval g a b)
    (hM : ∀ x, |g x| ≤ M) :
    |∫ x in a..b, h x * deriv g x| ≤ (|h a| + |h b| + K * (b - a)) * M := by
  have hhac : AbsolutelyContinuousOnInterval h a b :=
    (uIcc_of_le hab ▸ hh).absolutelyContinuousOnInterval
  rw [hhac.integral_mul_deriv_eq_deriv_mul hg]
  -- `|h'| ≤ K` almost everywhere on `(a, b)`
  have hint : ‖∫ x in a..b, deriv h x * g x‖ ≤ K * M * |b - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const_ae (by
      filter_upwards [ae_mem_Ioo_of_mem_uIoc hab] with x hx hmem
      rw [norm_mul]
      exact mul_le_mul (norm_deriv_le_of_lipschitzOn (Icc_mem_nhds (hx hmem).1 (hx hmem).2) hh)
        (hM x) (norm_nonneg _) K.2)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hint
  calc _ ≤ |h b| * |g b| + |h a| * |g a| + |∫ x in a..b, deriv h x * g x| := by
        rw [← abs_mul, ← abs_mul]
        exact (abs_sub _ _).trans (by gcongr; exact abs_sub _ _)
    _ ≤ (|h a| + |h b| + K * (b - a)) * M := by
        nlinarith [mul_le_mul_of_nonneg_left (hM a) (abs_nonneg (h a)),
          mul_le_mul_of_nonneg_left (hM b) (abs_nonneg (h b))]

private theorem hasDerivAt_sin_div (ω x : ℝ) (hω : ω ≠ 0) :
    HasDerivAt (fun x => Real.sin (ω * x) / ω) (Real.cos (ω * x)) x := by
  convert ((hasDerivAt_id' x).const_mul ω).sin.div_const ω using 1
  field_simp

private theorem hasDerivAt_neg_cos_div (ω x : ℝ) (hω : ω ≠ 0) :
    HasDerivAt (fun x => -Real.cos (ω * x) / ω) (Real.sin (ω * x)) x := by
  convert (((hasDerivAt_id' x).const_mul ω).cos.neg).div_const ω using 1
  field_simp

/-- A function whose derivative is everywhere bounded by `1` is absolutely continuous. -/
private theorem absolutelyContinuousOnInterval_of_hasDerivAt {g g' : ℝ → ℝ}
    (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : ∀ x, |g' x| ≤ 1) :
    AbsolutelyContinuousOnInterval g a b := by
  refine (lipschitzWith_of_nnNorm_deriv_le (C := 1) (fun x => (hg x).differentiableAt)
    fun x => ?_).lipschitzOnWith.absolutelyContinuousOnInterval
  rw [(hg x).deriv, ← NNReal.coe_le_coe, coe_nnNorm]
  exact hg' x

/-- **Decay of the Fourier transform of a Lipschitz function on an interval.** If `h` is
`K`-Lipschitz on `[a, b]`, then for `ω ≠ 0`,
`‖∫_a^b h(y) e^{iωy} dy‖ ≤ 2 (|h(a)| + |h(b)| + K (b - a)) / |ω|`. -/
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
  have hbound : ∀ x, |Real.sin (ω * x) / ω| ≤ 1 / |ω| := fun x => by
    rw [abs_div]; gcongr; exact Real.abs_sin_le_one _
  have hbound' : ∀ x, |-Real.cos (ω * x) / ω| ≤ 1 / |ω| := fun x => by
    rw [abs_div, abs_neg]; gcongr; exact Real.abs_cos_le_one _
  have hA : |∫ x in a..b, h x * Real.cos (ω * x)| ≤ (|h a| + |h b| + K * (b - a)) / |ω| := by
    have := abs_integral_mul_deriv_le_of_lipschitzOn hab hh
      (absolutelyContinuousOnInterval_of_hasDerivAt (fun x => hasDerivAt_sin_div ω x hω)
        fun x => Real.abs_cos_le_one _) hbound
    simp_rw [fun x => (hasDerivAt_sin_div ω x hω).deriv] at this
    simpa [mul_one_div, div_eq_mul_inv] using this
  have hB : |∫ x in a..b, h x * Real.sin (ω * x)| ≤ (|h a| + |h b| + K * (b - a)) / |ω| := by
    have := abs_integral_mul_deriv_le_of_lipschitzOn hab hh
      (absolutelyContinuousOnInterval_of_hasDerivAt (fun x => hasDerivAt_neg_cos_div ω x hω)
        fun x => Real.abs_sin_le_one _) hbound'
    simp_rw [fun x => (hasDerivAt_neg_cos_div ω x hω).deriv] at this
    simpa [mul_one_div, div_eq_mul_inv] using this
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

/-- One integration by parts without boundary terms: if `h` is `C¹` on `[a, b]` and vanishes
at `a` and `b`, then `∫_a^b h(y) e^{iωy} dy = -(iω)⁻¹ ∫_a^b h'(y) e^{iωy} dy`. -/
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

/-- `j` integrations by parts: if `h` is `C^p` on `[a, b]` and its derivatives of order `< p`
vanish at `a` and `b`, then for `j ≤ p`,
`‖∫_a^b h(y) e^{iωy} dy‖ = ‖∫_a^b h^{(j)}(y) e^{iωy} dy‖ / |ω|^j`. -/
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

/-- **Decay of the Fourier transform of a `C^p` function on an interval.** If `h` is `C^p` on
`[a, b]`, its `p`-th derivative is `K`-Lipschitz there, and its derivatives of order `< p`
vanish at `a` and `b`, then for `ω ≠ 0`
`‖∫_a^b h(y) e^{iωy} dy‖ ≤ 2 (|h^{(p)}(a)| + |h^{(p)}(b)| + K (b - a)) / |ω|^{p+1}`. -/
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
