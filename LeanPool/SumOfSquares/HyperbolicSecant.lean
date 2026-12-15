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

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.Asymptotics
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Topology.Algebra.Polynomial

/-!
# The hyperbolic secant weight

* **Polynomial moments** (`Real.integrable_eval_div_cosh`): `p(x)/cosh(c x)` is integrable on `ℝ`
  for every real polynomial `p` and `c > 0`.
* **The moment generating function** (`Real.integral_exp_mul_div_cosh`):
  `∫ e^{zx}/cosh(πx) dx = 1/cos(z/2)` for `|z| < π`.
* **The shifted moment identity** (`Real.integral_re_aeval_add_half_I_div_cosh`):
  `∫ Re p(x + i/2)/cosh(πx) dx = p(0)` for every real polynomial `p`.

General facts used: `(1 + |x|)^k e^{-b|x|}` and `p(x) e^{-b|x|}`, for real polynomials `p`, are
integrable for `b > 0` (`Real.integrable_one_add_abs_pow_mul_exp_neg_mul_abs`,
`Real.integrable_eval_mul_exp_neg_mul_abs`); the real beta integral
`∫₀¹ x^{s-1}(1-x)^{t-1} dx = Γ(s)Γ(t)/Γ(s+t)` for `s, t > 0`
(`Real.integral_rpow_mul_one_sub_rpow`), hence `∫₀¹ x^{s-1}(1-x)^{-s} dx = π/sin(πs)` for
`0 < s < 1` (`Real.integral_rpow_mul_one_sub_rpow_neg`).

## Proof sketch

* Integrability: `|x^k e^{-b|x|}| ≤ (1 + |x|)^k e^{-b|x|}`, and `1/cosh y ≤ 2e^{-|y|}`, so
  `|p(x)/cosh(cx)| ≤ 2|p(x)| e^{-c|x|}`.
* Moment generating function: substituting the sigmoid `x = σ(v) = 1/(1 + e^{-v})`, with
  `σ' = σ(1 - σ)`, in `∫₀¹ x^{s-1}(1-x)^{-s} dx = π/sin(πs)` gives
  `∫ e^{(s-1/2)v}/(2 cosh(v/2)) dv = π/sin(πs)`; put `v = 2πx` and `s = 1/2 + z/(2π)`.
* Shifted moments: `J_m(z) = ∫ Re[(x + i/2)^m e^{z(x+i/2)}]/cosh(πx) dx` satisfies `J_0 = 1` on
  `(-π, π)` (as `Re e^{z(x+i/2)} = e^{zx} cos(z/2)`) and `J_m' = J_{m+1}` there (differentiation
  under the integral sign), so `J_m = 0` on `(-π, π)` for `m ≥ 1`. Evaluate at `z = 0` and use
  linearity in `p`.
-/

@[expose] public section

namespace Real

open MeasureTheory Filter Asymptotics Set

/-- `(1 + |x|)^k e^{-b|x|}` is integrable on `ℝ` for `b > 0`. -/
theorem integrable_one_add_abs_pow_mul_exp_neg_mul_abs (k : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable fun x : ℝ ↦ (1 + |x|) ^ k * exp (-(b * |x|)) := by
  have hb2 : 0 < b / 2 := half_pos hb
  have h1 : (fun x : ℝ ↦ (1 + x) ^ k) =o[atTop] fun x ↦ exp (b / 2 * (1 + x)) :=
    (isLittleO_pow_exp_pos_mul_atTop k hb2).comp_tendsto
      (tendsto_atTop_add_const_left _ 1 tendsto_id)
  have h2 : (fun x : ℝ ↦ (1 + x) ^ k * exp (-(b * x))) =O[atTop]
      fun x ↦ exp (-(b / 2) * x) := by
    refine (h1.isBigO.mul (isBigO_refl (fun x ↦ exp (-(b * x))) _)).trans ?_
    refine (isBigO_const_mul_self (exp (b / 2)) _ _).congr_left fun x ↦ ?_
    rw [← exp_add, ← exp_add]
    ring_nf
  refine (Continuous.locallyIntegrable (by fun_prop)
    ).integrable_of_isBigO_atTop_of_norm_isNegInvariant (Eventually.of_forall fun x ↦ by simp) ?_
    ⟨Ioi 0, Ioi_mem_atTop 0, exp_neg_integrableOn_Ioi 0 hb2⟩
  refine h2.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 0] with x hx
  rw [abs_of_nonneg hx]

/-- `p(x) e^{-b|x|}` is integrable on `ℝ` for every real polynomial `p` and `b > 0`. -/
theorem integrable_eval_mul_exp_neg_mul_abs (p : Polynomial ℝ) {b : ℝ} (hb : 0 < b) :
    Integrable fun x : ℝ ↦ p.eval x * exp (-(b * |x|)) := by
  simp_rw [Polynomial.eval_eq_sum_range, Finset.sum_mul, mul_assoc]
  refine integrable_finsetSum _ fun i _ ↦ Integrable.const_mul ?_ _
  refine (integrable_one_add_abs_pow_mul_exp_neg_mul_abs i hb).mono'
    (by fun_prop : Measurable _).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, norm_pow, norm_eq_abs, norm_of_nonneg (exp_pos _).le]
  gcongr
  linarith [abs_nonneg x]

/-- `1/cosh y ≤ 2 e^{-|y|}`. -/
private lemma inv_cosh_le (y : ℝ) : (cosh y)⁻¹ ≤ 2 * exp (-|y|) := by
  have h : exp |y| ≤ 2 * cosh y := by rw [cosh_eq]; linarith [exp_abs_le y]
  rw [exp_neg, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (cosh_pos y) (exp_pos _)]
  linarith

/-- `p(x)/cosh(c x)` is integrable for every real polynomial `p` and `c > 0`. -/
theorem integrable_eval_div_cosh (p : Polynomial ℝ) {c : ℝ} (hc : 0 < c) :
    Integrable fun x : ℝ ↦ p.eval x / cosh (c * x) := by
  refine ((integrable_eval_mul_exp_neg_mul_abs p hc).norm.const_mul 2).mono'
    ((Polynomial.continuous p).measurable.div (by fun_prop)).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [norm_div, norm_mul, norm_of_nonneg (cosh_pos _).le, norm_of_nonneg (exp_pos _).le,
    div_eq_mul_inv, mul_left_comm]
  have h := inv_cosh_le (c * x)
  rw [abs_mul, abs_of_pos hc] at h
  gcongr

/-- **The real beta integral**: `∫₀¹ x^{s-1}(1-x)^{t-1} dx = Γ(s)Γ(t)/Γ(s+t)` for `s, t > 0`. -/
theorem integral_rpow_mul_one_sub_rpow {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ∫ x in (0 : ℝ)..1, x ^ (s - 1) * (1 - x) ^ (t - 1) = Gamma s * Gamma t / Gamma (s + t) := by
  have h := Complex.betaIntegral_eq_Gamma_mul_div (s : ℂ) (t : ℂ) (by simpa) (by simpa)
  rw [← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_div, Complex.ofReal_mul, ← h, Complex.betaIntegral,
    ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le zero_le_one] at hx
  simp only [Complex.ofReal_mul]
  rw [Complex.ofReal_cpow hx.1, Complex.ofReal_cpow (by linarith [hx.2] : 0 ≤ 1 - x)]
  push_cast
  rfl

/-- `∫₀¹ x^{s-1}(1-x)^{-s} dx = π/sin(πs)` for `0 < s < 1`. -/
theorem integral_rpow_mul_one_sub_rpow_neg {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∫ x in (0 : ℝ)..1, x ^ (s - 1) * (1 - x) ^ (-s) = π / sin (π * s) := by
  have h := integral_rpow_mul_one_sub_rpow hs0 (sub_pos.2 hs1)
  rwa [add_sub_cancel, Gamma_one, div_one, Gamma_mul_Gamma_one_sub, sub_sub_cancel_left] at h

/-- `2 cosh(v/2) = e^{v/2}(1 + e^{-v})`. -/
private lemma two_mul_cosh_half (v : ℝ) : 2 * cosh (v / 2) = exp (v / 2) * (1 + exp (-v)) := by
  rw [cosh_eq, mul_add, mul_one, ← exp_add]
  ring_nf

/-- `σ(v) = e^{v/2 - log(2 cosh(v/2))}`. -/
private lemma sigmoid_eq_exp (v : ℝ) :
    sigmoid v = exp (v / 2 - log (2 * cosh (v / 2))) := by
  rw [exp_sub, exp_log (by positivity), two_mul_cosh_half, sigmoid_def]
  field_simp

/-- The sigmoid substitution turns the beta integrand into `e^{(s - 1/2) v}/(2 cosh(v/2))`. -/
private lemma abs_deriv_sigmoid_mul (s v : ℝ) :
    |sigmoid v * (1 - sigmoid v)| • (sigmoid v ^ (s - 1) * (1 - sigmoid v) ^ (-s)) =
      exp ((s - 1 / 2) * v) / (2 * cosh (v / 2)) := by
  have h1 : 1 - sigmoid v = exp (-v / 2 - log (2 * cosh (v / 2))) := by
    rw [← sigmoid_neg, sigmoid_eq_exp, neg_div, cosh_neg]
  rw [h1, sigmoid_eq_exp, smul_eq_mul, abs_of_pos (by positivity), ← exp_mul, ← exp_mul,
    ← exp_add, ← exp_add, ← exp_add, ← exp_log (by positivity : 0 < 2 * cosh (v / 2)),
    ← exp_sub, log_exp]
  congr 1
  ring

/-- `∫ e^{(s - 1/2) v}/(2 cosh(v/2)) dv = π/sin(πs)` for `0 < s < 1`. -/
private lemma integral_exp_div_two_mul_cosh_half {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∫ v : ℝ, exp ((s - 1 / 2) * v) / (2 * cosh (v / 2)) = π / sin (π * s) := by
  rw [← integral_rpow_mul_one_sub_rpow_neg hs0 hs1, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, ← range_sigmoid, ← image_univ,
    integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun v _ ↦ (hasDerivAt_sigmoid v).hasDerivWithinAt) sigmoid_injective.injOn,
    Measure.restrict_univ]
  simp_rw [abs_deriv_sigmoid_mul]

/-- **The moment generating function of the hyperbolic secant**:
`∫ e^{zx}/cosh(πx) dx = 1/cos(z/2)` for `|z| < π`. -/
theorem integral_exp_mul_div_cosh {z : ℝ} (hz : |z| < π) :
    ∫ x : ℝ, exp (z * x) / cosh (π * x) = 1 / cos (z / 2) := by
  have hπ := pi_pos
  obtain ⟨hz1, hz2⟩ := abs_lt.1 hz
  set s := 1 / 2 + z / (2 * π) with hs
  have h1 : -(1 / 2) < z / (2 * π) := by rw [lt_div_iff₀ (by positivity)]; linarith
  have h2 : z / (2 * π) < 1 / 2 := by rw [div_lt_iff₀ (by positivity)]; linarith
  have hs0 : 0 < s := by linarith
  have hs1 : s < 1 := by linarith
  have key : ∀ x : ℝ, exp (z * x) / cosh (π * x) =
      2 * (exp ((s - 1 / 2) * (2 * π * x)) / (2 * cosh (2 * π * x / 2))) := by
    intro x
    rw [hs]
    field_simp
    ring_nf
  simp_rw [key]
  rw [integral_const_mul, Measure.integral_comp_mul_left
    (fun v ↦ exp ((s - 1 / 2) * v) / (2 * cosh (v / 2))),
    integral_exp_div_two_mul_cosh_half hs0 hs1]
  have hsin : sin (π * s) = cos (z / 2) := by
    rw [← sin_add_pi_div_two]
    congr 1
    rw [hs]
    field_simp
    ring
  rw [hsin, smul_eq_mul, abs_of_pos (by positivity)]
  field_simp

/-- The integrand `Re[(x + i/2)^m e^{w(x + i/2)}]/cosh(πx)` of the shifted moments. -/
private noncomputable def shiftMoment (m : ℕ) (w x : ℝ) : ℝ :=
  (((x : ℂ) + Complex.I / 2) ^ m * Complex.exp (w * ((x : ℂ) + Complex.I / 2))).re /
    cosh (π * x)

/-- `|Re[(x + i/2)^m e^{w(x + i/2)}]/cosh(πx)| ≤ 2 (1 + |x|)^m e^{-(π - r)|x|}` for `|w| ≤ r`. -/
private lemma abs_shiftMoment_le (m : ℕ) {w r : ℝ} (hw : |w| ≤ r) (x : ℝ) :
    |shiftMoment m w x| ≤ 2 * ((1 + |x|) ^ m * exp (-((π - r) * |x|))) := by
  have hn : ‖(x : ℂ) + Complex.I / 2‖ ≤ 1 + |x| := by
    refine (norm_add_le _ _).trans ?_
    simp only [Complex.norm_real, norm_eq_abs, Complex.norm_div, Complex.norm_I,
      Complex.norm_ofNat]
    linarith
  have he : ‖Complex.exp (w * ((x : ℂ) + Complex.I / 2))‖ ≤ exp (r * |x|) := by
    rw [Complex.norm_exp]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.add_re, Complex.div_ofNat_re,
      Complex.I_re, zero_div, add_zero, Complex.ofReal_im, Complex.add_im, Complex.div_ofNat_im,
      Complex.I_im, zero_mul, sub_zero, exp_le_exp]
    exact (le_abs_self _).trans (by rw [abs_mul]; gcongr)
  have hc := inv_cosh_le (π * x)
  rw [abs_mul, abs_of_pos pi_pos] at hc
  have hexp : exp (-((π - r) * |x|)) = exp (r * |x|) * exp (-(π * |x|)) := by
    rw [← exp_add]
    ring_nf
  rw [shiftMoment, abs_div, abs_of_pos (cosh_pos _), div_eq_mul_inv, hexp]
  calc _ ≤ ((1 + |x|) ^ m * exp (r * |x|)) * (2 * exp (-(π * |x|))) := by
        gcongr
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, norm_pow]
        gcongr
    _ = _ := by ring

/-- `x ↦ Re[(x + i/2)^m e^{w(x + i/2)}]/cosh(πx)` is continuous. -/
private lemma continuous_shiftMoment (m : ℕ) (w : ℝ) : Continuous (shiftMoment m w) :=
  (by fun_prop : Continuous fun x : ℝ ↦
      (((x : ℂ) + Complex.I / 2) ^ m * Complex.exp (w * ((x : ℂ) + Complex.I / 2))).re).div
    (by fun_prop) fun x ↦ (cosh_pos _).ne'

/-- `x ↦ Re[(x + i/2)^m e^{w(x + i/2)}]/cosh(πx)` is integrable for `|w| < π`. -/
private lemma integrable_shiftMoment (m : ℕ) {w : ℝ} (hw : |w| < π) :
    Integrable (shiftMoment m w) :=
  ((integrable_one_add_abs_pow_mul_exp_neg_mul_abs m (sub_pos.2 hw)).const_mul 2).mono'
    (continuous_shiftMoment m w).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (abs_shiftMoment_le m le_rfl x))

/-- The `w`-derivative of the `m`-th shifted moment integrand is the `(m+1)`-th one. -/
private lemma hasDerivAt_shiftMoment (m : ℕ) (w x : ℝ) :
    HasDerivAt (fun w ↦ shiftMoment m w x) (shiftMoment (m + 1) w x) w := by
  set y : ℂ := (x : ℂ) + Complex.I / 2
  have h : HasDerivAt (fun u : ℂ ↦ y ^ m * Complex.exp (u * y))
      (y ^ (m + 1) * Complex.exp (w * y)) w := by
    convert ((hasDerivAt_mul_const y).cexp).const_mul (y ^ m) using 1
    ring
  exact h.real_of_complex.div_const (cosh (π * x))

/-- Differentiation under the integral sign for the shifted moments. -/
private lemma hasDerivAt_integral_shiftMoment (m : ℕ) {z : ℝ} (hz : |z| < π) :
    HasDerivAt (fun w ↦ ∫ x, shiftMoment m w x) (∫ x, shiftMoment (m + 1) z x) z := by
  set r := (|z| + π) / 2 with hr
  have hzr : |z| < r := by linarith
  have hrπ : r < π := by linarith
  obtain ⟨h1, h2⟩ := abs_lt.1 hzr
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioo_mem_nhds h1 h2)
    (Eventually.of_forall fun w ↦ (continuous_shiftMoment m w).aestronglyMeasurable)
    (integrable_shiftMoment m hz) (continuous_shiftMoment (m + 1) z).aestronglyMeasurable
    (bound := fun x ↦ 2 * ((1 + |x|) ^ (m + 1) * exp (-((π - r) * |x|)))) ?_
    ((integrable_one_add_abs_pow_mul_exp_neg_mul_abs (m + 1) (sub_pos.2 hrπ)).const_mul 2)
    (Eventually.of_forall fun x w _ ↦ hasDerivAt_shiftMoment m w x)).2
  exact Eventually.of_forall fun x w hw ↦
    (Real.norm_eq_abs _).trans_le (abs_shiftMoment_le (m + 1) (abs_lt.2 hw).le x)

/-- `∫ Re[(x + i/2)^m e^{z(x + i/2)}]/cosh(πx) dx` is `1` for `m = 0` and `0` otherwise,
for `|z| < π`. -/
private lemma integral_shiftMoment (m : ℕ) {z : ℝ} (hz : |z| < π) :
    ∫ x, shiftMoment m z x = if m = 0 then 1 else 0 := by
  induction m generalizing z with
  | zero =>
    obtain ⟨h1, h2⟩ := abs_lt.1 hz
    have hcos : 0 < cos (z / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have h : ∀ x, shiftMoment 0 z x = cos (z / 2) * (exp (z * x) / cosh (π * x)) := by
      intro x
      simp only [shiftMoment, pow_zero, one_mul, Complex.exp_re, Complex.mul_re,
        Complex.ofReal_re, Complex.add_re, Complex.div_ofNat_re, Complex.I_re, zero_div, add_zero,
        Complex.ofReal_im, Complex.add_im, Complex.div_ofNat_im, Complex.I_im, zero_add,
        zero_mul, sub_zero, Complex.mul_im]
      ring_nf
    simp_rw [h]
    rw [integral_const_mul, integral_exp_mul_div_cosh hz]
    field_simp
    simp
  | succ m ih =>
    have hev : (fun w ↦ ∫ x, shiftMoment m w x) =ᶠ[nhds z]
        fun _ ↦ if m = 0 then (1 : ℝ) else 0 := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hz] with w hw
      exact ih hw
    simp only [Nat.add_one_ne_zero, ↓reduceIte]
    exact ((hasDerivAt_integral_shiftMoment m hz).congr_of_eventuallyEq hev.symm).unique
      (hasDerivAt_const z _)

/-- `∫ Re p(x + i/2)/cosh(πx) dx = p(0)` for every real polynomial `p`. -/
theorem integral_re_aeval_add_half_I_div_cosh (p : Polynomial ℝ) :
    ∫ x : ℝ, (Polynomial.aeval ((x : ℂ) + Complex.I / 2) p).re / cosh (π * x) = p.eval 0 := by
  have h0 : |(0 : ℝ)| < π := by simpa using pi_pos
  have h : ∀ x : ℝ, (Polynomial.aeval ((x : ℂ) + Complex.I / 2) p).re / cosh (π * x) =
      ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * shiftMoment i 0 x := by
    intro x
    rw [Polynomial.aeval_eq_sum_range, Complex.re_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, mul_div_assoc, shiftMoment, Complex.ofReal_zero, Complex.exp_zero,
      mul_one]
  simp_rw [h]
  rw [integral_finsetSum _ fun i _ ↦ (integrable_shiftMoment i h0).const_mul _]
  simp_rw [integral_const_mul, integral_shiftMoment _ h0]
  simp [Polynomial.coeff_zero_eq_eval_zero]

end Real
