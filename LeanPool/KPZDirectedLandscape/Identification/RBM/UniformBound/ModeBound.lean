/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.UniformBound.ModeFourier
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The bound for the rescaled TASEP modes, uniform in the density

For fixed `s > 0`, `t > 0` and every integer mode `k`,
`r^{k+1} |ubMode (r²t) k d| ≤ C e^{s (d − r²t)/r}` for all `r ≥ 1` and all `d ∈ ℤ`
(`ubMode_bound`). The tilt is to the left tail of the Poisson law, where
`e^{−x} − 1 + x ≤ x²/2` (`x ≥ 0`) bounds the exponent for every deviation, so no separate
large-deviation estimate beyond the scale `r` is needed.
-/

public section

open MeasureTheory
open scoped Real

namespace KPZIdentification.RBM.UniformBound

/-- The rescaled integrand, with `u = (d − r²t)/r`. -/
@[expose] noncomputable def ubScaled (t s r : ℝ) (k : ℤ) (u φ : ℝ) : ℂ :=
  (r * (1 - Complex.exp (-ubZeta s φ / r))) ^ k *
    Complex.exp (r ^ 2 * t * (Complex.exp (-ubZeta s φ / r) - 1 + ubZeta s φ / r)) *
      Complex.exp (u * ubZeta s φ)

/-- The Gaussian majorant in the frequency `φ`. -/
@[expose] noncomputable def ubMajorant (b φ : ℝ) : ℝ :=
  Real.exp (-b * φ ^ 2 + 2 * φ) + Real.exp (-b * φ ^ 2 + -2 * φ)

theorem ubMajorant_nonneg (b φ : ℝ) : 0 ≤ ubMajorant b φ := by
  unfold ubMajorant
  positivity

private theorem ub_integrable_gauss {b : ℝ} (hb : 0 < b) (c : ℝ) :
    Integrable fun φ : ℝ => Real.exp (-b * φ ^ 2 + c * φ) := by
  have h := (integrable_cexp_quadratic' (b := (-b : ℂ)) (by simpa using hb) (c : ℂ) 0).norm
  refine h.congr (Filter.Eventually.of_forall fun φ => ?_)
  simp only [Complex.norm_exp, add_zero]
  congr 1
  norm_cast

theorem integrable_ubMajorant {b : ℝ} (hb : 0 < b) : Integrable (ubMajorant b) :=
  (ub_integrable_gauss hb 2).add (ub_integrable_gauss hb (-2))

theorem ubScaled_eq (t s : ℝ) {r : ℝ} (hr : 0 < r) (k d : ℤ) (φ : ℝ) :
    (r : ℂ) ^ k * ubIntegrand (r ^ 2 * t) s r k d φ =
      ubScaled t s r k ((d - r ^ 2 * t) / r) φ := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  unfold ubIntegrand ubScaled
  rw [mul_zpow, mul_assoc, mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 3
  push_cast
  field_simp
  ring

theorem ubMode_scaled_eq_integral (t : ℝ) (k d : ℤ) {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    ((r ^ (k + 1) * ubMode (r ^ 2 * t) k d : ℝ) : ℂ) =
      (2 * π : ℂ)⁻¹ * ∫ φ in (-(π * r))..(π * r), ubScaled t s r k ((d - r ^ 2 * t) / r) φ := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  simp_rw [← ubScaled_eq t s hr k d]
  rw [intervalIntegral.integral_const_mul]
  push_cast
  rw [ubMode_eq_integral _ k d hs hr, zpow_add₀ hr', zpow_one]
  field_simp

theorem ubZeta_re (s φ : ℝ) : (ubZeta s φ).re = s := by simp [ubZeta]

theorem ubZeta_im (s φ : ℝ) : (ubZeta s φ).im = -φ := by simp [ubZeta]

private theorem ub_div_re (s φ r : ℝ) : (-ubZeta s φ / r).re = -(s / r) := by
  rw [Complex.div_ofReal_re, Complex.neg_re, ubZeta_re, neg_div]

private theorem ub_div_im (s φ r : ℝ) : (-ubZeta s φ / r).im = φ / r := by
  rw [Complex.div_ofReal_im, Complex.neg_im, ubZeta_im, neg_neg]

theorem norm_ubZeta_le {s : ℝ} (hs : 0 < s) (φ : ℝ) : ‖ubZeta s φ‖ ≤ s + |φ| := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [ubZeta_re, ubZeta_im, abs_of_pos hs, abs_neg]

/-- `e^{−x} ≤ 1 − x + x²/2` for `x ≥ 0`: the left Poisson tail is sub-Gaussian. -/
theorem ub_exp_neg_le {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h := Real.quadratic_le_exp_of_nonneg hx
  have hp : 0 < 1 - x + x ^ 2 / 2 := by nlinarith [sq_nonneg (x - 1)]
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hp]
  refine le_trans ?_ h
  rw [inv_le_iff_one_le_mul₀ hp]
  nlinarith [sq_nonneg (x ^ 2)]

/-- The exponent: a fixed Gaussian in `φ` and no growth in `r`. -/
private theorem ub_norm_exp_le {t s r φ : ℝ} (ht : 0 < t) (hs : 0 < s) (hr : 1 ≤ r)
    (hφ : |φ| ≤ π * r) :
    ‖Complex.exp (r ^ 2 * t * (Complex.exp (-ubZeta s φ / r) - 1 + ubZeta s φ / r))‖ ≤
      Real.exp (t * s ^ 2 / 2) * Real.exp (-(2 * t * Real.exp (-s) / π ^ 2) * φ ^ 2) := by
  have hr0 : 0 < r := by linarith
  have hre : ((r : ℂ) ^ 2 * t * (Complex.exp (-ubZeta s φ / r) - 1 + ubZeta s φ / r)).re =
      r ^ 2 * t * (Real.exp (-(s / r)) * Real.cos (φ / r) - 1 + s / r) := by
    rw [show (r : ℂ) ^ 2 * t = ((r ^ 2 * t : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul,
      Complex.add_re, Complex.sub_re, Complex.exp_re, ub_div_re, ub_div_im, Complex.one_re,
      Complex.div_ofReal_re, ubZeta_re]
  rw [Complex.norm_exp, hre, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hπ := Real.pi_pos
  have hcos := Real.cos_le_one_sub_mul_cos_sq (x := φ / r) (by
    rw [abs_div, abs_of_pos hr0, div_le_iff₀ hr0]; exact hφ)
  have hx : 0 ≤ s / r := by positivity
  have hsr : s / r ≤ s := div_le_self hs.le hr
  have h1 := ub_exp_neg_le hx
  have h2 : Real.exp (-s) ≤ Real.exp (-(s / r)) := Real.exp_le_exp.mpr (by linarith)
  set E := Real.exp (-(s / r))
  have hE : 0 < E := Real.exp_pos _
  set q := 2 / π ^ 2 * (φ / r) ^ 2
  have hq : 0 ≤ q := by positivity
  have h3 : E * Real.cos (φ / r) - 1 + s / r ≤ (s / r) ^ 2 / 2 - Real.exp (-s) * q := by
    have a1 : E * Real.cos (φ / r) ≤ E * (1 - q) := mul_le_mul_of_nonneg_left hcos hE.le
    have a2 : Real.exp (-s) * q ≤ E * q := mul_le_mul_of_nonneg_right h2 hq
    linarith
  calc r ^ 2 * t * (E * Real.cos (φ / r) - 1 + s / r)
      ≤ r ^ 2 * t * ((s / r) ^ 2 / 2 - Real.exp (-s) * q) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by
        simp only [q]
        field_simp
        ring

private theorem ub_norm_factor_le {s r φ : ℝ} (hs : 0 < s) (hr : 1 ≤ r) :
    ‖(r : ℂ) * (1 - Complex.exp (-ubZeta s φ / r))‖ ≤ 2 * (s + |φ|) := by
  have hr0 : 0 < r := by linarith
  set w := -ubZeta s φ / r
  have hw : r * ‖w‖ ≤ s + |φ| := by
    simp only [w]
    rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr0.le,
      mul_div_cancel₀ _ hr0.ne']
    exact norm_ubZeta_le hs φ
  have h1 : ‖1 - Complex.exp w‖ ≤ 2 * ‖w‖ := by
    rw [norm_sub_rev]
    rcases le_or_gt ‖w‖ 1 with h | h
    · exact Complex.norm_exp_sub_one_le h
    · have he : ‖Complex.exp w‖ ≤ 1 := by
        rw [Complex.norm_exp, ub_div_re]
        exact Real.exp_le_one_iff.mpr (by have : 0 < s / r := by positivity
                                          linarith)
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one]
      linarith
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  nlinarith [mul_le_mul_of_nonneg_left h1 hr0.le]

private theorem ub_le_norm_factor {s r φ : ℝ} (hs : 0 < s) (hr : 1 ≤ r) :
    s * Real.exp (-s) ≤ ‖(r : ℂ) * (1 - Complex.exp (-ubZeta s φ / r))‖ := by
  have hr0 : 0 < r := by linarith
  have hx : 0 < s / r := by positivity
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have h1 : 1 - Real.exp (-(s / r)) ≤ ‖1 - Complex.exp (-ubZeta s φ / r)‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (Complex.exp (-ubZeta s φ / r))
    rwa [norm_one, Complex.norm_exp, ub_div_re] at h
  have h2 : s / r * Real.exp (-(s / r)) ≤ 1 - Real.exp (-(s / r)) := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (s / r))
      (Real.exp_pos (-(s / r))).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
    linarith
  have h3 : Real.exp (-s) ≤ Real.exp (-(s / r)) :=
    Real.exp_le_exp.mpr (by linarith [div_le_self hs.le hr])
  calc s * Real.exp (-s) ≤ s * Real.exp (-(s / r)) := mul_le_mul_of_nonneg_left h3 hs.le
    _ = r * (s / r * Real.exp (-(s / r))) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (h2.trans h1) hr0.le

/-- The prefactor `(r(1 − e^{−ζ/r}))^k`, for modes of either sign. -/
private theorem ub_norm_factor_zpow_le {s : ℝ} (hs : 0 < s) (k : ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r φ : ℝ, 1 ≤ r →
      ‖((r : ℂ) * (1 - Complex.exp (-ubZeta s φ / r))) ^ k‖ ≤
        C * (Real.exp (2 * φ) + Real.exp (-2 * φ)) := by
  have hexp (φ : ℝ) : Real.exp (2 * |φ|) ≤ Real.exp (2 * φ) + Real.exp (-2 * φ) := by
    rcases abs_cases φ with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]
      linarith [Real.exp_pos (-2 * φ)]
    · rw [h, show 2 * -φ = -2 * φ by ring]
      linarith [Real.exp_pos (2 * φ)]
  rcases le_total 0 k with hk | hk
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    refine ⟨n.factorial * Real.exp (2 * s), by positivity, fun r φ hr => ?_⟩
    rw [zpow_natCast, norm_pow]
    have hnn : 0 ≤ 2 * (s + |φ|) := by positivity
    have hf : (0 : ℝ) < n.factorial := by positivity
    have h := Real.pow_div_factorial_le_exp _ hnn n
    rw [div_le_iff₀ hf] at h
    calc _ ≤ (2 * (s + |φ|)) ^ n := pow_le_pow_left₀ (norm_nonneg _) (ub_norm_factor_le hs hr) n
      _ ≤ Real.exp (2 * (s + |φ|)) * n.factorial := h
      _ = n.factorial * Real.exp (2 * s) * Real.exp (2 * |φ|) := by
          rw [mul_add, Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hexp φ) (by positivity)
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hk)
    obtain rfl : k = -(n : ℤ) := by omega
    have hp : 0 < s * Real.exp (-s) := by positivity
    refine ⟨((s * Real.exp (-s)) ^ n)⁻¹, by positivity, fun r φ hr => ?_⟩
    rw [zpow_neg, zpow_natCast, norm_inv, norm_pow]
    have h1 : ((‖(r : ℂ) * (1 - Complex.exp (-ubZeta s φ / r))‖) ^ n)⁻¹ ≤
        ((s * Real.exp (-s)) ^ n)⁻¹ :=
      inv_anti₀ (pow_pos hp n) (pow_le_pow_left₀ hp.le (ub_le_norm_factor hs hr) n)
    have h2 : 1 ≤ Real.exp (2 * φ) + Real.exp (-2 * φ) :=
      (Real.one_le_exp (by positivity)).trans (hexp φ)
    exact h1.trans (le_mul_of_one_le_right (by positivity) h2)

/-- The rate of the Gaussian majorant. -/
@[expose] noncomputable def ubRate (t s : ℝ) : ℝ := 2 * t * Real.exp (-s) / π ^ 2

theorem ubRate_pos {t : ℝ} (ht : 0 < t) (s : ℝ) : 0 < ubRate t s := by
  unfold ubRate
  have := Real.pi_pos
  positivity

/-- The dominating function for the rescaled integrand. -/
theorem norm_ubScaled_le {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (k : ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r u φ : ℝ, 1 ≤ r → |φ| ≤ π * r →
      ‖ubScaled t s r k u φ‖ ≤ C * Real.exp (s * u) * ubMajorant (ubRate t s) φ := by
  obtain ⟨C, hC, h⟩ := ub_norm_factor_zpow_le hs k
  refine ⟨C * Real.exp (t * s ^ 2 / 2), by positivity, fun r u φ hr hφ => ?_⟩
  unfold ubScaled
  rw [norm_mul, norm_mul]
  have h3 : ‖Complex.exp (u * ubZeta s φ)‖ = Real.exp (s * u) := by
    rw [Complex.norm_exp, Complex.re_ofReal_mul, ubZeta_re, mul_comm]
  rw [h3]
  calc _ ≤ C * (Real.exp (2 * φ) + Real.exp (-2 * φ)) *
        (Real.exp (t * s ^ 2 / 2) * Real.exp (-(2 * t * Real.exp (-s) / π ^ 2) * φ ^ 2)) *
          Real.exp (s * u) := by
        gcongr
        · exact h r φ hr
        · exact ub_norm_exp_le ht hs hr hφ
    _ = _ := by
        unfold ubMajorant ubRate
        rw [Real.exp_add, Real.exp_add]
        ring

/-- **The κ-uniform bound** for the rescaled modes, over all of `ℤ` and for every integer mode. -/
theorem ubMode_bound {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (k : ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r → ∀ d : ℤ,
      |r ^ (k + 1) * ubMode (r ^ 2 * t) k d| ≤ C * Real.exp (s * ((d - r ^ 2 * t) / r)) := by
  obtain ⟨C, hC, h⟩ := norm_ubScaled_le ht hs k
  set g := ubMajorant (ubRate t s)
  have hg : Integrable g := integrable_ubMajorant (ubRate_pos ht s)
  refine ⟨(2 * π)⁻¹ * (C * ∫ φ, g φ), ?_, fun r hr d => ?_⟩
  · have : 0 ≤ ∫ φ, g φ := integral_nonneg (ubMajorant_nonneg (ubRate t s))
    have := Real.pi_pos
    positivity
  have hr0 : 0 < r := by linarith
  have hπ := Real.pi_pos
  set u := (d - r ^ 2 * t) / r
  have hle : -(π * r) ≤ π * r := by have := mul_pos hπ hr0; linarith
  have h1 : ‖∫ φ in (-(π * r))..(π * r), ubScaled t s r k u φ‖ ≤
      ∫ φ in (-(π * r))..(π * r), C * Real.exp (s * u) * g φ := by
    refine intervalIntegral.norm_integral_le_of_norm_le hle
      (Filter.Eventually.of_forall fun φ hφ => h r u φ hr ?_)
      ((hg.const_mul _).intervalIntegrable)
    exact abs_le.mpr ⟨hφ.1.le, hφ.2⟩
  have h2 : (∫ φ in (-(π * r))..(π * r), C * Real.exp (s * u) * g φ) ≤
      C * Real.exp (s * u) * ∫ φ, g φ := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hle]
    refine mul_le_mul_of_nonneg_left (setIntegral_le_integral hg
      (Filter.Eventually.of_forall fun φ => ubMajorant_nonneg _ φ)) (by positivity)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ubMode_scaled_eq_integral t k d hs hr0, norm_mul]
  have h0 : ‖(2 * π : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hπ.le]
    norm_num
  rw [h0]
  calc _ ≤ (2 * π)⁻¹ * (C * Real.exp (s * u) * ∫ φ, g φ) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    _ = _ := by ring

end KPZIdentification.RBM.UniformBound

end
