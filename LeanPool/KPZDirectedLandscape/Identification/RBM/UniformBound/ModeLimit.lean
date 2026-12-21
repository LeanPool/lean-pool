/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.UniformBound.ModeBound
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pointwise limits of the rescaled TASEP modes

If `r_n → ∞` and `(d_n − r_n²t)/r_n → u`, then `r_n^{k+1} ubMode (r_n²t) k d_n` converges to
`ubLimitMode t s k u = (2π)^{−1} ∫ ζ^k e^{tζ²/2 + uζ} dφ`, `ζ = s − iφ`, for every integer mode `k`
(`tendsto_ubMode`). The dominating function is the one of `ModeBound`.
-/

public section

open Filter MeasureTheory Set
open scoped Real Topology

namespace KPZIdentification.RBM.UniformBound

/-- The limit integrand `ζ^k e^{tζ²/2} e^{uζ}`. -/
@[expose] noncomputable def ubLimitIntegrand (t s : ℝ) (k : ℤ) (u φ : ℝ) : ℂ :=
  ubZeta s φ ^ k * Complex.exp (t * (ubZeta s φ ^ 2 / 2)) * Complex.exp (u * ubZeta s φ)

/-- The limit mode, as an integral over the line `Re ζ = s`. -/
@[expose] noncomputable def ubLimitMode (t s : ℝ) (k : ℤ) (u : ℝ) : ℂ :=
  (2 * π : ℂ)⁻¹ * ∫ φ, ubLimitIntegrand t s k u φ

theorem ubZeta_ne_zero {s : ℝ} (hs : 0 < s) (φ : ℝ) : ubZeta s φ ≠ 0 := fun h => by
  have := congrArg Complex.re h
  rw [ubZeta_re, Complex.zero_re] at this
  exact hs.ne' this

private theorem ub_tendsto_norm_div {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) (ζ : ℂ) :
    Tendsto (fun n => ‖-ζ / (r n : ℂ)‖) atTop (𝓝 0) := by
  refine (hr.const_div_atTop ‖ζ‖).congr' ((hr.eventually_gt_atTop 0).mono fun n hn => ?_)
  dsimp only
  rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hn.le]

private theorem ub_norm_div {r : ℝ} (hr : 0 < r) (ζ : ℂ) : ‖-ζ / (r : ℂ)‖ = ‖ζ‖ / r := by
  rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.le]

/-- `r (1 − e^{−ζ/r}) → ζ`. -/
private theorem ub_tendsto_factor {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) (ζ : ℂ) :
    Tendsto (fun n => (r n : ℂ) * (1 - Complex.exp (-ζ / r n))) atTop (𝓝 ζ) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_
    (hr.const_div_atTop (‖ζ‖ ^ 2))
  filter_upwards [hr.eventually_gt_atTop 0,
    (ub_tendsto_norm_div hr ζ).eventually_le_const zero_lt_one] with n hn hw
  have hr' : (r n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn.ne'
  have hb := Complex.norm_exp_sub_one_sub_id_le hw
  rw [show (r n : ℂ) * (1 - Complex.exp (-ζ / r n)) - ζ =
    -((r n : ℂ) * (Complex.exp (-ζ / r n) - 1 - -ζ / r n)) by field_simp; ring,
    norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hn.le]
  refine (mul_le_mul_of_nonneg_left hb hn.le).trans (le_of_eq ?_)
  rw [ub_norm_div hn]
  field_simp

/-- `r² (e^{−ζ/r} − 1 + ζ/r) → ζ²/2`. -/
private theorem ub_tendsto_exponent {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) (ζ : ℂ) :
    Tendsto (fun n => (r n : ℂ) ^ 2 * (Complex.exp (-ζ / r n) - 1 + ζ / r n)) atTop
      (𝓝 (ζ ^ 2 / 2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_
    (hr.const_div_atTop (‖ζ‖ ^ 3))
  filter_upwards [hr.eventually_gt_atTop 0,
    (ub_tendsto_norm_div hr ζ).eventually_le_const zero_lt_one] with n hn hw
  have hr' : (r n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn.ne'
  have hb := Complex.exp_bound hw (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
    zero_add, Nat.cast_one, div_one, Nat.mul_one, Nat.succ_eq_add_one] at hb
  rw [show (r n : ℂ) ^ 2 * (Complex.exp (-ζ / r n) - 1 + ζ / r n) - ζ ^ 2 / 2 =
    (r n : ℂ) ^ 2 * (Complex.exp (-ζ / r n) - (1 + -ζ / r n + (-ζ / r n) ^ 2 / 2)) by
      field_simp; ring,
    norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hn.le]
  have hb' : ‖Complex.exp (-ζ / r n) - (1 + -ζ / r n + (-ζ / r n) ^ 2 / 2)‖ ≤
      ‖-ζ / (r n : ℂ)‖ ^ 3 := by
    refine le_trans (by simpa using hb) (mul_le_of_le_one_right (by positivity) ?_)
    norm_num
  refine (mul_le_mul_of_nonneg_left hb' (by positivity)).trans (le_of_eq ?_)
  rw [ub_norm_div hn]
  field_simp

private theorem ub_tendsto_scaled (t : ℝ) {s : ℝ} (hs : 0 < s) {r u : ℕ → ℝ} {u₀ : ℝ}
    (hr : Tendsto r atTop atTop) (hu : Tendsto u atTop (𝓝 u₀)) (k : ℤ) (φ : ℝ) :
    Tendsto (fun n => ubScaled t s (r n) k (u n) φ) atTop (𝓝 (ubLimitIntegrand t s k u₀ φ)) := by
  unfold ubScaled ubLimitIntegrand
  have h1 := (ub_tendsto_factor hr (ubZeta s φ)).zpow₀ k (Or.inl (ubZeta_ne_zero hs φ))
  have h2 := (ub_tendsto_exponent hr (ubZeta s φ)).const_mul (t : ℂ)
  have h3 := ((Complex.continuous_ofReal.tendsto u₀).comp hu).mul_const (ubZeta s φ)
  refine (h1.mul ((Complex.continuous_exp.tendsto _).comp (h2.congr fun n => ?_))).mul
    ((Complex.continuous_exp.tendsto _).comp h3)
  ring

theorem continuous_ubZeta (s : ℝ) : Continuous (ubZeta s) := by
  unfold ubZeta
  fun_prop

private theorem ub_one_sub_exp_ne {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (φ : ℝ) :
    (r : ℂ) * (1 - Complex.exp (-ubZeta s φ / r)) ≠ 0 := by
  refine mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') fun h => ?_
  have h1 := congrArg norm (sub_eq_zero.mp h)
  rw [norm_one, Complex.norm_exp, Complex.div_ofReal_re, Complex.neg_re, ubZeta_re] at h1
  have : 0 < s / r := by positivity
  have h2 := Real.exp_lt_one_iff.mpr (show -s / r < 0 by rw [neg_div]; linarith)
  linarith

theorem continuous_ubScaled (t : ℝ) {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (k : ℤ) (u : ℝ) :
    Continuous (ubScaled t s r k u) := by
  have hz := continuous_ubZeta s
  unfold ubScaled
  refine ((Continuous.zpow₀ (by fun_prop) k fun φ => Or.inl (ub_one_sub_exp_ne hs hr φ)).mul
    (by fun_prop)).mul (by fun_prop)

/-- Pointwise limit of the rescaled modes, for every integer mode. -/
theorem tendsto_ubMode {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (k : ℤ) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {d : ℕ → ℤ} {u : ℝ}
    (hd : Tendsto (fun n => ((d n : ℝ) - r n ^ 2 * t) / r n) atTop (𝓝 u)) :
    Tendsto (fun n => ((r n ^ (k + 1) * ubMode (r n ^ 2 * t) k (d n) : ℝ) : ℂ)) atTop
      (𝓝 (ubLimitMode t s k u)) := by
  obtain ⟨C, hC, h⟩ := norm_ubScaled_le ht hs k
  let U : ℕ → ℝ := fun n => ((d n : ℝ) - r n ^ 2 * t) / r n
  let D : ℕ → Set ℝ := fun n => Ioc (-(π * r n)) (π * r n)
  have hπ := Real.pi_pos
  have hmain : Tendsto (fun n => ∫ φ, (D n).indicator (ubScaled t s (r n) k (U n)) φ) atTop
      (𝓝 (∫ φ, ubLimitIntegrand t s k u φ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun φ => C * Real.exp (s * (u + 1)) * ubMajorant (ubRate t s) φ) ?_ ?_
      ((integrable_ubMajorant (ubRate_pos ht s)).const_mul _) ?_
    · filter_upwards [hr.eventually_gt_atTop 0] with n hn
      exact (continuous_ubScaled t hs hn k _).aestronglyMeasurable.indicator measurableSet_Ioc
    · filter_upwards [hr.eventually_ge_atTop 1, hd.eventually_le_const (lt_add_one u)]
        with n hn hun
      refine Eventually.of_forall fun φ => ?_
      by_cases hφ : φ ∈ D n
      · rw [indicator_of_mem hφ]
        refine (h (r n) (U n) φ hn (abs_le.mpr ⟨hφ.1.le, hφ.2⟩)).trans ?_
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left hun hs.le)) hC) (ubMajorant_nonneg _ φ)
      · rw [indicator_of_notMem hφ, norm_zero]
        exact mul_nonneg (by positivity) (ubMajorant_nonneg _ φ)
    · refine Eventually.of_forall fun φ => ?_
      refine (ub_tendsto_scaled t hs hr hd k φ).congr' ?_
      filter_upwards [hr.eventually_gt_atTop (|φ| / π)] with n hn
      rw [div_lt_iff₀ hπ, mul_comm] at hn
      rw [indicator_of_mem]
      exact ⟨(abs_lt.mp hn).1, (abs_lt.mp hn).2.le⟩
  refine (hmain.const_mul (2 * π : ℂ)⁻¹).congr' ?_
  filter_upwards [hr.eventually_gt_atTop 0] with n hn
  have hle : -(π * r n) ≤ π * r n := by have := mul_pos hπ hn; linarith
  rw [ubMode_scaled_eq_integral t k (d n) hs hn, intervalIntegral.integral_of_le hle,
    integral_indicator measurableSet_Ioc]

end KPZIdentification.RBM.UniformBound

end
