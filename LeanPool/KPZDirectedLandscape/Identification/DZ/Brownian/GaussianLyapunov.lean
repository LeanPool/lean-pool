/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # One-step Lyapunov bounds for dyadic Brownian chains

For the normalized dyadic values `V = B(t) / √t` of a standard Brownian motion, passing from a time
`τ` to a time `T ≥ 2τ` gives `V_T = r V_τ + w` with `r = √(τ/T) ≤ 3/4` and `w ~ N(0, 1 - r²)`
independent of the past. This file proves the one-step inequality

`E[1{θ ≤ r v + w} F(r v + w)] ≤ ρ F(v)`,   `F(v) = 1 + γ e^v`,

in two regimes: for an upper threshold `θ` with any prescribed small `ρ`
(`lyapunov_upper`), and for a lower threshold `θ = -h` with some `ρ < 1` (`lyapunov_lower`).
They replace the stochastic-domination Claim in the proof of [DZ, Lemma 4.5]. -/

public section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

namespace KPZIdentification.DZ.Brownian

/-- The Gaussian exponential moment `E e^{c + w} = e^{c + σ²/2}`, bounded for `σ² ≤ 1`. -/
theorem lintegral_exp_gaussianReal_le (c : ℝ) {σ2 : ℝ≥0} (hσ : (σ2 : ℝ) ≤ 1) :
    ∫⁻ w, ENNReal.ofReal (exp (c + w)) ∂gaussianReal 0 σ2 ≤ ENNReal.ofReal (exp (c + 1 / 2)) := by
  have hint : Integrable (fun w => exp (c + w)) (gaussianReal 0 σ2) := by
    have h := (integrable_exp_mul_gaussianReal (μ := 0) (v := σ2) 1).const_mul (exp c)
    refine h.congr (ae_of_all _ fun w => ?_)
    simp only [one_mul, ← exp_add]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun w => (exp_pos _).le)]
  apply ENNReal.ofReal_le_ofReal
  have hm := congrFun (mgf_id_gaussianReal (μ := 0) (v := σ2)) 1
  simp only [mgf, id, one_mul, zero_add, one_pow, mul_one] at hm
  calc ∫ w, exp (c + w) ∂gaussianReal 0 σ2 = exp c * ∫ w, exp w ∂gaussianReal 0 σ2 := by
        rw [← integral_const_mul]
        simp only [← exp_add]
    _ = exp (c + σ2 / 2) := by rw [hm, exp_add]
    _ ≤ exp (c + 1 / 2) := exp_le_exp.2 (by linarith)

/-- **Core one-step Lyapunov inequality.** -/
theorem lyapunov_step {θ L γ ρ κ q : ℝ} (hL : 0 ≤ L) (hγ : 0 ≤ γ) (hκ : 0 < κ)
    (hκρ : κ ≤ ρ) (hLκ : exp (1 / 2) ≤ κ * exp (L / 4))
    (hρ1 : 1 - ρ ≤ (ρ - κ) * γ * exp L) (hq : q + γ * exp (3 * L / 4 + 1 / 2) ≤ ρ)
    (htail : ∀ σ2 : ℝ≥0, (σ2 : ℝ) ≤ 1 → 7 / 16 ≤ (σ2 : ℝ) →
      gaussianReal 0 σ2 (Ici (θ - 3 * L / 4)) ≤ ENNReal.ofReal q)
    (r : ℝ) (hr0 : 0 ≤ r) (hr : r ≤ 3 / 4) (σ2 : ℝ≥0) (hσ : (σ2 : ℝ) = 1 - r ^ 2) (v : ℝ) :
    ∫⁻ w, (Ici θ).indicator 1 (r * v + w) * ENNReal.ofReal (1 + γ * exp (r * v + w))
      ∂gaussianReal 0 σ2 ≤ ENNReal.ofReal (ρ * (1 + γ * exp v)) := by
  have hσ1 : (σ2 : ℝ) ≤ 1 := by rw [hσ]; nlinarith
  have hσ0 : 7 / 16 ≤ (σ2 : ℝ) := by rw [hσ]; nlinarith
  have hρ : 0 ≤ ρ := hκ.le.trans hκρ
  -- Split the Lyapunov weight into the indicator and the exponential part.
  have hpt (w : ℝ) : (Ici θ).indicator 1 (r * v + w) * ENNReal.ofReal (1 + γ * exp (r * v + w)) ≤
      (Ici (θ - r * v)).indicator 1 w + ENNReal.ofReal γ * ENNReal.ofReal (exp (r * v + w)) := by
    have hind : (Ici θ).indicator (1 : ℝ → ℝ≥0∞) (r * v + w) =
        (Ici (θ - r * v)).indicator 1 w := by
      by_cases h : θ ≤ r * v + w
      · rw [indicator_of_mem (show r * v + w ∈ Ici θ from h),
          indicator_of_mem (show w ∈ Ici (θ - r * v) from by simp only [mem_Ici]; linarith)]
        rfl
      · rw [indicator_of_notMem (show r * v + w ∉ Ici θ from h),
          indicator_of_notMem (show w ∉ Ici (θ - r * v) from by
            simp only [mem_Ici, not_le] at h ⊢; linarith)]
    rw [hind, ENNReal.ofReal_add zero_le_one (mul_nonneg hγ (exp_pos _).le),
      ENNReal.ofReal_one, ENNReal.ofReal_mul hγ, mul_add, mul_one]
    refine add_le_add le_rfl (mul_le_of_le_one_left' ?_)
    unfold indicator
    split_ifs <;> simp
  have hexp := lintegral_exp_gaussianReal_le (r * v) hσ1
  have hmeas : Measurable (fun w : ℝ => ENNReal.ofReal γ * ENNReal.ofReal (exp (r * v + w))) := by
    fun_prop
  have hsplit : ∫⁻ w, (Ici θ).indicator 1 (r * v + w) * ENNReal.ofReal (1 + γ * exp (r * v + w))
      ∂gaussianReal 0 σ2 ≤
      gaussianReal 0 σ2 (Ici (θ - r * v)) + ENNReal.ofReal (γ * exp (r * v + 1 / 2)) := by
    calc _ ≤ ∫⁻ w, ((Ici (θ - r * v)).indicator 1 w +
            ENNReal.ofReal γ * ENNReal.ofReal (exp (r * v + w))) ∂gaussianReal 0 σ2 :=
          lintegral_mono hpt
      _ = gaussianReal 0 σ2 (Ici (θ - r * v)) +
            ENNReal.ofReal γ * ∫⁻ w, ENNReal.ofReal (exp (r * v + w)) ∂gaussianReal 0 σ2 := by
          rw [lintegral_add_right _ hmeas, lintegral_indicator_one measurableSet_Ici,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ gaussianReal 0 σ2 (Ici (θ - r * v)) + ENNReal.ofReal (γ * exp (r * v + 1 / 2)) := by
          rw [ENNReal.ofReal_mul hγ]
          gcongr
  refine hsplit.trans ?_
  rcases le_or_gt L v with hv | hv
  · -- Large `v`: the exponential weight contracts.
    have hrv : r * v ≤ 3 / 4 * v := mul_le_mul_of_nonneg_right hr (hL.trans hv)
    have hev : exp (r * v + 1 / 2) ≤ κ * exp v := by
      calc exp (r * v + 1 / 2) ≤ exp (3 / 4 * v + 1 / 2) := exp_le_exp.2 (by linarith)
        _ = exp (1 / 2) * exp v / exp (v / 4) := by
            rw [← exp_add, ← exp_sub]
            congr 1
            ring
        _ ≤ κ * exp (L / 4) * exp v / exp (v / 4) := by gcongr
        _ ≤ κ * exp (v / 4) * exp v / exp (v / 4) := by gcongr
        _ = κ * exp v := by field_simp
    have hP1 : gaussianReal 0 σ2 (Ici (θ - r * v)) ≤ 1 := prob_le_one
    have heL : exp L ≤ exp v := exp_le_exp.2 hv
    calc gaussianReal 0 σ2 (Ici (θ - r * v)) + ENNReal.ofReal (γ * exp (r * v + 1 / 2))
        ≤ 1 + ENNReal.ofReal (γ * (κ * exp v)) := by
          gcongr
      _ = ENNReal.ofReal (1 + γ * (κ * exp v)) := by
          rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
      _ ≤ ENNReal.ofReal (ρ * (1 + γ * exp v)) := by
          apply ENNReal.ofReal_le_ofReal
          have h1 : (ρ - κ) * γ * exp L ≤ (ρ - κ) * γ * exp v :=
            mul_le_mul_of_nonneg_left heL (mul_nonneg (by linarith) hγ)
          nlinarith
  · -- Small `v`: the tail of the Gaussian increment is small.
    have hrv : r * v ≤ 3 * L / 4 := by
      rcases le_or_gt 0 v with h0 | h0
      · nlinarith
      · nlinarith
    have htl := htail σ2 hσ1 hσ0
    have hmono : gaussianReal 0 σ2 (Ici (θ - r * v)) ≤ gaussianReal 0 σ2 (Ici (θ - 3 * L / 4)) :=
      measure_mono (Ici_subset_Ici.2 (by linarith))
    have hγe : γ * exp (r * v + 1 / 2) ≤ γ * exp (3 * L / 4 + 1 / 2) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) hγ
    have hq0 : 0 ≤ q := by
      by_contra hneg
      have := htl
      rw [ENNReal.ofReal_of_nonpos (by linarith)] at this
      have hpos : 0 < gaussianReal 0 σ2 (Ici (θ - 3 * L / 4)) := by
        have hne : (σ2 : ℝ≥0) ≠ 0 := by
          intro h0
          rw [h0] at hσ0
          norm_num at hσ0
        have hac := gaussianReal_absolutelyContinuous' (μ := 0) hne
        apply pos_iff_ne_zero.2
        intro hz
        have := hac hz
        rw [Real.volume_Ici] at this
        exact ENNReal.top_ne_zero this
      exact hpos.ne' (nonpos_iff_eq_zero.1 this)
    calc gaussianReal 0 σ2 (Ici (θ - r * v)) + ENNReal.ofReal (γ * exp (r * v + 1 / 2))
        ≤ ENNReal.ofReal q + ENNReal.ofReal (γ * exp (3 * L / 4 + 1 / 2)) := by
          gcongr
          exact hmono.trans htl
      _ = ENNReal.ofReal (q + γ * exp (3 * L / 4 + 1 / 2)) :=
          (ENNReal.ofReal_add hq0 (by positivity)).symm
      _ ≤ ENNReal.ofReal (ρ * (1 + γ * exp v)) := by
          apply ENNReal.ofReal_le_ofReal
          have : 0 ≤ ρ * (γ * exp v) := by positivity
          nlinarith

/-- The one-step Lyapunov property for threshold `θ`, weight `γ` and contraction factor `ρ`. -/
@[expose] def LyapunovStep (θ γ ρ : ℝ) : Prop :=
  0 ≤ γ ∧ 0 ≤ ρ ∧ ∀ r : ℝ, 0 ≤ r → r ≤ 3 / 4 → ∀ σ2 : ℝ≥0, (σ2 : ℝ) = 1 - r ^ 2 → ∀ v : ℝ,
    ∫⁻ w, (Ici θ).indicator 1 (r * v + w) * ENNReal.ofReal (1 + γ * exp (r * v + w))
      ∂gaussianReal 0 σ2 ≤ ENNReal.ofReal (ρ * (1 + γ * exp v))

end KPZIdentification.DZ.Brownian
