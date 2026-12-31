/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.DZ.Brownian.GaussianLyapunov

/-! # Admissible Lyapunov constants

Two regimes of `LyapunovStep θ γ ρ`:

* `lyapunovStep_upper`: for every `ρ ∈ (0, 1]` some threshold `θ` gives contraction `ρ`
  (the chance of staying above a high threshold);
* `lyapunovStep_lower`: for every level `h` some `ρ < 1` is a contraction for the threshold `-h`
  (the chance of staying above a low threshold is bounded away from `1` at each step). -/

public section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

namespace KPZIdentification.DZ.Brownian

/-- Exponential Markov bound for the upper Gaussian tail. -/
theorem gaussianReal_Ici_le_exp {σ2 : ℝ≥0} (hσ : (σ2 : ℝ) ≤ 1) (x : ℝ) :
    gaussianReal 0 σ2 (Ici x) ≤ ENNReal.ofReal (exp (-x + 1 / 2)) := by
  calc gaussianReal 0 σ2 (Ici x) = ∫⁻ w, (Ici x).indicator 1 w ∂gaussianReal 0 σ2 :=
        (lintegral_indicator_one measurableSet_Ici).symm
    _ ≤ ∫⁻ w, ENNReal.ofReal (exp (-x + w)) ∂gaussianReal 0 σ2 := by
        refine lintegral_mono fun w => ?_
        by_cases h : w ∈ Ici x
        · rw [indicator_of_mem h, Pi.one_apply, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (one_le_exp (by rw [mem_Ici] at h; linarith))
        · rw [indicator_of_notMem h]
          exact zero_le
    _ ≤ _ := lintegral_exp_gaussianReal_le (-x) hσ

/-- A uniform lower bound for the lower Gaussian tail, for variances in `[7/16, 1]`. -/
theorem gaussianReal_Ici_le_one_sub {σ2 : ℝ≥0} (h1 : (σ2 : ℝ) ≤ 1) (h0 : 7 / 16 ≤ (σ2 : ℝ))
    {x : ℝ} (hx : x ≤ 0) :
    gaussianReal 0 σ2 (Ici x) ≤ ENNReal.ofReal (1 - exp (-2 * (1 - x) ^ 2) / 3) := by
  set p : ℝ := exp (-2 * (1 - x) ^ 2) / 3 with hp
  have hp0 : 0 ≤ p := by positivity
  have hσ0 : (0 : ℝ) < σ2 := by linarith
  have hne : σ2 ≠ 0 := fun h => by rw [h] at hσ0; simp at hσ0
  have hlow : ENNReal.ofReal p ≤ gaussianReal 0 σ2 (Iio x) := by
    calc ENNReal.ofReal p = ∫⁻ _ in Ioo (x - 1) x, ENNReal.ofReal p := by
          rw [setLIntegral_const, Real.volume_Ioo, sub_sub_cancel, ENNReal.ofReal_one, mul_one]
      _ ≤ ∫⁻ w in Ioo (x - 1) x, gaussianPDF 0 σ2 w := by
          refine setLIntegral_mono' measurableSet_Ioo fun w hw => ?_
          rw [gaussianPDF_def]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [gaussianPDFReal_def]
          simp only [sub_zero]
          have hs : √(2 * π * σ2) ≤ 3 := by
            rw [Real.sqrt_le_iff]
            refine ⟨by norm_num, ?_⟩
            nlinarith [pi_le_four]
          have hs0 : 0 < √(2 * π * σ2) := Real.sqrt_pos.2 (by positivity)
          have hinv : 1 / 3 ≤ (√(2 * π * σ2))⁻¹ := by
            rw [← one_div]
            exact one_div_le_one_div_of_le hs0 hs
          have hw2 : w ^ 2 ≤ (1 - x) ^ 2 := by
            obtain ⟨hw1, hw2⟩ := hw
            nlinarith
          have hexp : exp (-2 * (1 - x) ^ 2) ≤ exp (-w ^ 2 / (2 * σ2)) := by
            refine exp_le_exp.2 ?_
            have : w ^ 2 / (2 * σ2) ≤ 2 * (1 - x) ^ 2 := by
              rw [div_le_iff₀ (by positivity)]
              nlinarith [sq_nonneg w]
            rw [neg_div]
            linarith
          rw [hp, div_eq_mul_one_div, mul_comm]
          exact mul_le_mul hinv hexp (by positivity) (by positivity)
      _ = gaussianReal 0 σ2 (Ioo (x - 1) x) := (gaussianReal_apply 0 hne _).symm
      _ ≤ gaussianReal 0 σ2 (Iio x) := measure_mono Ioo_subset_Iio_self
  rw [← compl_Iio, prob_compl_eq_one_sub measurableSet_Iio, ENNReal.ofReal_sub _ hp0,
    ENNReal.ofReal_one]
  exact tsub_le_tsub_left hlow 1

/-- Admissible constants, parametrized by the scale `A = exp (L / 4)`. -/
theorem lyapunovStep_of_scale {θ γ ρ κ q A : ℝ} (hA : 1 ≤ A) (hγ : 0 ≤ γ) (hκ : 0 < κ)
    (hκρ : κ ≤ ρ) (hAκ : exp (1 / 2) ≤ κ * A) (hρ1 : 1 - ρ ≤ (ρ - κ) * γ * A ^ 4)
    (hq : q + γ * (A ^ 3 * exp (1 / 2)) ≤ ρ)
    (htail : ∀ σ2 : ℝ≥0, (σ2 : ℝ) ≤ 1 → 7 / 16 ≤ (σ2 : ℝ) →
      gaussianReal 0 σ2 (Ici (θ - 3 * log A)) ≤ ENNReal.ofReal q) :
    LyapunovStep θ γ ρ := by
  have hA0 : 0 < A := by linarith
  set L : ℝ := 4 * log A with hL_def
  have hL : 0 ≤ L := by have := Real.log_nonneg hA; positivity
  have e1 : exp (L / 4) = A := by
    rw [hL_def, mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0), exp_log hA0]
  have e2 : exp L = A ^ 4 := by
    rw [hL_def, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, exp_natCast_mul, exp_log hA0]
  have e3 : exp (3 * L / 4 + 1 / 2) = A ^ 3 * exp (1 / 2) := by
    rw [exp_add, show 3 * L / 4 = ((3 : ℕ) : ℝ) * log A by rw [hL_def]; push_cast; ring,
      exp_natCast_mul, exp_log hA0]
  have h34 : θ - 3 * L / 4 = θ - 3 * log A := by rw [hL_def]; ring
  refine ⟨hγ, hκ.le.trans hκρ, fun r hr0 hr σ2 hσ v => ?_⟩
  exact lyapunov_step hL hγ hκ hκρ (by rw [e1]; exact hAκ) (by rw [e2]; exact hρ1)
    (by rw [e3]; exact hq) (fun σ2 h1 h0 => by rw [h34]; exact htail σ2 h1 h0) r hr0 hr σ2 hσ v

/-- **Upper regime.** Every contraction factor `ρ ∈ (0, 1]` is achieved by a high threshold. -/
theorem lyapunovStep_upper {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ θ γ : ℝ, 0 ≤ γ ∧ γ ≤ 1 ∧ LyapunovStep θ γ ρ := by
  have he : 1 ≤ exp (1 / 2 : ℝ) := one_le_exp (by norm_num)
  set A : ℝ := 4 * exp (1 / 2) / ρ ^ 2 with hA_def
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hρ2' : ρ ^ 2 ≤ 1 := by nlinarith
  have hA4 : 4 ≤ A := by
    rw [hA_def, le_div_iff₀ hρ2]
    nlinarith
  have hρA : 4 ≤ ρ * A := by
    rw [hA_def]
    field_simp
    nlinarith
  have hA0 : 0 < A := by linarith
  have hγ1 : 2 / (ρ * A ^ 4) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : ρ * A ^ 4 = (ρ * A) * A ^ 3 := by ring
    have : 1 ≤ A ^ 3 := one_le_pow₀ (by linarith)
    nlinarith
  refine ⟨3 * log A + 1 / 2 - log (ρ / 2), 2 / (ρ * A ^ 4), by positivity, hγ1, ?_⟩
  refine lyapunovStep_of_scale (κ := ρ / 2) (q := ρ / 2) (A := A) (by linarith) (by positivity)
    (by positivity) (by linarith) ?_ ?_ ?_ ?_
  · rw [hA_def]
    field_simp
    nlinarith
  · have : (ρ - ρ / 2) * (2 / (ρ * A ^ 4)) * A ^ 4 = 1 := by
      field_simp
      ring
    rw [this]
    linarith
  · have : 2 / (ρ * A ^ 4) * (A ^ 3 * exp (1 / 2)) = ρ / 2 := by
      rw [hA_def]
      field_simp
      ring
    rw [this]
    linarith
  · intro σ2 h1 _
    refine (gaussianReal_Ici_le_exp h1 _).trans (le_of_eq ?_)
    congr 1
    rw [show -(3 * log A + 1 / 2 - log (ρ / 2) - 3 * log A) + 1 / 2 = log (ρ / 2) by ring,
      exp_log (by positivity)]

/-- **Lower regime.** For every level `h`, the threshold `-h` has a contraction factor `ρ < 1`. -/
theorem lyapunovStep_lower (h : ℝ) :
    ∃ γ ρ : ℝ, 0 ≤ γ ∧ γ ≤ 1 ∧ ρ < 1 ∧ LyapunovStep (-h) γ ρ := by
  have he : 1 ≤ exp (1 / 2 : ℝ) := one_le_exp (by norm_num)
  set A : ℝ := 8 * exp (1 / 2) with hA_def
  have hA8 : 8 ≤ A := by rw [hA_def]; linarith
  set x0 : ℝ := -|h| - 3 * log A with hx0_def
  have hlogA : 0 ≤ log A := Real.log_nonneg (by linarith)
  have hx0 : x0 ≤ 0 := by have := abs_nonneg h; linarith
  set p : ℝ := exp (-2 * (1 - x0) ^ 2) / 3 with hp_def
  have hp0 : 0 < p := by positivity
  have hp1 : p ≤ 1 / 3 := by
    rw [hp_def, div_le_div_iff_of_pos_right (by norm_num)]
    exact exp_le_one_iff.2 (by nlinarith)
  have hden : 1 ≤ A ^ 3 * exp (1 / 2) := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith)) he
  set γ : ℝ := p / 2 / (A ^ 3 * exp (1 / 2)) with hγ_def
  have hγ0 : 0 ≤ γ := by positivity
  have hγA : γ * (A ^ 3 * exp (1 / 2)) = p / 2 := by
    rw [hγ_def]
    field_simp
  have hγA4 : γ * A ^ 4 = 4 * p := by
    rw [hγ_def, hA_def]
    field_simp
    ring
  refine ⟨γ, 1 - p / 2, hγ0, ?_, by linarith, ?_⟩
  · rw [hγ_def, div_le_one (by positivity)]
    linarith
  refine lyapunovStep_of_scale (κ := 1 / 4) (q := 1 - p) (A := A) (by linarith) hγ0 (by norm_num)
    (by linarith) (by rw [hA_def]; linarith) ?_ (by rw [hγA]; linarith) ?_
  · have : (1 - p / 2 - 1 / 4) * γ * A ^ 4 = (1 - p / 2 - 1 / 4) * (4 * p) := by
      rw [← hγA4]
      ring
    rw [this]
    nlinarith
  · intro σ2 h1 h0
    calc gaussianReal 0 σ2 (Ici (-h - 3 * log A)) ≤ gaussianReal 0 σ2 (Ici x0) :=
          measure_mono (Ici_subset_Ici.2 (by rw [hx0_def]; linarith [le_abs_self h]))
      _ ≤ _ := gaussianReal_Ici_le_one_sub h1 h0 hx0

end KPZIdentification.DZ.Brownian
