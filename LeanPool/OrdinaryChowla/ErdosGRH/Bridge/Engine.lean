/-
Copyright (c) 2026 Rahil Banthia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rahil Banthia
-/
/-
Adapted from anotb/grh-bridge-lean, revision ab0e8163e21bc233c03754a61094256d8d1bb962.
Modified for Lean modules. The contour shift below now takes generic regular-part bounds.
-/

module

public import LeanPool.OrdinaryChowla.ErdosGRH.Bridge.LogDeriv
public import LeanPool.OrdinaryChowla.ErdosGRH.Bridge.MainTerm
public import LeanPool.OrdinaryChowla.ErdosGRH.Bridge.Kernel
public import LeanPool.OrdinaryChowla.ErdosGRH.Bridge.ContourShift
public import LeanPool.OrdinaryChowla.ErdosGRH.Bridge.VerticalBound
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The engine: averaged sums from any `BridgeInput`

On `re s = 2`: `L(a, s) = ρ/(s-1) - logDeriv E s` (`BridgeInput.hasSum`), so
`(ψ₁(x+h) - ψ₁(x))/h = ρ (x - 1 + h/2) - (1/2π) ∫_{(2)} logDeriv E · K`. Move the second integral
to `re s = 1/2 + δ` (holomorphic there under GRH) and bound it there:
`(1/2π) · 20 · 144/δ² · X^{1/2+δ} · log(M(X/h+5)) · log(X/h+5)` with `X = x + h`.
Fixing `δ` gives the ε-loss bridge; `δ ≍ 1/log x` gives `√x (log qx)^4`.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology

namespace ErdosGRH

variable {a : ℕ → ℂ} {E : ℂ → ℂ} {ρ : ℂ} {M : ℝ}

/-- `‖s‖² ≥ 1/4 + (im s)²` for `re s ≥ 1/2`. -/
theorem quarter_add_sq_le_norm_sq {s : ℂ} (hs : 1 / 2 ≤ s.re) : 1 / 4 + s.im ^ 2 ≤ ‖s‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  nlinarith

/-- Data needed to shift the *regular* part of the Perron integrand.
The pole can be evaluated separately even when a frequency moves it away from one. -/
structure RegularBound (G : ℂ → ℂ) (M : ℝ) : Prop where
  one_le_M : 1 ≤ M
  holomorphic : ∀ {s : ℂ}, 1 / 2 < s.re → DifferentiableAt ℂ G s
  bound : ∀ {δ σ : ℝ}, 0 < δ → δ ≤ 1 / 2 → 1 / 2 + δ ≤ σ → σ ≤ 2 →
    ∀ t : ℝ, ‖G (σ + t * I)‖ ≤ 144 / δ ^ 2 * Real.log (M * (|t| + 5))

theorem BridgeInput.regular (hI : BridgeInput a E ρ M) : RegularBound (logDeriv E) M where
  one_le_M := hI.one_le_M
  holomorphic := hI.differentiableAt_logDeriv
  bound := hI.norm_logDeriv_le

variable {G : ℂ → ℂ}

/-- The integrand `G · K` on a strip `σ₀ ≤ re s ≤ 2`, uniformly. -/
theorem RegularBound.norm_logDeriv_kernel_le (hI : RegularBound G M) {x h σ₀ : ℝ} (hx : 0 < x)
    (hh : 0 < h) (hσ₀ : 1 / 2 < σ₀) {s : ℂ} (hs1 : σ₀ ≤ s.re) (hs2 : s.re ≤ 2) :
    ‖G s * kernel x h s‖ ≤ 144 / (min (σ₀ - 1 / 2) (1 / 2)) ^ 2 *
      Real.log (M * (|s.im| + 5)) * (2 * (1 + x + h) ^ 3 / (h * (1 / 4 + s.im ^ 2))) := by
  set δ₀ := min (σ₀ - 1 / 2) (1 / 2) with hδ₀
  have hδ₀pos : 0 < δ₀ := lt_min (by linarith) (by norm_num)
  have hδ₀2 : δ₀ ≤ 1 / 2 := min_le_right _ _
  have hδ₀σ : δ₀ ≤ σ₀ - 1 / 2 := min_le_left _ _
  have hM := hI.one_le_M
  have hL := hI.bound hδ₀pos hδ₀2 (σ := s.re) (by linarith) hs2 s.im
  rw [Complex.re_add_im] at hL
  have hre0 : 0 < s.re := by linarith
  have hK := norm_kernel_le' hx hh hre0
  have hpow : (x + h) ^ (s.re + 1) ≤ (1 + x + h) ^ 3 := by
    calc (x + h) ^ (s.re + 1) ≤ (1 + x + h) ^ (s.re + 1) :=
          Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
      _ ≤ (1 + x + h) ^ (3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = (1 + x + h) ^ 3 := by norm_cast
  have hnorm : 1 / 4 + s.im ^ 2 ≤ ‖s‖ ^ 2 := quarter_add_sq_le_norm_sq (by linarith)
  have hK2 : ‖kernel x h s‖ ≤ 2 * (1 + x + h) ^ 3 / (h * (1 / 4 + s.im ^ 2)) := by
    calc ‖kernel x h s‖ ≤ 2 * (x + h) ^ (s.re + 1) / (h * ‖s‖ ^ 2) := hK
      _ ≤ 2 * (1 + x + h) ^ 3 / (h * (1 / 4 + s.im ^ 2)) := by
        apply div_le_div₀ (by positivity) (by linarith) (by positivity)
        exact mul_le_mul_of_nonneg_left hnorm hh.le
  have hlog0 : 0 ≤ Real.log (M * (|s.im| + 5)) := by
    apply Real.log_nonneg
    have := abs_nonneg s.im
    nlinarith
  rw [norm_mul]
  calc ‖G s‖ * ‖kernel x h s‖
      ≤ (144 / δ₀ ^ 2 * Real.log (M * (|s.im| + 5))) *
          (2 * (1 + x + h) ^ 3 / (h * (1 / 4 + s.im ^ 2))) :=
        mul_le_mul hL hK2 (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem RegularBound.continuous_line (hI : RegularBound G M) {x h σ : ℝ} (hx : 0 < x)
    (hh : 0 < h) (hσ : 1 / 2 < σ) :
    Continuous (fun t : ℝ ↦ G (σ + t * I) * kernel x h (σ + t * I)) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hre : ((σ : ℂ) + t * I).re = σ := by simp
  have hc : ContinuousAt (fun t : ℝ ↦ (σ : ℂ) + t * I) t := by fun_prop
  have h1 := (hI.holomorphic (s := σ + t * I) (by rw [hre]; exact hσ)).continuousAt
  have h2 := (differentiableAt_kernel hx hh (s := σ + t * I) (by rw [hre]; linarith)).continuousAt
  exact (h1.comp_of_eq hc rfl).mul (h2.comp_of_eq hc rfl)

theorem RegularBound.integrable_line (hI : RegularBound G M) {x h σ : ℝ} (hx : 0 < x)
    (hh : 0 < h) (hσ : 1 / 2 < σ) (hσ2 : σ ≤ 2) :
    Integrable (fun t : ℝ ↦ G (σ + t * I) * kernel x h (σ + t * I)) := by
  set C₀ := 144 / (min (σ - 1 / 2) (1 / 2)) ^ 2 * (2 * (1 + x + h) ^ 3 / h) with hC₀
  refine ((integrable_log_div_sq hI.one_le_M).const_mul C₀).mono'
    (hI.continuous_line hx hh hσ).aestronglyMeasurable (Filter.Eventually.of_forall (fun t ↦ ?_))
  have hre : ((σ : ℂ) + t * I).re = σ := by simp
  have him : ((σ : ℂ) + t * I).im = t := by simp
  have hb := hI.norm_logDeriv_kernel_le hx hh hσ (s := σ + t * I) (by rw [hre])
    (by rw [hre]; exact hσ2)
  rw [him] at hb
  calc ‖G (σ + t * I) * kernel x h (σ + t * I)‖ ≤ _ := hb
    _ = C₀ * (Real.log (M * (|t| + 5)) / (1 / 4 + t ^ 2)) := by
      rw [hC₀]
      have : 0 < 1 / 4 + t ^ 2 := by positivity
      field_simp

/-- `(ψ₁(x+h) - ψ₁(x))/h = ρ (x - 1 + h/2) - (1/2π) ∫_{(2)} logDeriv E · K`. -/
theorem BridgeInput.psi1_diff_eq (hI : BridgeInput a E ρ M) {x h : ℝ} (hx : 1 ≤ x) (hh : 0 < h) :
    (psi1 a (x + h) - psi1 a x) / h =
      ρ * ((x - 1 + h / 2 : ℝ) : ℂ) -
        (1 / (2 * Real.pi)) • ∫ t : ℝ, logDeriv E (2 + t * I) * kernel x h (2 + t * I) := by
  have hx0 : 0 < x := by linarith
  rw [psi1_diff_eq_integral hI.coeff_le hx0 hh]
  have hLS : ∀ t : ℝ, LSeries a (2 + t * I) =
      ρ / ((2 : ℂ) + t * I - 1) - logDeriv E (2 + t * I) := by
    intro t
    exact (hI.hasSum (2 + t * I) (by simp)).LSeries_eq
  have hpt : ∀ t : ℝ, LSeries a (2 + t * I) * kernel x h (2 + t * I) =
      ρ * (kernel x h (2 + t * I) / ((2 : ℂ) + t * I - 1)) -
        logDeriv E (2 + t * I) * kernel x h (2 + t * I) := by
    intro t
    rw [hLS t]
    ring
  -- integrability of the two pieces
  have hint2 : Integrable (fun t : ℝ ↦ logDeriv E (2 + t * I) * kernel x h (2 + t * I)) := by
    have h := hI.regular.integrable_line hx0 hh (σ := 2) (by norm_num) le_rfl
    simpa using h
  have hint1 : Integrable (fun t : ℝ ↦ ρ * (kernel x h (2 + t * I) / ((2 : ℂ) + t * I - 1))) := by
    refine Integrable.const_mul ?_ ρ
    have hcont : Continuous (fun t : ℝ ↦ kernel x h (2 + t * I) / ((2 : ℂ) + t * I - 1)) := by
      rw [continuous_iff_continuousAt]
      intro t
      have hc : ContinuousAt (fun t : ℝ ↦ (2 : ℂ) + t * I) t := by fun_prop
      have hk := (differentiableAt_kernel hx0 hh (s := 2 + t * I) (by simp)).continuousAt
      refine (hk.comp_of_eq hc rfl).div (by fun_prop) ?_
      exact ne_zero_of_re_pos (by simp)
    refine ((integrable_inv_one_add_sq).const_mul (2 * (x + h) ^ (3 : ℝ) / h)).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall (fun t ↦ ?_))
    have hre : ((2 : ℂ) + t * I).re = 2 := by simp
    have hK := norm_kernel_le' hx0 hh (s := 2 + t * I) (by rw [hre]; norm_num)
    rw [hre] at hK
    have hs1 : 1 ≤ ‖(2 : ℂ) + t * I - 1‖ := by
      have h := norm_sub_one_ge (σ := 2) (t := t) le_rfl
      simpa using h
    have hnorm : 1 + t ^ 2 ≤ ‖(2 : ℂ) + t * I‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp
      nlinarith [sq_nonneg t]
    rw [norm_div]
    have hk0 := norm_nonneg (kernel x h (2 + t * I))
    calc ‖kernel x h (2 + t * I)‖ / ‖(2 : ℂ) + t * I - 1‖ ≤ ‖kernel x h (2 + t * I)‖ :=
          div_le_self hk0 hs1
      _ ≤ 2 * (x + h) ^ ((2 : ℝ) + 1) / (h * ‖(2 : ℂ) + t * I‖ ^ 2) := hK
      _ ≤ 2 * (x + h) ^ (3 : ℝ) / (h * (1 + t ^ 2)) := by
          rw [show (2 : ℝ) + 1 = 3 by norm_num]
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hnorm hh.le
      _ = 2 * (x + h) ^ (3 : ℝ) / h * (1 + t ^ 2)⁻¹ := by
          field_simp
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_sub hint1 hint2,
    integral_const_mul, smul_sub, ← mul_smul_comm, main_term_kernel hx hh]

theorem RegularBound.integral_shift (hI : RegularBound G M) {x h σ : ℝ} (hx : 0 < x)
    (hh : 0 < h) (hσ : 1 / 2 < σ) (hσ2 : σ ≤ 2) :
    ∫ t : ℝ, G (2 + t * I) * kernel x h (2 + t * I) =
      ∫ t : ℝ, G (σ + t * I) * kernel x h (σ + t * I) := by
  set C₀ := 144 / (min (σ - 1 / 2) (1 / 2)) ^ 2 * (2 * (1 + x + h) ^ 3 / h) with hC₀
  set g : ℝ → ℝ := fun t ↦ C₀ * (Real.log (M * (|t| + 5)) / (1 / 4 + t ^ 2)) with hg_def
  have hg : Integrable g := (integrable_log_div_sq hI.one_le_M).const_mul C₀
  have hg0 : Tendsto g (cocompact ℝ) (𝓝 0) := by
    have h := (tendsto_log_div_sq hI.one_le_M).const_mul C₀
    rwa [mul_zero] at h
  have hstrip := integral_vertical_eq_of_strip (Φ := fun s ↦ G s * kernel x h s) hσ2
    (fun s hs1 hs2 ↦ (hI.holomorphic (by linarith)).mul
      (differentiableAt_kernel hx hh (by linarith)))
    hg hg0 (fun s hs1 hs2 ↦ by
      have hb := hI.norm_logDeriv_kernel_le hx hh hσ hs1 hs2
      calc ‖G s * kernel x h s‖ ≤ _ := hb
        _ = g s.im := by
          simp only [hg_def, hC₀]
          have : 0 < 1 / 4 + s.im ^ 2 := by positivity
          field_simp)
  have h2 : ((2 : ℝ) : ℂ) = 2 := by norm_num
  simp only [h2] at hstrip
  exact hstrip.symm

theorem RegularBound.norm_integral_line_le (hI : RegularBound G M) {x h δ : ℝ} (hx : 0 < x)
    (hh : 0 < h) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    ‖∫ t : ℝ, G ((1 / 2 + δ : ℝ) + t * I) * kernel x h ((1 / 2 + δ : ℝ) + t * I)‖ ≤
      2880 / δ ^ 2 * (x + h) ^ (1 / 2 + δ) * Real.log (M * ((x + h) / h + 5)) *
        Real.log ((x + h) / h + 5) := by
  set σ : ℝ := 1 / 2 + δ with hσ_def
  have hσ : 1 / 2 < σ := by rw [hσ_def]; linarith
  have hσ2 : σ ≤ 2 := by rw [hσ_def]; linarith
  have hM := hI.one_le_M
  have key := norm_integral_le_of_kernel_bound
    (F := fun t : ℝ ↦ G (σ + t * I) * kernel x h (σ + t * I))
    (M := M) (X := x + h) (h := h) (σ := σ) (B := 144 / δ ^ 2) hM hh (by linarith)
    (by positivity) (hI.integrable_line hx hh hσ hσ2) ?_ ?_
  · calc _ ≤ 20 * (144 / δ ^ 2) * (x + h) ^ σ * Real.log (M * ((x + h) / h + 5)) *
          Real.log ((x + h) / h + 5) := key
      _ = _ := by ring
  · intro t
    have hre : ((σ : ℂ) + t * I).re = σ := by simp
    have hL := hI.bound hδ hδ2 (σ := σ) le_rfl hσ2 t
    have hK := norm_kernel_le hx hh (s := σ + t * I) (by rw [hre]; linarith)
    rw [hre] at hK
    have hmax : max (1 / 2) |t| ≤ ‖(σ : ℂ) + t * I‖ := by
      apply max_le
      · calc (1 / 2 : ℝ) ≤ |((σ : ℂ) + t * I).re| := by rw [hre, abs_of_pos (by linarith)]; linarith
          _ ≤ ‖(σ : ℂ) + t * I‖ := Complex.abs_re_le_norm _
      · calc |t| = |((σ : ℂ) + t * I).im| := by simp
          _ ≤ ‖(σ : ℂ) + t * I‖ := Complex.abs_im_le_norm _
    have hK2 : ‖kernel x h (σ + t * I)‖ ≤ (x + h) ^ σ / max (1 / 2) |t| :=
      hK.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hmax)
    have hlog0 : 0 ≤ Real.log (M * (|t| + 5)) := by
      apply Real.log_nonneg
      have := abs_nonneg t
      nlinarith
    rw [norm_mul]
    exact mul_le_mul hL hK2 (norm_nonneg _) (by positivity)
  · intro t
    have hre : ((σ : ℂ) + t * I).re = σ := by simp
    have him : ((σ : ℂ) + t * I).im = t := by simp
    have hL := hI.bound hδ hδ2 (σ := σ) le_rfl hσ2 t
    have hK := norm_kernel_le' hx hh (s := σ + t * I) (by rw [hre]; linarith)
    rw [hre] at hK
    have hnorm := quarter_add_sq_le_norm_sq (s := σ + t * I) (by rw [hre]; linarith)
    rw [him] at hnorm
    have hK2 : ‖kernel x h (σ + t * I)‖ ≤ 2 * (x + h) ^ (σ + 1) / (h * (1 / 4 + t ^ 2)) :=
      hK.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hnorm hh.le))
    have hlog0 : 0 ≤ Real.log (M * (|t| + 5)) := by
      apply Real.log_nonneg
      have := abs_nonneg t
      nlinarith
    rw [norm_mul]
    exact mul_le_mul hL hK2 (norm_nonneg _) (by positivity)

/-- **Engine.** One absolute constant for every `BridgeInput`. -/
theorem engine : ∃ C : ℝ, 0 < C ∧ ∀ ⦃a : ℕ → ℂ⦄ ⦃E : ℂ → ℂ⦄ ⦃ρ : ℂ⦄ ⦃M : ℝ⦄,
    BridgeInput a E ρ M → ∀ ⦃x h δ : ℝ⦄, 1 ≤ x → 0 < h → 0 < δ → δ ≤ 1 / 2 →
      ‖(psi1 a (x + h) - psi1 a x) / h - ρ * ((x - 1 + h / 2 : ℝ) : ℂ)‖ ≤
        C / δ ^ 2 * (x + h) ^ (1 / 2 + δ) * Real.log (M * ((x + h) / h + 5)) *
          Real.log ((x + h) / h + 5) := by
  refine ⟨2880, by norm_num, ?_⟩
  intro a E ρ M hI x h δ hx hh hδ hδ2
  have hx0 : 0 < x := by linarith
  rw [hI.psi1_diff_eq hx hh, hI.regular.integral_shift hx0 hh (σ := 1 / 2 + δ)
    (by linarith) (by linarith),
    sub_sub_cancel_left, norm_neg, norm_smul]
  have hpi : ‖(1 / (2 * Real.pi) : ℝ)‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]
    linarith [Real.pi_gt_three]
  calc ‖(1 / (2 * Real.pi) : ℝ)‖ *
        ‖∫ t : ℝ, logDeriv E ((1 / 2 + δ : ℝ) + t * I) * kernel x h ((1 / 2 + δ : ℝ) + t * I)‖
      ≤ 1 * (2880 / δ ^ 2 * (x + h) ^ (1 / 2 + δ) * Real.log (M * ((x + h) / h + 5)) *
          Real.log ((x + h) / h + 5)) :=
        mul_le_mul hpi (hI.regular.norm_integral_line_le hx0 hh hδ hδ2) (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

end ErdosGRH
