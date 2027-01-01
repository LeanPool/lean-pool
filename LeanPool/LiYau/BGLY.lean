/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.SmallTimes

/-!
# Corollary `BG-LY`: the abstract step (paper, Section 7.1, `sec:manifold-form`)

Under the curvature-dimension condition `CD(ρ₁, ρ₂, κ, N)` of Baudoin–Garofalo [BG17, Theorem 6.1],
the heat kernel satisfies, for `0 < t < t₀ = |ρ₁|⁻¹`, an inequality
`Γ(log p_t) ≤ α(t) ∂ₜ log p_t + C/t` whose coefficient `α(t)` lies in `[1, δ]`. Multiplying by
`δ/α(t) ≥ 1` and using `Γ ≥ 0` gives `LY(δC, 0, δ)` on `(0, t₀)`; Remark `small-times` then gives
`LY(δC, δC/t₀, δ)`, i.e. `LY(A, A|ρ₁|, δ)` with `A = δC`.

The estimate of [BG17] itself (curvature-dimension theory on the manifold) is not formalized.
-/

@[expose] public section

open MeasureTheory Set

namespace LiYau

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

namespace HeatKernelSpace

variable (H : HeatKernelSpace X)
variable [OpensMeasurableSpace X] [SecondCountableTopology X] [GeodesicSpace X]

/-- A Li–Yau inequality with a time-dependent coefficient `α(t) ∈ [1, δ]` of `∂ₜ log p_t` on
`(0, t₀)` gives `LY(δC, δC/t₀, δ)`. -/
theorem LY_of_variable_coeff {C δ t₀ : ℝ} (hC : 0 ≤ C) (hδ : 1 ≤ δ) (ht₀ : 0 < t₀)
    (α : ℝ → ℝ) (hα : ∀ t, 0 < t → t < t₀ → 1 ≤ α t ∧ α t ≤ δ)
    (h : ∀ t, 0 < t → t < t₀ → ∀ x : X, H.Floc univ (H.logp x t) ∧
      ∀ᵐ y ∂H.μ, H.Γ (H.logp x t) y ≤ α t * H.logp' x t y + C / t) :
    H.LY (δ * C) (δ * C / t₀) δ := by
  have hsmall : H.LYBelow (δ * C) 0 δ t₀ := by
    intro t ht htt x
    obtain ⟨h1, h2⟩ := h t ht htt x
    obtain ⟨ha1, haδ⟩ := hα t ht htt
    refine ⟨h1, ?_⟩
    filter_upwards [h2] with y hy
    set a := α t
    set g := H.Γ (H.logp x t) y
    set l := H.logp' x t y
    have hg : 0 ≤ g := H.Γ_nonneg _ _
    have ha0 : 0 < a := by linarith
    set q := δ / a with hq
    have hqa : q * a = δ := by rw [hq]; field_simp
    have hq1 : 1 ≤ q := by rw [hq, le_div_iff₀ ha0]; linarith
    have hqδ : q ≤ δ := by rw [hq, div_le_iff₀ ha0]; nlinarith
    have hCt : 0 ≤ C / t := div_nonneg hC ht.le
    have e1 := mul_le_mul_of_nonneg_left hy (by linarith : (0 : ℝ) ≤ q)
    have e2 := mul_le_mul_of_nonneg_right hq1 hg
    have e3 := mul_le_mul_of_nonneg_right hqδ hCt
    have e4 : δ * C / t = δ * (C / t) := by ring
    have e5 : q * (a * l + C / t) = δ * l + q * (C / t) := by rw [mul_add, ← mul_assoc, hqa]
    rw [e4]
    linarith
  have := H.LY_of_small_times (by positivity) (by linarith) ht₀ hsmall
  rwa [zero_add] at this

/-- **Corollary `BG-LY`**, abstract form: with `t₀ = 1/ρ`, `ρ = |ρ₁| > 0`,
`LY(A, Aρ, δ)` with `A = δC`. -/
theorem LY_of_variable_coeff_rho {C δ ρ : ℝ} (hC : 0 ≤ C) (hδ : 1 ≤ δ) (hρ : 0 < ρ)
    (α : ℝ → ℝ) (hα : ∀ t, 0 < t → t < 1 / ρ → 1 ≤ α t ∧ α t ≤ δ)
    (h : ∀ t, 0 < t → t < 1 / ρ → ∀ x : X, H.Floc univ (H.logp x t) ∧
      ∀ᵐ y ∂H.μ, H.Γ (H.logp x t) y ≤ α t * H.logp' x t y + C / t) :
    H.LY (δ * C) (δ * C * ρ) δ := by
  have := H.LY_of_variable_coeff hC hδ (by positivity) α hα h
  have e : δ * C / (1 / ρ) = δ * C * ρ := by field_simp
  rwa [e] at this

end HeatKernelSpace

end LiYau
