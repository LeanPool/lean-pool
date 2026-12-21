/-
Copyright (c) 2026 Rahil Banthia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rahil Banthia
-/
/-
Adapted from anotb/grh-bridge-lean, revision ab0e8163e21bc233c03754a61094256d8d1bb962.
Modified for the Lean module system and Lean Pool’s Dirichlet nonvanishing statement.
-/

module

public import LeanPool.OrdinaryChowla.ErdosGRH.Bridge.Defs

/-!
# Moving a vertical line integral across a strip with no poles

Rectangle `[σ₁, σ₂] × [-T, T]` (Cauchy–Goursat), then `T → ∞`: the horizontal sides are at most
`(σ₂ - σ₁) g(±T) → 0`, the vertical sides converge to the full-line integrals. No residues: the
pole of the principal character is handled on `re s = 2` (`MainTerm.lean`).
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology

namespace ErdosGRH

theorem integral_vertical_eq_of_strip {Φ : ℂ → ℂ} {σ₁ σ₂ : ℝ} (hσ : σ₁ ≤ σ₂)
    (hΦ : ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ → DifferentiableAt ℂ Φ s)
    {g : ℝ → ℝ} (hg : Integrable g) (hg0 : Tendsto g (cocompact ℝ) (𝓝 0))
    (hbound : ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ → ‖Φ s‖ ≤ g s.im) :
    ∫ t : ℝ, Φ (σ₁ + t * I) = ∫ t : ℝ, Φ (σ₂ + t * I) := by
  have hvert : ∀ σ : ℝ, σ₁ ≤ σ → σ ≤ σ₂ → Integrable (fun t : ℝ ↦ Φ (σ + t * I)) := by
    intro σ h1 h2
    have hcont : Continuous (fun t : ℝ ↦ Φ (σ + t * I)) := by
      rw [continuous_iff_continuousAt]
      intro t
      have hre : ((σ : ℂ) + t * I).re = σ := by simp
      have hd := hΦ (σ + t * I) (by rw [hre]; exact h1) (by rw [hre]; exact h2)
      have hc : ContinuousAt (fun t : ℝ ↦ (σ : ℂ) + t * I) t := by fun_prop
      exact hd.continuousAt.comp_of_eq hc rfl
    refine hg.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall (fun t ↦ ?_))
    have hre : ((σ : ℂ) + t * I).re = σ := by simp
    have him : ((σ : ℂ) + t * I).im = t := by simp
    have := hbound (σ + t * I) (by rw [hre]; exact h1) (by rw [hre]; exact h2)
    rwa [him] at this
  have hrect : ∀ T : ℝ, (∫ x : ℝ in σ₁..σ₂, Φ (x + ((-T : ℝ) : ℂ) * I)) -
      (∫ x : ℝ in σ₁..σ₂, Φ (x + (T : ℂ) * I)) +
      I • (∫ y : ℝ in (-T)..T, Φ (σ₂ + y * I)) - I • (∫ y : ℝ in (-T)..T, Φ (σ₁ + y * I)) = 0 := by
    intro T
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn Φ ⟨σ₁, -T⟩ ⟨σ₂, T⟩ ?_
    · exact h
    · intro s hs
      rw [Complex.mem_reProdIm] at hs
      have h1 := hs.1
      rw [Set.uIcc_of_le hσ] at h1
      exact (hΦ s h1.1 h1.2).differentiableWithinAt
  have hlim_v1 : Tendsto (fun T : ℝ ↦ ∫ y : ℝ in (-T)..T, Φ (σ₁ + y * I)) atTop
      (𝓝 (∫ t : ℝ, Φ (σ₁ + t * I))) :=
    intervalIntegral_tendsto_integral (hvert σ₁ le_rfl hσ) tendsto_neg_atTop_atBot tendsto_id
  have hlim_v2 : Tendsto (fun T : ℝ ↦ ∫ y : ℝ in (-T)..T, Φ (σ₂ + y * I)) atTop
      (𝓝 (∫ t : ℝ, Φ (σ₂ + t * I))) :=
    intervalIntegral_tendsto_integral (hvert σ₂ hσ le_rfl) tendsto_neg_atTop_atBot tendsto_id
  have hhor : ∀ T : ℝ, ‖∫ x : ℝ in σ₁..σ₂, Φ (x + (T : ℂ) * I)‖ ≤ g T * |σ₂ - σ₁| := by
    intro T
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [Set.uIoc_of_le hσ] at hx
    have hre : ((x : ℂ) + T * I).re = x := by simp
    have him : ((x : ℂ) + T * I).im = T := by simp
    have := hbound (x + T * I) (by rw [hre]; exact hx.1.le) (by rw [hre]; exact hx.2)
    rwa [him] at this
  have hgtop : Tendsto g atTop (𝓝 0) := hg0.mono_left atTop_le_cocompact
  have hgbot : Tendsto (fun T : ℝ ↦ g (-T)) atTop (𝓝 0) :=
    (hg0.mono_left atBot_le_cocompact).comp tendsto_neg_atTop_atBot
  have hlim_h1 : Tendsto (fun T : ℝ ↦ ∫ x : ℝ in σ₁..σ₂, Φ (x + ((-T : ℝ) : ℂ) * I)) atTop
      (𝓝 0) := by
    apply squeeze_zero_norm (fun T ↦ hhor (-T))
    simpa using hgbot.mul_const |σ₂ - σ₁|
  have hlim_h2 : Tendsto (fun T : ℝ ↦ ∫ x : ℝ in σ₁..σ₂, Φ (x + (T : ℂ) * I)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun T ↦ hhor T)
    simpa using hgtop.mul_const |σ₂ - σ₁|
  have hlim := ((hlim_h1.sub hlim_h2).add (hlim_v2.const_smul I)).sub (hlim_v1.const_smul I)
  have hzero : Tendsto (fun T : ℝ ↦ (∫ x : ℝ in σ₁..σ₂, Φ (x + ((-T : ℝ) : ℂ) * I)) -
      (∫ x : ℝ in σ₁..σ₂, Φ (x + (T : ℂ) * I)) +
      I • (∫ y : ℝ in (-T)..T, Φ (σ₂ + y * I)) - I • (∫ y : ℝ in (-T)..T, Φ (σ₁ + y * I)))
      atTop (𝓝 0) := by
    simp only [hrect]
    exact tendsto_const_nhds
  have heq := tendsto_nhds_unique hlim hzero
  rw [sub_zero, zero_add, sub_eq_zero, smul_eq_mul, smul_eq_mul] at heq
  exact (mul_left_cancel₀ I_ne_zero heq).symm

end ErdosGRH
