/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Analysis.RescaledSegmentC1

/-! # Transfer the weighted expansion to the actual normalized passage

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 269–280.
DAG node: `G11_RescaledPassageC1`.
-/

@[expose] public section

namespace Hilbert16
open Set Filter
open scoped Topology

/-- An actual passage with an exactly solved gap has the same C1 limit as its normalized
weighted-error expression, on one fixed open positive neighborhood of the compact tube.

Source: §2.4, lines 269–280. Apply `rescaled_segment_c1` with normalized coefficient
kappa*lambda^v/outputScale. On its open neighborhood the input lambda*x lies in the
physical expansion interval. The exact gap equation removes the output scale from the
translation. Positive-base multiplicativity of real powers identifies the remaining
formula. Equality on the open neighborhood transfers both smoothness and ordinary
derivatives; equality only on the closed tube would not suffice at its endpoints.
The two eventual equalities then transfer uniform value and derivative convergence.
Only spatial derivatives are used, and no regularity of the scale paths is assumed. -/
theorem rescaled_passage_c1 (a c C ν η tStar m M : ℝ)
    (inputScale outputScale coefficient exponent gap : ℝ → ℝ)
    (passage error : ℝ → ℝ → ℝ)
    (hm : 0 < m) (hmM : m ≤ M) (hν : 0 < ν) (hη : 0 < η) (htStar : 0 < tStar)
    (hscale : Tendsto inputScale (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hcoefficient : Tendsto
      (fun σ ↦ coefficient σ * Real.rpow (inputScale σ) (exponent σ) / outputScale σ)
      (𝓝[>] (0 : ℝ)) (𝓝 c))
    (hexponent : Tendsto exponent (𝓝[>] (0 : ℝ)) (𝓝 ν))
    (hsmall : ∀ᶠ σ in 𝓝[>] (0 : ℝ),
      0 < inputScale σ ∧ outputScale σ ≠ 0 ∧ gap σ = outputScale σ * a ∧
      ContDiffOn ℝ 1 (error σ) (Ioo 0 tStar) ∧
      ∀ t ∈ Ioo 0 tStar,
        passage σ t = gap σ + coefficient σ * Real.rpow t (exponent σ) * (1 + error σ t) ∧
        |error σ t| + t * |deriv (error σ) t| ≤ C * Real.rpow t η) :
    let normalized := fun σ x ↦ passage σ (inputScale σ * x) / outputScale σ
    let limit := fun x ↦ a + c * Real.rpow x ν
    (∃ ε : ℝ, 0 < ε ∧ ∃ V : Set ℝ,
      IsOpen V ∧ Icc m M ⊆ V ∧ V ⊆ Ioi 0 ∧ ContDiffOn ℝ 1 limit V ∧
      ∀ σ ∈ Ioo 0 ε,
        MapsTo (fun x ↦ inputScale σ * x) V (Ioo 0 tStar) ∧
        ContDiffOn ℝ 1 (normalized σ) V) ∧
    TendstoUniformlyOn normalized limit (𝓝[>] (0 : ℝ)) (Icc m M) ∧
    TendstoUniformlyOn (fun σ ↦ deriv (normalized σ)) (deriv limit)
      (𝓝[>] (0 : ℝ)) (Icc m M) := by
  let normalized := fun σ x ↦ passage σ (inputScale σ * x) / outputScale σ
  let model := fun σ x ↦ a +
    (coefficient σ * Real.rpow (inputScale σ) (exponent σ) / outputScale σ) *
      Real.rpow x (exponent σ) * (1 + error σ (inputScale σ * x))
  obtain ⟨_, ⟨ε₀, hε₀, V, hVo, hIV, hVp, hlimit, hmodel⟩, hvalues, hderivs⟩ :=
    rescaled_segment_c1 a c C ν η tStar m M inputScale
      (fun σ ↦ coefficient σ * Real.rpow (inputScale σ) (exponent σ) / outputScale σ)
      exponent error hm hmM hν hη htStar hscale hcoefficient hexponent
      (hsmall.mono fun σ h ↦ ⟨h.1, h.2.2.2.1, fun t ht ↦ (h.2.2.2.2 t ht).2⟩)
  obtain ⟨ε₁, hε₁, hsmallI⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hsmall
  let ε := min ε₀ ε₁
  have hε : 0 < ε := lt_min hε₀ hε₁
  have hmin (σ : ℝ) (hσ : σ ∈ Ioo 0 ε) : σ ∈ Ioo 0 ε₀ ∧ σ ∈ Ioo 0 ε₁ :=
    ⟨⟨hσ.1, hσ.2.trans_le (min_le_left _ _)⟩,
      ⟨hσ.1, hσ.2.trans_le (min_le_right _ _)⟩⟩
  have heq (σ : ℝ) (hσ : σ ∈ Ioo 0 ε) : EqOn (normalized σ) (model σ) V := by
    intro x hx
    have hs := hsmallI (hmin σ hσ).2
    have hxphysical := (hmodel σ (hmin σ hσ).1).1 hx
    dsimp [normalized, model]
    rw [(hs.2.2.2.2 _ hxphysical).1, hs.2.2.1]
    dsimp only
    simp only [Real.rpow_eq_pow]
    rw [Real.mul_rpow hs.1.le (le_of_lt (hVp hx))]
    field_simp [hs.2.1]
  have hevent : ∀ᶠ σ in 𝓝[>] (0 : ℝ), σ ∈ Ioo 0 ε := Ioo_mem_nhdsGT hε
  refine ⟨⟨ε, hε, V, hVo, hIV, hVp, hlimit, ?_⟩, ?_, ?_⟩
  · intro σ hσ
    exact ⟨(hmodel σ (hmin σ hσ).1).1,
      (hmodel σ (hmin σ hσ).1).2.2.1.congr (heq σ hσ)⟩
  · exact hvalues.congr (hevent.mono fun σ hσ x hx ↦ (heq σ hσ (hIV hx)).symm)
  · exact hderivs.congr (hevent.mono fun σ hσ x hx ↦
      ((heq σ hσ).deriv hVo (hIV hx)).symm)

end Hilbert16
