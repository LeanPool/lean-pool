/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicQuadrantEmpiricalRisk
public import LeanPool.NoisyCubicShell.U1.CubicOppositePanelTwoAdicMinimum

/-! # Cubic Opposite Panel Empirical Risk -/

@[expose] public section

namespace U1.N5

open Filter MeasureTheory U1.Chi U1.OpenFace
open scoped Topology PadicInt

variable (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (δ : ℝ)

/-- The original opposite-panel physical Bayes risks, sampled uniformly at positive
ordinary radii, converge in law to the normalized Haar pushforward of the native profile. -/
theorem oppositePanelPhysicalRisk_empirical_tendsto (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    Tendsto (radiusEmpiricalMeasure (fun R => oppositePanelPhysicalRisk R u hu hs δ)) atTop
      (𝓝 (quadrantPadicRiskLaw u hu hs δ)) :=
  oppositePanelPhysicalRisk_empirical_of_approx u hu hs δ hδ₀ hδ₁
    (oppositePanelPhysicalRisk_sub_padicRisk_tendsto_zero u hu hs δ hδ₀ hδ₁)

/-- The minimum one-spin error lies in the weak limit support, with no atom there. -/
theorem quadrantPadicRiskLaw_oneSpin_mem_support_and_null (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    let q := (1 - selectedMagnetization u hu hs) / 2
    let μ : Measure ℝ := quadrantPadicRiskLaw u hu hs δ
    q ∈ μ.support ∧ μ { q } = 0 :=
  by
  dsimp only
  constructor
  · rw [quadrantPadicRiskLaw_support u hu hs δ hδ₀ hδ₁.le]
    exact ⟨0, quadrantPadicRisk_zero u hu hs δ hδ₀ hδ₁.le⟩
  · exact
      quadrantPadicRiskLaw_min_singleton_of_unique u hu hs δ hδ₀ hδ₁.le
        (fun a => (quadrantPadicRisk_eq_oneSpin_iff u hu hs δ hδ₀ hδ₁ a).mp)

end U1.N5
