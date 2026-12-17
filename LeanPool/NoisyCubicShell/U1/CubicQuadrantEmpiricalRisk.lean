/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicDyadicEmpirical
public import LeanPool.NoisyCubicShell.U1.CubicQuadrantPadicRisk
public import LeanPool.NoisyCubicShell.U1.CubicOppositePanelRisk

/-! # Cubic Quadrant Empirical Risk -/

@[expose] public section

namespace U1.N5

open Filter MeasureTheory U1.Chi U1.OpenFace
open scoped Topology PadicInt
noncomputable section

variable (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (δ : ℝ)

/-- The limiting risk law obtained by sampling a normalized Haar germ. -/
def quadrantPadicRiskLaw : ProbabilityMeasure ℝ :=
  dyadicHaarProbability.map (quadrantPadicRisk u hu hs δ)

theorem quadrantPadicRiskLaw_support (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    (quadrantPadicRiskLaw u hu hs δ : Measure ℝ).support =
      Set.range (quadrantPadicRisk u hu hs δ) :=
  dyadicHaar_map_support (quadrantPadicRisk_continuous u hu hs δ hδ₀ hδ₁)

theorem quadrantPadicRisk_mem_unitInterval (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (a : ℤ_[2]) :
    quadrantPadicRisk u hu hs δ a ∈ Set.Icc (0 : ℝ) 1 :=
  by
  have h := quadrantPadicRisk_mem_Icc u hu hs δ hδ₀ hδ₁ a
  have hq : 0 ≤ (1 - selectedMagnetization u hu hs) / 2 := by
    linarith [selectedMagnetization_le_one u hu hs]
  exact ⟨hq.trans h.1, h.2.trans (by norm_num)⟩

/-- The finite Bayes minimum belongs to the probability interval under the original joint law.
-/
theorem oppositePanelPhysicalRisk_mem_unitInterval (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (R : ℕ) :
    oppositePanelPhysicalRisk R u hu hs δ ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  let S := oppositePanelNativeSites R
  let loss (d : (↥S → Bit) → Bit) :=
    bitRisk (punctureMass S u hu hs δ) (d ∘ punctureData)
      (fun z => oppositePanelClean R z + z.1 (punctureOrigin S))
  change finiteBitMinimum loss ∈ _
  obtain ⟨d, hd⟩ := (finiteBitMinimum_isLeast loss).1
  rw [← hd]
  dsimp only [loss]
  have hμ := punctureMass_nonneg S u hu hs δ hδ₀ hδ₁
  refine ⟨finiteEventMass_nonneg _ hμ _, ?_⟩
  unfold bitRisk finiteEventMass
  rw [← punctureMass_total S u hu hs δ]
  apply Finset.sum_le_sum
  intro z _
  split
  · exact le_rfl
  · exact hμ z

/-- Sampling the actual opposite-panel Bayes risk gives the Haar pushforward once the
physical risk has been identified with the continuous two-adic profile up to vanishing error.
-/
theorem oppositePanelPhysicalRisk_empirical_of_approx (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (h :
      Tendsto
        (fun R : ℕ =>
          oppositePanelPhysicalRisk R u hu hs δ - quadrantPadicRisk u hu hs δ (R : ℤ_[2]))
        atTop (𝓝 0)) :
    Tendsto (radiusEmpiricalMeasure (fun R => oppositePanelPhysicalRisk R u hu hs δ)) atTop
      (𝓝 (quadrantPadicRiskLaw u hu hs δ)) :=
  radiusEmpiricalMeasure_tendsto_dyadic (quadrantPadicRisk_continuous u hu hs δ hδ₀ hδ₁)
    (oppositePanelPhysicalRisk_mem_unitInterval u hu hs δ hδ₀.le hδ₁)
    (quadrantPadicRisk_mem_unitInterval u hu hs δ hδ₀ hδ₁) h

/-- The limiting law gives no mass to the risk value of the zero germ if that germ is
its unique preimage. -/
theorem quadrantPadicRiskLaw_min_singleton_of_unique (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hunique :
      ∀ a : ℤ_[2],
        quadrantPadicRisk u hu hs δ a = (1 - selectedMagnetization u hu hs) / 2 → a = 0) :
    (quadrantPadicRiskLaw u hu hs δ : Measure ℝ) {((1 - selectedMagnetization u hu hs) / 2)} =
      0 :=
  by
  rw [quadrantPadicRiskLaw, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (quadrantPadicRisk_continuous u hu hs δ hδ₀ hδ₁).measurable
      (measurableSet_singleton _)]
  have hfiber :
    (quadrantPadicRisk u hu hs δ) ⁻¹' {((1 - selectedMagnetization u hu hs) / 2)} = {0} :=
    by
    ext a
    change quadrantPadicRisk u hu hs δ a = _ ↔ a = 0
    exact ⟨hunique a, fun h => h ▸ quadrantPadicRisk_zero u hu hs δ hδ₀ hδ₁⟩
  rw [hfiber, dyadicHaar_singleton]

end
end U1.N5
