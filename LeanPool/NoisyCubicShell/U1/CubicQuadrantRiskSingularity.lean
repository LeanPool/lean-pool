/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicQuadrantRiskDimension
public import LeanPool.NoisyCubicShell.U1.CubicDyadicHaar
public import Mathlib.MeasureTheory.Measure.MutuallySingular

/-! # Cubic Quadrant Risk Singularity -/

@[expose] public section

namespace U1.N5

open MeasureTheory Set
open scoped PadicInt

/-- The native limiting law is concentrated on the compact, Lebesgue-null risk image. -/
theorem quadrantPadicRisk_haar_map_mutuallySingular (u : ℝ) (hu : 0 ≤ u)
    (hs : 629856 * u < 1) (δ : ℝ) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    Measure.map (quadrantPadicRisk u hu hs δ) (dyadicHaarProbability : Measure ℤ_[2])
      ⟂ₘ (volume : Measure ℝ) := by
  let f := quadrantPadicRisk u hu hs δ
  have hf : Continuous f := quadrantPadicRisk_continuous u hu hs δ hδ₀ hδ₁
  have hc : MeasurableSet (range f) := (isCompact_range hf).measurableSet
  refine ⟨(range f)ᶜ, hc.compl, ?_, by
    simpa only [compl_compl] using quadrantPadicRisk_range_volume_zero u hu hs δ hδ₀ hδ₁⟩
  rw [Measure.map_apply hf.measurable hc.compl]
  simp

end U1.N5
