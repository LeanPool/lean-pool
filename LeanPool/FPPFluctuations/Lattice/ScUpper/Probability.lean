/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Probability bounds for four exceptional events with a common budget. -/

public section

namespace FPPLattice

open MeasureTheory Filter Set
open scoped ENNReal Topology

theorem sc_upper_tendsto_zero {α : Type*} {l : Filter α} {f : α → ℝ≥0∞}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, f j ≤ ENNReal.ofReal ε) :
    Tendsto f l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  by_cases htop : ε = ⊤
  · simp [htop]
  filter_upwards [h ε.toReal (ENNReal.toReal_pos hε.ne' htop)] with j hj
  simpa only [ENNReal.ofReal_toReal htop] using hj

theorem sc_upper_measure_four {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ε : ℝ) (hε : 0 ≤ ε) {A E₁ E₂ E₃ E₄ : Set Ω}
    (ha : ∀ᵐ ω ∂P, ω ∈ A → ω ∈ E₁ ∨ ω ∈ E₂ ∨ ω ∈ E₃ ∨ ω ∈ E₄)
    (h₁ : P E₁ ≤ ENNReal.ofReal (ε / 4)) (h₂ : P E₂ ≤ ENNReal.ofReal (ε / 4))
    (h₃ : P E₃ ≤ ENNReal.ofReal (ε / 4)) (h₄ : P E₄ ≤ ENNReal.ofReal (ε / 4)) :
    P A ≤ ENNReal.ofReal ε := by
  have hsub : A ≤ᵐ[P] E₁ ∪ (E₂ ∪ (E₃ ∪ E₄)) := ha
  have hq : 0 ≤ ε / 4 := by positivity
  calc
    _ ≤ P (E₁ ∪ (E₂ ∪ (E₃ ∪ E₄))) := measure_mono_ae hsub
    _ ≤ P E₁ + (P E₂ + (P E₃ + P E₄)) := (measure_union_le _ _).trans
      (add_le_add_right ((measure_union_le _ _).trans
        (add_le_add_right (measure_union_le _ _) _)) _)
    _ ≤ ENNReal.ofReal (ε / 4) + (ENNReal.ofReal (ε / 4) +
        (ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4))) :=
      add_le_add h₁ (add_le_add h₂ (add_le_add h₃ h₄))
    _ = _ := by
      rw [← ENNReal.ofReal_add hq hq, ← ENNReal.ofReal_add hq (by positivity),
        ← ENNReal.ofReal_add hq (by positivity)]
      congr 1
      ring

end FPPLattice
