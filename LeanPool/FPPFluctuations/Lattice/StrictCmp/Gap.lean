/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.MinWeight
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.SlopeCost

/-! The uniform gap above the essential infimum implies a strict inequality at each slope. -/

public section

open MeasureTheory CurvatureVariance
open scoped NNReal

namespace FPPLattice

/-- The gap at every slope (the hypothesis `hgap` of the A-L5 roots) from the gap of `exists_gap_*`.
-/
theorem minWeight_mul_lt_slopeCost_of_gap (F : Measure ℝ≥0)
    (hgap : ∃ c : ℝ, 0 < c ∧ ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
      ∀ μ : PtNorm 1, IsTimeConstant P μ → ∀ a b : ℝ,
        ((minWeight F : ℝ) + c) * (|a| + |b|) ≤ μ.val (pt2 a b))
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t₀ : ℝ) :
    (minWeight F : ℝ) * (1 + |t₀|) < slopeCost μ t₀ := by
  obtain ⟨c, hc, h⟩ := hgap
  have hslope := h P hP μ hμ 1 t₀
  rw [abs_one] at hslope
  exact (mul_lt_mul_of_pos_right (lt_add_of_pos_right _ hc) (by positivity)).trans_le hslope

end FPPLattice
