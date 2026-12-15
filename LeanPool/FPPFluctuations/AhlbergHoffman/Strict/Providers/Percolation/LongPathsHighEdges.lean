/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Percolation.Paths.HighEdges

/-! # High-edge density for all long self-avoiding paths -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Providers.Percolation.LongPathsHighEdges

/-- High-edge density, uniformly over paths and finite starting sets. -/
theorem measure_longPaths_fewHigh_le
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞)) :
    ∃ bHi : ℝ≥0, weightEssInf F < bHi ∧ F (Iic bHi) < (1 / 2 : ℝ≥0∞) ∧
      ∃ θ c C : ℝ, 0 < θ ∧ 0 < c ∧ 0 < C ∧
        ∀ (P : Measure Config) [IsProbabilityMeasure P], IsIIDWeights P F →
          ∀ (V : Finset (ℤ × ℤ)) (m : ℕ), 1 ≤ m →
            P {ω | ∃ x ∈ V, ∃ y : ℤ × ℤ, ∃ γ : grid.Walk x y,
              γ.IsPath ∧ m ≤ γ.length ∧
              ((γ.darts.filter fun d => bHi < ω ⟨d.edge, d.edge_mem⟩).length : ℝ)
                < θ * γ.length} ≤
              ENNReal.ofReal (C * V.card * Real.exp (-c * m)) :=
  by exact AhlbergHoffman.Strict.Percolation.measure_longPaths_fewHigh_le F hAtom

end AhlbergHoffman.Strict.Providers.Percolation.LongPathsHighEdges
