/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import Mathlib.Analysis.Convex.Strict
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Providers.Percolation.LongPathsHighEdges

/-!
# `measure_longPaths_fewHigh_le`

Source: `sources/strict/proof.md` lines 78–80 (Corollary 2.2).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict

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
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by
    exact
      AhlbergHoffman.Strict.Providers.Percolation.LongPathsHighEdges.measure_longPaths_fewHigh_le
        F hAtom
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end AhlbergHoffman.Strict
-- FROZEN_ANCHOR_SUFFIX_END
