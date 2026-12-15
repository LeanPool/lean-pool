/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Pair
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ImprovementAux

/-!
# The improvement step (Proposition 9.1, `improvement:contraction-proposition`)

Source: Part V, Proposition 9.1 and Section 9.5. Under the flat-face hypothesis there are fixed
rational `v, w, s`, an integer
`D ≥ 2` and a common progression of scales such that, at each sufficiently large `n` in it, every
admissible pair
with `β ≤ C_s f(n)` produces an admissible pair at `Dn` with `β' ≤ β - 1`.
The class bound is any per-geometry `B` with `B g n / n → 0` (the proof uses only `β ≤ C_s f(n) =
o(n)`, Part V, Section 8.3).
This is an additive statement on tilted pairs, not `ContractionProperty`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Additive improvement of admissible pairs (Proposition 9.1, Part V, Proposition 9.1). -/
theorem improvement
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (B : RoadGeometry f → ℕ+ → ℝ)
    (hB : ∀ g, Tendsto (fun n : ℕ+ => B g n / (n : ℝ)) atTop (𝓝 0)) :
    ∃ g : RoadGeometry f, ∃ D : ℕ+, 2 ≤ D ∧ ∃ q N : ℕ+, ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) → N ≤ n →
      ∀ π : RoadPair P g n, π.value ≤ B g n →
        ∃ π' : RoadPair P g (D * n), π'.value ≤ π.value - 1 := by
  exact ImprovementAux.improvement_main P F hPF p hp hMoment hAtom μ hμ f B hB

end AhlbergHoffman.Strict.Improvement
