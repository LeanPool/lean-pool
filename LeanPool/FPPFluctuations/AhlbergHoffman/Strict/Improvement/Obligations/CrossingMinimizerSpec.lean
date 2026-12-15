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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.BlockWalk
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkLtTop
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingMinimizerSpecAux

/-!
# The minimizing crossing attains the link (Part V, (8.2) and Sections 4.3 and 8.1)

Source: Part V, Section 4.3 ("Thus each local minimum is over finitely many labeled simple words ...
gives a measurable
translation-covariant optimizer") and Part V, (8.2) and Section 8.1 ("gives a local minimizer with
both occurrence labels. The
list is nonempty for large `n`"). For `n` large, every pair, every real phase `φ`, column `j` and
row `k`, almost surely in the grid
world the first minimizing simple admissible crossing exists (`crossingMinimizer π φ j k x = some
t`) and `link π φ j k x` is its
cost `linkCost π φ j k x t.1 t.2.1 t.2.2` (in particular `link` is finite).
Proof: loop erasure keeps a crossing admissible (the band and abscissa-range conditions hold at the
surviving vertices and the
drawdown condition is inherited by subsequences) and does not increase `walkExcess` (the erased loop
has nonnegative cost and zero
displacement), and `linkCost` depends on `γ` only through its endpoints and `walkExcess`; so the
infimum over all admissible
crossings is the infimum over simple ones. A.s. (tracking of the two prepared walls,
`prepare_tracking`) the vertices of an admissible crossing
lie in a bounded region and the wall occurrences in it are finitely many, so the set of triples `(a,
a', γ)` with `γ` simple is
finite; it is nonempty by `link_lt_top`; a finite nonempty set has a first minimizer
(`walkCode_injective`).
The statement concerns the Core definitions `crossingMinimizer`, `linkCost`, `link`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Almost surely the first minimizing simple crossing exists and attains the link (Part V, (8.2)
and Sections 4.3 and 8.1).
-/
theorem crossingMinimizer_spec
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) :
    ∃ N : ℕ+, ∀ n : ℕ+, N ≤ n → ∀ π : RoadPair P g n, ∀ (φ : ℝ) (j k : ℤ),
      letI := worldMeasurableSpace π.U (Bool × ℤ)
      ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), ∃ t : CrossingTriple π φ j x,
        crossingMinimizer π φ j k x = some t ∧
          link π φ j k x = (linkCost π φ j k x t.1 t.2.1 t.2.2 : EReal) := by
  obtain ⟨N, hN⟩ := link_lt_top P F hPF p hp hMoment hAtom μ hμ f g
  refine ⟨N, fun n hn π φ j k => ?_⟩
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have hlt := hN n hn π φ j k
  have htrack0 := WallStripAux.copy_tracking P F hPF p hp hMoment hAtom μ hμ f g n π
    (gridRoad g n φ (true, j))
  have htrack1 := WallStripAux.copy_tracking P F hPF p hp hMoment hAtom μ hμ f g n π
    (gridRoad g n φ (true, j + 1))
  filter_upwards [hlt, htrack0, htrack1] with x hx hx0 hx1
  have hdir (l : ℤ) : copyDirection g (gridRoad g n φ (true, l)) = directionB g := by
    simp [copyDirection, gridRoad]
  simp only [hdir] at hx0 hx1
  exact CrossingMinimizerSpecAux.exists_minimizer π φ j k x _ hx hx0 hx1

end AhlbergHoffman.Strict.Improvement
