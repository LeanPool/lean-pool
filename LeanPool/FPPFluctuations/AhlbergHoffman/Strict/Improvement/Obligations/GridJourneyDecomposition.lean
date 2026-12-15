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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Access
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Defect
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.GridJourneyDecompositionAux

/-!
# The grid journey decomposes into the defects of two legs (`access:collection`)

Source: Part V, Section 7.1 ("its nonnegative defect is bounded by the deterministic covering
periods of the two legs. The period count
is at most `d+6`. Apply `finite:walk` and `eq:fb-period-identity`. A zero journey costs zero."),
`found:lem-network` (Part V, Section 4.1) and
the definition of the defect (`eq:fb-defect`, Part V, (3.2)).
Almost surely the grid journey from the crossing `(i, j)` to `(i', j')`, `i ≤ i'`, `j ≤ j'`, is
defined (the three canonical crossings exist,
`crossingVertex_spec`) and its raw excess is the sum of the nonnegative defects `D₁, D₂` of the two
legs (the interval of the `A`-road on `ξ₂ = j` between
the occurrences `a₁ ≤ a₂` of the first two crossings, the interval of the `B`-road on `ξ₁ = i'`
between `b₂ ≤ b₃`) plus the difference of the
potentials at the end and start corner vertices (the potential at the middle vertex cancels: it is
the common vertex of the two roads).
The occurrences lie in the deterministic covering windows `[cut (i-1), cut (i'+1)]` and `[cut (j-1),
cut (j'+1)]` (their nominal
parameters are within `6r + O(1/n)` of `i, i', j, j'`, `6r < 1`). `Pof v` below is the real value of
the potential at the corner `v`
(`0` if absent).
Proof: `crossingVertex_spec` for existence, parameters and the common vertex; `potential_integrable`
for
finiteness of the potential a.s.; `coveringDefect_pathwise` for `D ≥ 0`; the identity is
`occurrenceDefect`'s definition and the
fact that `occurrencePotential` at an integer occurrence is the vertex potential.
Used by `gridJourney_condMean` and `chainBoxExcess_lower`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Almost surely the journey excess is the sum of two nonnegative leg defects and a potential
difference (Part V, Section 7.1).
-/
theorem gridJourney_decomposition
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) :
    ∃ q N : ℕ+, ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) → N ≤ n → ∀ π : RoadPair P g n, ∀ i j i' j' : ℤ,
      i ≤ i' → j ≤ j' →
      letI : MeasurableSpace (World π.U (Bool × ℤ)) := worldMeasurableSpace π.U (Bool × ℤ)
      ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)),
        ∃ (r D₁ D₂ : ℝ) (a₁ a₂ b₂ b₃ : ℤ),
          gridJourneyExcess π i j i' j' x = some r ∧ 0 ≤ D₁ ∧ 0 ≤ D₂ ∧
          D₁ = occurrenceDefect f.h n x.1 (copyWalk π (gridRoad g n 0 (false, j)) x) (a₁ : ℝ) (a₂ :
            ℝ) ∧
          D₂ = occurrenceDefect f.h n x.1 (copyWalk π (gridRoad g n 0 (true, i')) x) (b₂ : ℝ) (b₃ :
            ℝ) ∧
          copyCut π (gridRoad g n 0 (false, j)) x ((i : ℝ) - 1) ≤ (a₁ : ℝ) ∧ a₁ ≤ a₂ ∧
          (a₂ : ℝ) ≤ copyCut π (gridRoad g n 0 (false, j)) x ((i' : ℝ) + 1) ∧
          copyCut π (gridRoad g n 0 (true, i')) x ((j : ℝ) - 1) ≤ (b₂ : ℝ) ∧ b₂ ≤ b₃ ∧
          (b₃ : ℝ) ≤ copyCut π (gridRoad g n 0 (true, i')) x ((j' : ℝ) + 1) ∧
          r = D₁ + D₂ +
            (((gridCrossingVertex π i' j' x).map fun v => (potential f.h n x.1 v).toReal).getD 0 -
              ((gridCrossingVertex π i j x).map fun v => (potential f.h n x.1 v).toReal).getD 0) :=
                by
  exact GridJourneyDecompositionAux.main P F hPF p hp hMoment hAtom μ hμ f g

end AhlbergHoffman.Strict.Improvement
