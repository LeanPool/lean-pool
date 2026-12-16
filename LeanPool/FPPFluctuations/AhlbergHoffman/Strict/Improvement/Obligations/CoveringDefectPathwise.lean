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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Defect
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Statements.Roads.FlatFace
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PotentialIntegrable
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CoveringDefectPathwiseAux

/-!
# The pathwise covering bound for the defect

Source: Part V, Section 3.2 (after Part V, (3.7)), first half, with Part V, Lemma 3.1 and (3.3)
(`D` is nonnegative and additive on walks, including partial edge traversals, on one full event). On
that event, for
every parametrized walk, the defect of every forward subinterval inside the covering periods `[i₀,
i₁)` is
nonnegative and at most the sum of the defects of those periods — also for intervals selected after
observing the
road (the bound is pathwise and simultaneous).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- On one full event, every forward subinterval defect is between `0` and the sum of the covering
period defects
(Part V, Section 3.2). -/
theorem coveringDefect_pathwise
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (n : ℕ+) :
    ∀ᵐ ω ∂P, ∀ (q : ParametrizedWalk) (i₀ i₁ : ℤ) (a b : ℝ),
      cutParameter q i₀ ≤ a → a ≤ b → b ≤ cutParameter q i₁ →
        0 ≤ occurrenceDefect f.h n ω q a b ∧
        occurrenceDefect f.h n ω q a b ≤
          ∑ i ∈ Finset.Ico i₀ i₁,
            occurrenceDefect f.h n ω q (cutParameter q i) (cutParameter q (i + 1)) := by
  filter_upwards [(potential_integrable P F hPF p hp hMoment hAtom μ hμ f n).2.2] with ω hfin
  intro q i₀ i₁ a b ha hab hb
  exact CoveringDefectPathwiseAux.covering_pathwise (fun x => hfin x) q i₀ i₁ a b ha hab hb

end AhlbergHoffman.Strict.Improvement
