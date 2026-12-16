/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Block
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CompletionWorldLawAux

/-!
# Product completions

Source: Part V, Section 9.1 ("Retain the physical weights with midpoint in the band ... and supply
fresh iid weights
elsewhere. In this product environment ...") and Part V, Section 9.3 (the alternative environment:
"Use fresh iid replacements
elsewhere to make one product environment for this alternative"). For every completion `κ` the map
`completionWorld π L κ : World π.U BlockLabel → World π.U (Bool × ℤ)` carries the master law
`worldLaw P π.U BlockLabel` to the law `worldLaw P π.U (Bool × ℤ)` of the grid world: the new
weights take each edge
from the independent iid physical configuration (edges in the retained set) or from the independent
iid fresh
configuration `(x.2 (κ, none)).2` (all other edges), so they are iid of law `F`, independent of the
physical-label
inputs; and `completionLabel κ` is injective (`(false, 0)` goes to `(primary, some (false, 0))`,
every other label
`ℓ` to `(κ, some ℓ)` or `(primary, some ℓ)`, and none of these is a `(κ, none)` label), so the
private arrays and
private weight copies of the grid labels are independent with the product law.
Proof: as `prepare_law`: uses `IsIIDWeights` (the weights are an independent family), uniqueness of
a product
measure by its values on cylinders; measurability of `mixConfig` is coordinatewise.
Used by every statement about the completed worlds: the lemmas of Section 9 (`primaryNode_spec` to
`blockRoad`) transfer almost-sure and distributional statements
for the grid world (Sections 4 to 8: `crossingVertex_spec`, `link_lt_top`, `phasesLocality`, `gauge`
bounds) to the
master world.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Every completion of the master world has the law of the grid world (Part V, Sections 9.1 and
9.3).
-/
theorem completionWorld_law
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) (n : ℕ+) (π : RoadPair P g n) (L : ℕ) (κ : Completion) :
    letI := worldMeasurableSpace π.U BlockLabel
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    MeasurePreserving (completionWorld π L κ) (worldLaw P π.U BlockLabel) (worldLaw P π.U (Bool ×
      ℤ)) := by
  have _ := hp
  have _ := hMoment
  have _ := hAtom
  have _ := hμ
  exact CompletionWorldLawAux.completion_law hPF π L κ

end AhlbergHoffman.Strict.Improvement
