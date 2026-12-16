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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Access
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.GridJourneyMeasurableAux

/-!
# Measurability of the grid journey (`access:collection`)

Source: Part V, Section 7.1 ("These bounds and the finite word list give integrability and
measurability"), Part V, Proposition 7.1 and Section 7.1 and the standard Borel
coding of parametrized walks (Part V, Section 3.2: "Measurability of a parametrized walk is
understood in the following standard Borel coding").
The canonical crossings (`crossingVertex`: least occurrence indices among countably many measurable
conditions on the records of two copies,
each a measurable function of the world, `AdmissibleRoad.measurable_rule`), the occurrence costs
`forwardExcess` and hence the journey excess
`gridJourneyExcess` (with the convention `none ↦ 0`) are measurable functions of the world. No
hypothesis on `n`, the pair or the geometry.
Proof: measurability of `copyWalk` through `mixConfig` and the translation, of `sInf` over countable
sets of integers, of the
fractional occurrence cost, a finite sum of measurable terms.
Used by `gridJourney_condMean` and `chainBoxExcess_lower`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The grid journey excess is a measurable function of the world (Part V, Sections 3.2 and 7.1). -/
theorem gridJourney_measurable
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0)
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) (n : ℕ+) (π : RoadPair P g n) (i j i' j' : ℤ) :
    letI : MeasurableSpace (World π.U (Bool × ℤ)) := worldMeasurableSpace π.U (Bool × ℤ)
    Measurable (fun x => (gridJourneyExcess π i j i' j' x).getD 0) := by
  -- The distributional hypotheses are unnecessary for this pointwise measurability statement.
  have _ := hPF
  have _ := hp
  have _ := hMoment
  have _ := hAtom
  have _ := hμ
  exact gridJourneyExcess_getD_measurable π i j i' j'

end AhlbergHoffman.Strict.Improvement
