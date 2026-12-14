/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Access
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BoxExcessIntegrableAux

/-!
# Integrability and measurability of the box excess (Part V, Proposition 7.1)

Source: Part V, Section 7.1 ("The boundary walk has integrable cost, being covered by finitely many
complete road periods. The displacement
is bounded. The box minimum is attained by a simple path, taking the first such path in a fixed
relative order and the empty word for coincident
ends. These bounds and the finite word list give integrability and measurability, including at zero
costs."), Part V, Section 7.1 ("Costs are
integrable at fixed `L, n` by the finite list of possible box minima and grid journeys.").
For every `S`, site `z` and scale `n` (large, divisible) the box excess `boxExcess π S z` is a
measurable and integrable function of the
world. Measurability: the restricted passage time is a countable infimum (over walks) of measurable
costs, the corners are measurable
(`gridJourney_measurable`). Integrability: from below by `boxExcess_ge_potential` (the corner
potentials are integrable,
`gridCorner_potential_mean`), from above by the raw excess of the walk along the bottom and right
roads between the three corner
intersections, which lies in the box graph (tracking, margin `2`, Part V, Section 7.1) and is the
grid journey from `(z₁ - S/2, z₂ - S/2)` to
`(z₁ + S/2, z₂ + S/2)` (integrable by `gridJourney_decomposition`, `gridCorner_potential_mean`,
`gridJourney_measurable` and the ingredients of `gridJourney_condMean`, with
`coveringDefect_mean`): `boxExcess ≤ gridJourneyExcess` a.s.
Used by `chainBoxExcess_lower`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The box excess is a measurable integrable function of the world (Part V, Section 7.1). -/
theorem boxExcess_integrable
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) :
    ∃ q N : ℕ+, ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) → N ≤ n → ∀ π : RoadPair P g n, ∀ (S : ℕ) (z : ℤ × ℤ),
      letI : MeasurableSpace (World π.U (Bool × ℤ)) := worldMeasurableSpace π.U (Bool × ℤ)
      Measurable (boxExcess π S z) ∧ Integrable (boxExcess π S z) (worldLaw P π.U (Bool × ℤ)) := by
  exact BoxExcessIntegrableAux.boxExcess_integrable_aux P F hPF p hp hMoment hAtom μ hμ f g

end AhlbergHoffman.Strict.Improvement
