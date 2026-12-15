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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Links
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkMeasurableAux

/-!
# Measurability of the signed link (part (0) of `phasesLocality`)

Source: Part V, Section 4.3 ("an optimizer measurable and translation covariant"), Part V, Section
3.2 (Borel coding of walks), Part V, (8.2) (`X_{j,k}` as an infimum over occurrences and
admissible crossings). The signed link `X_{j,k}` (an `EReal`, `⊤` for an empty minimization) is a
measurable function of the world, for every geometry, scale, pair,
phase, column and row. No condition on `n`. Proof: the walls' walks, cuts, gauges and corrected
costs are measurable
(`copyQuantities_measurable` for the gauges and cuts; `AdmissibleRoad.measurable_rule`); the infimum
is over the countable set of vertex
occurrences `a, a'` and finite lattice walks between the corresponding endpoints, so it is a
countable infimum of measurable `EReal`-valued functions after
rewriting the dependent walk type as `∑ (u v : ℤ × ℤ)` and walks with the constraint that `u`, `v`
are the vertex occurrences. Used by `phasesLocality` and the
integrability statements for `link`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The signed link is measurable (Part V, Section 4.3 and (8.2)). -/
theorem link_measurable
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0)
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) (n : ℕ+) (π : RoadPair P g n) (φ : ℝ) (j k : ℤ) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    Measurable (link π φ j k) := by
  -- Measurability is pointwise and does not require the distributional hypotheses.
  have _ := hPF
  have _ := hp
  have _ := hMoment
  have _ := hAtom
  have _ := hμ
  exact LinkMeasurableAux.measurable_link π φ j k

end AhlbergHoffman.Strict.Improvement
