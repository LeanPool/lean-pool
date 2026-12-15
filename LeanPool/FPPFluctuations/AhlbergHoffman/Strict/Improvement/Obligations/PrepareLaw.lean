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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.World
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrepareLawAux

/-!
# The law of a prepared road

Source: Part V, Section 3.2 ("Replace the other weights supplied to its rule by fresh iid private
coordinates at the original
midpoints. This product input has the original law."). For a pair `π`, a world over `Λ` and a copy
`c`, the input actually
read by the prepared copy, namely the configuration equal to the physical one on the strip
`stripEdges g n (copyDirection g c)
c.shift` and to the label's private copy elsewhere, together with the label's private array, has the
law
`P ⊗ (product law of the field)` of an unprepared rule: the map
`x ↦ (mixConfig strip x.1 (x.2 c.label).2, (x.2 c.label).1)` is measure preserving from `worldLaw P
π.U Λ` to
`P.prod (Measure.infinitePi π.U.law)`.
Proof: the three components (physical weights, the label's private array and the label's private
weight copy) are
independent under the world law, `P` is the iid product `infinitePi` of `F` (`IsIIDWeights`), and
the mixed configuration
takes each coordinate from an independent iid copy, so it is iid of law `F`, independent of the
array (uniqueness of a
measure by its values on cylinders). Measurability is clear (each coordinate is selected by the
fixed set `E`).
Used by `prepare_tracking` and `copyPeriodDefect_mean`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The prepared input of a road copy has the law of an unprepared input (Part V, Section 3.2). -/
theorem prepare_law
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (_hp : 1 < p)
    (_hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (_hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (_hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) (n : ℕ+) (π : RoadPair P g n) {Λ : Type}
    (c : RoadCopy Λ) :
    letI := worldMeasurableSpace π.U Λ
    letI := π.U.sampleMeasurable
    MeasurePreserving
      (fun x : World π.U Λ =>
        (mixConfig (stripEdges g n (copyDirection g c) c.shift) x.1 (x.2 c.label).2,
          (x.2 c.label).1))
      (worldLaw P π.U Λ) (P.prod (Measure.infinitePi π.U.law)) := by
  let := worldMeasurableSpace π.U Λ
  let := π.U.sampleMeasurable
  have : ∀ i, IsProbabilityMeasure (π.U.law i) := π.U.probability
  have hL := measurePreserving_eval_prod_infinitePi P
    ((Measure.infinitePi π.U.law).prod P) c.label
  have hM := measurePreserving_mixConfig_prod hPF
    (stripEdges g n (copyDirection g c) c.shift) (Measure.infinitePi π.U.law)
  exact hM.comp hL

end AhlbergHoffman.Strict.Improvement
