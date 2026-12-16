/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Probability.ProductMeasure
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.Inputs
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.World

/-!
# Auxiliary lemmas for `worldTranslate_measurePreserving`

A product law is preserved by a coordinatewise map whose coordinates each preserve the corresponding
factor
(`measurePreserving_infinitePi_map`). The lattice translation of one label's input, a private array
and a copy of
the edge weights, preserves their product law (`measurePreserving_labelShift`); it is the coordinate
map applied
label by label to the world.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace AhlbergHoffman.Strict.Improvement

/-- A coordinatewise map of a product, each coordinate preserving its factor, preserves the product
law.
-/
theorem measurePreserving_infinitePi_map {K X : Type*} [MeasurableSpace X] (μ : K → Measure X)
    [∀ k, IsProbabilityMeasure (μ k)] (T : K → X → X) (hT : ∀ k, MeasurePreserving (T k) (μ k) (μ
      k)) :
    MeasurePreserving (fun x : K → X => fun k => T k (x k)) (Measure.infinitePi μ)
      (Measure.infinitePi μ) := by
  refine ⟨measurable_pi_iff.2 fun k => (hT k).measurable.comp (measurable_pi_apply k), ?_⟩
  rw [Measure.infinitePi_map_pi μ fun k => (hT k).measurable]
  exact congrArg Measure.infinitePi (funext fun k => (hT k).map_eq)

/-- The lattice translation of one label's input preserves the law of the label's input. -/
theorem measurePreserving_labelShift {P : Measure Config} [IsProbabilityMeasure P]
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F) (U : PrivateField)
    (z : ℤ × ℤ) :
    letI := U.sampleMeasurable
    MeasurePreserving
      (fun q : LabelInput U => ((q.1 ∘ ⇑(U.shift z), q.2 ∘ ⇑(Bridge.edgeShift z)) : LabelInput U))
      ((Measure.infinitePi U.law).prod P) ((Measure.infinitePi U.law).prod P) := by
  let := U.sampleMeasurable
  have : ∀ i, IsProbabilityMeasure (U.law i) := U.probability
  exact (Roads.measurePreserving_privateShift U z).prod
    (by simpa only [coe_compEquiv] using Bridge.measurePreserving_edgeShift z hPF)

end AhlbergHoffman.Strict.Improvement
