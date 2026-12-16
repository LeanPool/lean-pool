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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WorldTranslateMeasurePreservingAux

/-!
# Lattice translation of a world preserves the world law

Source: Part V, Section 5 ("The physical iid inputs, road-indexed private inputs and the formula for
the local potential commute in law with these
translations"), Part V, Section 5 ("Translations move all locations and road labels together"), Part
V, Section 4.2 (the translated gauge). Generic. For `z : ℤ × ℤ` the map `T_z` of
worlds that composes the physical weights and each label's private weight copy with
`Bridge.edgeShift z` and each private array with `U.shift z` (the map
of `markedGauge_translate`) preserves the world law. Proof: `Bridge.measurePreserving_edgeShift` for
the iid weights
(`IsIIDWeights`), and for the product of private arrays that `Measure.infinitePi` is invariant under
a permutation of the index set along which the coordinate laws are
constant (`PrivateField.law_shift`), applied label by label inside the product over labels. Used by
`link_law_translate` and `copyWalk_tracking`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Lattice translation of a world preserves the world law (Part V, Section 5). -/
theorem worldTranslate_measurePreserving
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (U : PrivateField) {Λ : Type} (z : ℤ × ℤ) :
    letI := worldMeasurableSpace U Λ
    MeasurePreserving
      (fun x : World U Λ =>
        ((x.1 ∘ ⇑(Bridge.edgeShift z),
          fun ℓ => ((x.2 ℓ).1 ∘ ⇑(U.shift z), (x.2 ℓ).2 ∘ ⇑(Bridge.edgeShift z))) : World U Λ))
      (worldLaw P U Λ) (worldLaw P U Λ) := by
  let := U.sampleMeasurable
  have : ∀ i, IsProbabilityMeasure (U.law i) := U.probability
  have hA : MeasurePreserving (fun ω : Config => ω ∘ ⇑(Bridge.edgeShift z)) P P := by
    simpa only [coe_compEquiv] using Bridge.measurePreserving_edgeShift z hPF
  have hB := measurePreserving_infinitePi_map (fun _ : Λ => (Measure.infinitePi U.law).prod P)
    (fun _ => fun q : LabelInput U => ((q.1 ∘ ⇑(U.shift z), q.2 ∘ ⇑(Bridge.edgeShift z)) :
      LabelInput U))
    (fun _ => measurePreserving_labelShift hPF U z)
  exact hA.prod hB

end AhlbergHoffman.Strict.Improvement
