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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Conditioning
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MergeWorldMeasurePreservingAux

/-!
# Product integration over the inputs outside a region

Source: Part V, Section 4.2 ("For a deterministic region `I` write `𝓕_I` for these inputs and `𝓒_I F
= E[F | 𝓕_I] - E F`. For a
variable supported in `N`, conditioning on `I` integrates exactly the coordinates outside `I ∩ N`.
This follows by product
integration"), Part V, Section 7.1 ("define the conditional mean by the product integral over all
unobserved coordinates"). Generic. Under
`worldLaw` the coordinates of a world (the physical weight of each edge, for each label the private
copy of each edge weight
and the private array) are independent, so replacing the coordinates located outside `I` of a world
`x` by those of an
independent copy `y` gives a world with the world law again: `(x, y) ↦ mergeWorld I x y` pushes
`worldLaw ⊗ worldLaw` to
`worldLaw`. Proof: the law is a product over the countable set of coordinates (`IsIIDWeights`,
`Measure.infinitePi`, `Measure.prod`), and `mergeWorld` selects each coordinate from one of two
independent factors by a
fixed rule. Used by `centeredCond_L1`, `localMajorant` and the locality statements.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Merging two independent worlds along a region has the world law (Part V, Section 4.2). -/
theorem mergeWorld_measurePreserving
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (U : PrivateField) {Λ : Type} (I : Set Plane) :
    letI := worldMeasurableSpace U Λ
    MeasurePreserving (fun z : World U Λ × World U Λ => mergeWorld I z.1 z.2)
      ((worldLaw P U Λ).prod (worldLaw P U Λ)) (worldLaw P U Λ) := by
  exact mergeWorld_measurePreserving_core P F hPF U I

end AhlbergHoffman.Strict.Improvement
