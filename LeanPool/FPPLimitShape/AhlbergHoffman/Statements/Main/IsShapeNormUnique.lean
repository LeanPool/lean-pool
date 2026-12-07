/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.Positivity.Finset
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Providers.IsShapeNormUnique

/-!
# `isShapeNorm_unique`

Uniqueness follows from the directional limits at one root, as in Armstrong and
Bou-Rabee, Part I, Section 2, after (1.2).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman

/-- At most one norm satisfies the shape theorem. -/
theorem isShapeNorm_unique (P : Measure Config) [IsProbabilityMeasure P] {μ ν : PlaneNorm}
    (hμ : IsShapeNorm P μ) (hν : IsShapeNorm P ν) : μ = ν :=
  AhlbergHoffman.Providers.IsShapeNormUnique.isShapeNorm_unique P hμ hν
end AhlbergHoffman
