/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Shape.Unique

/-!
# Proof of `AhlbergHoffman.isShapeNorm_unique`
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Providers.IsShapeNormUnique

/-- At most one norm satisfies the shape theorem. -/
theorem isShapeNorm_unique (P : Measure Config) [IsProbabilityMeasure P] {μ ν : PlaneNorm}
    (hμ : IsShapeNorm P μ) (hν : IsShapeNorm P ν) : μ = ν :=
  AhlbergHoffman.Shape.isShapeNorm_unique P hμ hν

end AhlbergHoffman.Providers.IsShapeNormUnique
