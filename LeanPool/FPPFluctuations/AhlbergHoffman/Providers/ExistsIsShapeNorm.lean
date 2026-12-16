/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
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
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.AssumptionA1
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Shape.Theorem

/-!
# Proof of `AhlbergHoffman.exists_isShapeNorm`

It follows from the shape theorem of `AhlbergHoffman.Infra.Shape.Theorem`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Providers.ExistsIsShapeNorm

/-- Shape theorem under A1: the limit-shape norm exists. -/
theorem exists_isShapeNorm (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P) :
    ∃ μ : PlaneNorm, IsShapeNorm P μ :=
  AhlbergHoffman.Shape.exists_isShapeNorm P hP

end AhlbergHoffman.Providers.ExistsIsShapeNorm
