/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.Probability.HasLaw
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Statements.Roads.ParametrizedWalk
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.ToPlane
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# `walkPoint`

Author-approved statement surface (S2); theorem goals remain unproved.
Source: proof.md:256-258,270; R415 roads-and-gauges.tex:92,130-177.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict

/-- Microscopic position at an occurrence coordinate, affine along each oriented edge. -/
noncomputable def walkPoint (p : ParametrizedWalk) (u : ℝ) : Plane :=
  let i := ⌊u⌋
  (1 - (u - i)) • toPlane (p.1.1 i) + (u - i) • toPlane (p.1.1 (i + 1))

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end AhlbergHoffman.Strict
-- FROZEN_ANCHOR_SUFFIX_END
