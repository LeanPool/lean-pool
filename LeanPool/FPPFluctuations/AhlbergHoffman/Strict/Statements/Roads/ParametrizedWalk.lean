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
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.Grid
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-!
# `ParametrizedWalk`

Author-approved statement surface (S2); theorem goals remain unproved.
Source: proof.md:270; R415 roads-and-gauges.tex:130-177 (occurrence coding).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict

/-- A two-sided edge-occurrence sequence and a proper monotone continuous nominal clock.
The integer labels are normalized at the first vertex occurrence of nonnegative nominal level. -/
def ParametrizedWalk : Type :=
  {p : (ℤ → ℤ × ℤ) × C(ℝ, ℝ) //
    (∀ i : ℤ, grid.Adj (p.1 i) (p.1 (i + 1))) ∧
    Monotone p.2 ∧ Tendsto p.2 atBot atBot ∧ Tendsto p.2 atTop atTop ∧
    (∀ a b : ℝ, {i : ℤ | p.2 i ≤ b ∧ a ≤ p.2 (i + 1)}.Finite) ∧
    p.2 (-1) < 0 ∧ 0 ≤ p.2 0}

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end AhlbergHoffman.Strict
-- FROZEN_ANCHOR_SUFFIX_END
