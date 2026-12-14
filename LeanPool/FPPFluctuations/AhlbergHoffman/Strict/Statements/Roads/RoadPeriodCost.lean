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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Statements.Roads.CutParameter
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.Config
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Int.Interval

/-!
# `roadPeriodCost`

Author-approved statement surface (S2); theorem goals remain unproved.
Source: proof.md:13,270-276; R415 roads-and-gauges.tex:92,157,179-217.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict

/-- Physical cost of the period from the first cut at `i` to the first cut at `i+1`.
Edge occurrences, including repetitions and zero-cost traversals, are charged separately. -/
noncomputable def roadPeriodCost (ω : Config) (p : ParametrizedWalk) (i : ℤ) : ℝ :=
  let l := cutParameter p i
  let r := cutParameter p (i + 1)
  ∑ k ∈ Finset.Icc ⌊l⌋ ⌈r⌉,
    max 0 (min r ((k : ℝ) + 1) - max l (k : ℝ)) *
      (ω ⟨s(p.1.1 k, p.1.1 (k + 1)), p.2.1 k⟩ : ℝ)

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end AhlbergHoffman.Strict
-- FROZEN_ANCHOR_SUFFIX_END
