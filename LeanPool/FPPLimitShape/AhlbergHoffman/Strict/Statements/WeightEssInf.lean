/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Combinatorics.SimpleGraph.Init
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights

/-!
# `weightEssInf`

Author-approved statement surface (S2); theorem goals remain unproved.
Source: proof.md:13-19 (essential infimum).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict

/-- The essential lower endpoint of a probability law on finite nonnegative weights. -/
noncomputable def weightEssInf (F : Measure ℝ≥0) : ℝ≥0 :=
  sSup {a : ℝ≥0 | F (Iio a) = 0}
end AhlbergHoffman.Strict
