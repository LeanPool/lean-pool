/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi

/-! Finite two-sided Gaussian walks on an integer grid. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

/-- Edges of the grid from `-K` to `K`, indexed by their left endpoint. -/
abbrev GridEdge (K : ℕ) : Type := ↥(Finset.Ico (-(K : ℤ)) (K : ℤ))

/-- The oriented coefficient of edge `j` in the path from zero to `i`. -/
def gridCoeff (i j : ℤ) : ℝ :=
  if 0 ≤ j ∧ j < i then 1 else if i ≤ j ∧ j < 0 then -1 else 0

/-- The walk with increments `ξ`, started at zero. -/
def gridWalk {K : ℕ} (ξ : GridEdge K → ℝ) (i : ℤ) : ℝ :=
  ∑ j : GridEdge K, gridCoeff i (j : ℤ) * ξ j

/-- The product law of centered Gaussian increments of variance `v`. -/
noncomputable def gaussIncrLaw (ι : Type*) [Fintype ι] (v : ℝ≥0) : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι => gaussianReal 0 v

/-- The maximum absolute value of the walk on the grid from `-k` to `k`. -/
noncomputable def gridWalkMax {K : ℕ} (k : ℕ) (ξ : GridEdge K → ℝ) : ℝ :=
  ⨆ i : ↥(Finset.Icc (-(k : ℤ)) (k : ℤ)), |gridWalk ξ (i : ℤ)|

end FPPCurvature
