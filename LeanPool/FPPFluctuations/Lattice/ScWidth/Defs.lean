/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Defs

/-!
# Symmetric transverse width

The width (w) in `scales.tex`, equations `sym` and `width`, is defined by a
supremum in the physical transverse coordinate.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

/-- Supremal transverse width whose norm second difference stays within the fluctuation budget.
-/
noncomputable def scWidth (μ : PtNorm 1) (n t Q : ℝ) : ℝ :=
  sSup {w : ℝ | 0 < w ∧ n * secondDiff μ t (w / n) ≤ Q}

end FPPLattice

end
