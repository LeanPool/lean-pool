/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScCell.Defs

/-! Oriented reduced costs and edge geometry for the dyadic cell chain. -/

@[expose] public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Place `p` relative to `o`, reversing its displacement in the backward chart. -/
def upperCellPlace (o : Vertex 1) (back : Bool) (p : Vertex 1) : Vertex 1 :=
  if back then o - p else o + p

/-- Passage-time cost in the placed cell after subtracting its linear prediction. -/
noncomputable def upperCellCost (μ : PtNorm 1) (t b : ℝ) (o : Vertex 1)
    (back : Bool) (ω : Config 1) (p q : Vertex 1) : ℝ :=
  (passageTime ω (upperCellPlace o back p) (upperCellPlace o back q) : ℝ) -
    scLinear μ t b (q - p)

/-- The length, slope-offset and rounding constraints on an upper-cell displacement. -/
def upperCellEdgeFits (n t w θ δ : ℝ) (d : Vertex 1) (y : ℝ) : Prop :=
  n * δ / 4 ≤ (d.1 : ℝ) ∧ (d.1 : ℝ) ≤ 2 * n * δ ∧
    |y| ≤ θ * δ ∧ |(d.2 0 : ℝ) - t * d.1 - w * y| ≤ 3 ∧ |(d.2 0 : ℝ)| ≤ 3 * d.1

end FPPCurvature
