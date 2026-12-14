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

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Statements.Roads.FlatFace

/-!
# `RoadGeometry`

Author-approved statement surface (S2); theorem goals remain unproved.
Source: proof.md:266-270; R415 roads-and-gauges.tex:97-128.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict

/-- Rational independent face-cone directions and the oblique coordinate norm. -/
structure RoadGeometry {μ : PlaneNorm} (f : FlatFace μ) where
  /-- Linear coordinates of the two road directions. -/
  frame : Plane ≃L[ℝ] (Fin 2 → ℝ)
  rational_basis : ∀ i j : Fin 2, ∃ q : ℚ, (frame.symm (Pi.single i 1)) j = (q : ℝ)
  in_cone : ∀ i : Fin 2, ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧
    frame.symm (Pi.single i 1) = α • f.a + β • f.b
  /-- Positive rational shear used in the oblique road frame. -/
  s : ℚ
  s_pos : 0 < s
  s_lt : s < 1 / 4

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end AhlbergHoffman.Strict
-- FROZEN_ANCHOR_SUFFIX_END
