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

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Statements.Roads.ParametrizedWalk

/-!
# `cutParameter`

Author-approved statement surface (S2); theorem goals remain unproved.
Source: proof.md:270; R415 roads-and-gauges.tex:150-164 (first occurrence).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict

/-- The occurrence coordinate of the first hit of nominal level `t`. -/
noncomputable def cutParameter (p : ParametrizedWalk) (t : ℝ) : ℝ :=
  sInf {u : ℝ | t ≤ p.1.2 u}

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end AhlbergHoffman.Strict
-- FROZEN_ANCHOR_SUFFIX_END
