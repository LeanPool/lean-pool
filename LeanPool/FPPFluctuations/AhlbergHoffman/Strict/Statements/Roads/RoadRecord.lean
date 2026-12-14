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

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Statements.Roads.CutParameter
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Statements.Roads.WalkPoint
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Topology.List

/-!
# `roadRecord`

Author-approved statement surface (S2); theorem goals remain unproved.
Source: proof.md:270; R415 roads-and-gauges.tex:163-177 (finite local record).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict

/-- The full closed nominal-window record, including pauses at both endpoints.
The two positions record even a singleton window with no positive-length occurrence.
Each list entry keeps its oriented edge, endpoint fractions, and whole nominal map. -/
noncomputable def roadRecord (p : ParametrizedWalk) (a b : ℝ) (_hab : a ≤ b) :
    (Plane × Plane) × List (((ℤ × ℤ) × (ℤ × ℤ)) × (ℝ × ℝ) × C(unitInterval, ℝ)) :=
  let l := cutParameter p a
  let r := sSup {u : ℝ | p.1.2 u ≤ b}
  ((walkPoint p l, walkPoint p r),
    (List.range ((⌈r⌉ - ⌊l⌋).toNat + 1)).filterMap fun k =>
      let i : ℤ := ⌊l⌋ + k
      let u := max l (i : ℝ)
      let v := min r ((i : ℝ) + 1)
      if u < v then
        some ((p.1.1 i, p.1.1 (i + 1)), (u - i, v - i),
          ⟨fun t => p.1.2 (u + (t : ℝ) * (v - u)),
            p.1.2.continuous.comp (by fun_prop)⟩)
      else none)
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end AhlbergHoffman.Strict
-- FROZEN_ANCHOR_SUFFIX_END
