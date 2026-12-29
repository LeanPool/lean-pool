/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.World
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrepareTrackingAux

/-!
# Helpers for `copyWalk_tracking`

* `walkPoint_translateWalk`: translating a parametrized walk by a lattice vector `z` moves its walk
point by
  `toPlane z`.
* `tracking_translateWalk`: the tracking quantity of the translated walk, with the translation `z/n`
removed, equals the
  tracking quantity of the untranslated walk.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The walk point of a translated walk is the translate of the walk point. -/
theorem walkPoint_translateWalk (p : ParametrizedWalk) (z : ℤ × ℤ) (u : ℝ) :
    walkPoint (translateWalk p z) u = walkPoint p u + toPlane z := by
  simp only [walkPoint, translateWalk, toPlane_add_lattice]
  module

/-- Removing the translation `z/n` from the tracking quantity of a translated walk gives that of the
original walk.
-/
theorem tracking_translateWalk (n : ℕ+) (d : Plane) (p : ParametrizedWalk) (z : ℤ × ℤ) (u : ℝ) :
    (1 / (n : ℝ)) • walkPoint (translateWalk p z) u - (1 / (n : ℝ)) • toPlane z -
        (translateWalk p z).val.2 u • d =
      (1 / (n : ℝ)) • walkPoint p u - p.val.2 u • d := by
  rw [walkPoint_translateWalk, smul_add]
  show _ = _
  abel

end AhlbergHoffman.Strict.Improvement
