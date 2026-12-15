/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! Combine the trim, transfer, and replacement costs before attaching the witnesses. -/

public section

namespace FPPCurvature

/-- Add the three corrected segments and the crossing to the two retained band segments. -/
theorem restore_splice_cost_budget
    {first left adjust right last newFirst newLeft crossing newAdjust newRight newLast
      core trimErr trimBudget repairErr : ℝ}
    (htrim : first + left + adjust + right + last ≤ core + trimErr)
    (htrimErr : trimErr ≤ trimBudget)
    (hleft : newLeft = left) (hright : newRight = right)
    (hrepair : newFirst + crossing + newAdjust + newLast ≤ first + adjust + last + repairErr) :
    newFirst + newLeft + crossing + newAdjust + newRight + newLast ≤ core + (trimBudget +
      repairErr) := by
  linarith only [htrim, htrimErr, hleft, hright, hrepair]

end FPPCurvature
