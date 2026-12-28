/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.MohrMascheroni.SquareSearch

/-!
# The computations of the lower bounds

The kernel of Lean evaluates the checks of `Search.lean` and `SquareSearch.lean` on the states of
`States.lean`.
-/

public section

namespace MohrMascheroni

theorem midpoint_steps : (midpointStart.all fun s ↦ stepOK s midpointOne) = true ∧
    (midpointOne.all fun s ↦ stepOK s midpointTwo) = true := by
  decide +kernel

theorem center_steps : (centerStart.all fun s ↦ stepOK s centerOne) = true ∧
    (centerOne.all fun s ↦ stepOK s centerTwo) = true := by
  decide +kernel

theorem square_steps : (squareStart.all fun s ↦ stepOK s squareOne) = true ∧
    (squareOne.all fun s ↦ stepOK s squareTwo) = true := by
  decide +kernel

/-- No circle through the midpoint can be drawn after three circles. -/
theorem midpoint_avoids : midpointTwo.all (avoids (⟨1, 0⟩, ⟨0, 0⟩)) = true := by
  decide +kernel

/-- No circle through the centre can be drawn after three circles. -/
theorem center_avoids : centerTwo.all (avoids origin) = true := by
  decide +kernel

theorem square_avoids : squareTwo.all (noSquare ⟨4, 0⟩) = true := by
  decide +kernel

end MohrMascheroni
