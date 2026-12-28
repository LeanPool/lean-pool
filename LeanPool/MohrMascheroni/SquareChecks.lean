/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.MohrMascheroni.SquareSearch

/-!
# The computations for the inscribed square

The kernel of Lean evaluates the checks of `Search.lean` and `SquareSearch.lean` on the states of
`States.lean`.
-/

public section

namespace MohrMascheroni

theorem square_steps : (squareStart.all fun s ↦ stepOK s squareOne) = true ∧
    (squareOne.all fun s ↦ stepOK s squareTwo) = true := by
  decide +kernel

theorem square_avoids : squareTwo.all (noSquare ⟨4, 0⟩) = true := by
  decide +kernel

end MohrMascheroni
