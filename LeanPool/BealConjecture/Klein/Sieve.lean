/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Klein.Params
import LeanPool.BealConjecture.Klein.SieveVerifySyzygy
import LeanPool.BealConjecture.Klein.SieveVerifyBoxes
import LeanPool.BealConjecture.Klein.SieveSyzygyProof
import LeanPool.BealConjecture.Klein.SieveBoxesProof

/-!
# The syzygy sieve and box sieve for (3,4,7)

-/

namespace OAI.NumberTheory.Beal.Klein.Sieve

public theorem siftGoal : SiftGoal := Syzygy.sound Syzygy.verified

public theorem boxGoal : BoxGoal := Boxes.sound Boxes.verified

end OAI.NumberTheory.Beal.Klein.Sieve
