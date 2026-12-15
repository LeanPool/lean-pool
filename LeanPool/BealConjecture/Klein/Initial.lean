/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Klein.Theory
import LeanPool.BealConjecture.Klein.InitialGlobal
import LeanPool.BealConjecture.Klein.InitialLocal
import LeanPool.BealConjecture.Klein.InitialRun

/-!
# (3,4,7): from a solution to a lattice and candidate

-/


namespace OAI.NumberTheory.Beal.Klein.Initial

public theorem candidateGoal : SiftGoal → CandidateGoal :=
  candidate_of_local (local_of_checked checked)

end OAI.NumberTheory.Beal.Klein.Initial
