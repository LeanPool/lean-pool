/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.Obstruction
import LeanPool.ABCConjecture.Assembly.Reduction
import LeanPool.ABCConjecture.Cost.Main

/-!
# The finite obstruction theorem

Combining assembly (§§5–8) with the tensor price argument (§§9–12).
-/

namespace OAI.NumberTheory.ABC

/-- Finite obstruction (§2; for the precise version see `ABC.Obstruction`). -/
public theorem finite_obstruction : FiniteObstruction :=
  Assembly.reduction Cost.no_transport

end OAI.NumberTheory.ABC
