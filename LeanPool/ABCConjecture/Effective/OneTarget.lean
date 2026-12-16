/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.Effective.Criterion
import LeanPool.ABCConjecture.Effective.Assembly
import LeanPool.ABCConjecture.Effective.Fold.SimultaneousTransport
import LeanPool.ABCConjecture.Effective.Price.RepeatedTarget

/-! # The one-target obstruction for effective abc -/

namespace OAI.NumberTheory.ABC.Effective

/-- Simultaneous transport and the price obstruction rule out a single saving target. -/
public theorem one_target : Criterion :=
  Assembly.criterion_of_transport Fold.simultaneous_transport Price.obstruction

end OAI.NumberTheory.ABC.Effective
