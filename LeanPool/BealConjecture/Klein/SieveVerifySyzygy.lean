/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Klein.SieveSyzygy

/-! Verification by kernel reduction, task by task. -/

namespace OAI.NumberTheory.Beal.Klein.Sieve.Syzygy


public theorem verified : Run := by
  repeat' apply And.intro
  all_goals
    first
    | apply True.intro
    | decide +kernel

end OAI.NumberTheory.Beal.Klein.Sieve.Syzygy
