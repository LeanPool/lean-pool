/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Pair.Ranges

/-! # Pair-sieve verification for smaller exponent 73 -/

namespace OAI.NumberTheory.Beal.Pair.Ranges

private theorem job73And73 : Job 73 73 (exps (max 73 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

/-- Verify the 74-bit jobs whose smaller exponent is 73. -/
public theorem verify73 :
    Each (exps 73 73) (fun j => Job 73 j (exps (max j 5) 73) (2 ^ 74) (2 ^ 74)) :=
  ⟨job73And73,
    True.intro⟩

end OAI.NumberTheory.Beal.Pair.Ranges
