/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Pair.Ranges

/-! # Pair-sieve verification for smaller exponent 67 -/

namespace OAI.NumberTheory.Beal.Pair.Ranges

private theorem job67And67 : Job 67 67 (exps (max 67 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job67And71 : Job 67 71 (exps (max 71 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job67And73 : Job 67 73 (exps (max 73 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

/-- Verify the 74-bit jobs whose smaller exponent is 67. -/
public theorem verify67 :
    Each (exps 67 73) (fun j => Job 67 j (exps (max j 5) 73) (2 ^ 74) (2 ^ 74)) :=
  ⟨job67And67,
    job67And71,
    job67And73,
    True.intro⟩

end OAI.NumberTheory.Beal.Pair.Ranges
