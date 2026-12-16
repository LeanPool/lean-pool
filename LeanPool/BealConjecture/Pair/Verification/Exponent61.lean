/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Pair.Ranges

/-! # Pair-sieve verification for smaller exponent 61 -/

namespace OAI.NumberTheory.Beal.Pair.Ranges

private theorem job61And61 : Job 61 61 (exps (max 61 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job61And67 : Job 61 67 (exps (max 67 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job61And71 : Job 61 71 (exps (max 71 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job61And73 : Job 61 73 (exps (max 73 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

/-- Verify the 74-bit jobs whose smaller exponent is 61. -/
public theorem verify61 :
    Each (exps 61 73) (fun j => Job 61 j (exps (max j 5) 73) (2 ^ 74) (2 ^ 74)) :=
  ⟨job61And61,
    job61And67,
    job61And71,
    job61And73,
    True.intro⟩

end OAI.NumberTheory.Beal.Pair.Ranges
