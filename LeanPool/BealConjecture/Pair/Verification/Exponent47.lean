/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Pair.Ranges

/-! # Pair-sieve verification for smaller exponent 47 -/

namespace OAI.NumberTheory.Beal.Pair.Ranges

private theorem job47And47 : Job 47 47 (exps (max 47 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job47And53 : Job 47 53 (exps (max 53 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job47And59 : Job 47 59 (exps (max 59 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job47And61 : Job 47 61 (exps (max 61 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job47And67 : Job 47 67 (exps (max 67 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job47And71 : Job 47 71 (exps (max 71 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job47And73 : Job 47 73 (exps (max 73 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

/-- Verify the 74-bit jobs whose smaller exponent is 47. -/
public theorem verify47 :
    Each (exps 47 73) (fun j => Job 47 j (exps (max j 5) 73) (2 ^ 74) (2 ^ 74)) :=
  ⟨job47And47,
    job47And53,
    job47And59,
    job47And61,
    job47And67,
    job47And71,
    job47And73,
    True.intro⟩

end OAI.NumberTheory.Beal.Pair.Ranges
