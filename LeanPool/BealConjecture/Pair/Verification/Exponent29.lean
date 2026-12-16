/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Pair.Ranges

/-! # Pair-sieve verification for smaller exponent 29 -/

namespace OAI.NumberTheory.Beal.Pair.Ranges

private theorem job29And29 : Job 29 29 (exps (max 29 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job29And31 : Job 29 31 (exps (max 31 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job29And37 : Job 29 37 (exps (max 37 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job29And41 : Job 29 41 (exps (max 41 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job29And43 : Job 29 43 (exps (max 43 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job29And47 : Job 29 47 (exps (max 47 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job29And53 : Job 29 53 (exps (max 53 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job29And59 : Job 29 59 (exps (max 59 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job29And61 : Job 29 61 (exps (max 61 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job29And67 : Job 29 67 (exps (max 67 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job29And71 : Job 29 71 (exps (max 71 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job29And73 : Job 29 73 (exps (max 73 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

/-- Verify the 74-bit jobs whose smaller exponent is 29. -/
public theorem verify29 :
    Each (exps 29 73) (fun j => Job 29 j (exps (max j 5) 73) (2 ^ 74) (2 ^ 74)) :=
  ⟨job29And29,
    job29And31,
    job29And37,
    job29And41,
    job29And43,
    job29And47,
    job29And53,
    job29And59,
    job29And61,
    job29And67,
    job29And71,
    job29And73,
    True.intro⟩

end OAI.NumberTheory.Beal.Pair.Ranges
