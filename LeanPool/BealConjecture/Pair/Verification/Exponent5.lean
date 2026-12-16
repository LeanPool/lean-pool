/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Pair.Ranges

/-! # Pair-sieve verification for smaller exponent 5 -/

namespace OAI.NumberTheory.Beal.Pair.Ranges

private theorem job5And5 : Job 5 5 (exps (max 5 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job5And7 : Job 5 7 (exps (max 7 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job5And11 : Job 5 11 (exps (max 11 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job5And13 : Job 5 13 (exps (max 13 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job5And17 : Job 5 17 (exps (max 17 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job5And19 : Job 5 19 (exps (max 19 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job5And23 : Job 5 23 (exps (max 23 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job5And29 : Job 5 29 (exps (max 29 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job5And31 : Job 5 31 (exps (max 31 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job5And37 : Job 5 37 (exps (max 37 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job5And41 : Job 5 41 (exps (max 41 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job5And43 : Job 5 43 (exps (max 43 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job5And47 : Job 5 47 (exps (max 47 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job5And53 : Job 5 53 (exps (max 53 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job5And59 : Job 5 59 (exps (max 59 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job5And61 : Job 5 61 (exps (max 61 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job5And67 : Job 5 67 (exps (max 67 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job5And71 : Job 5 71 (exps (max 71 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job5And73 : Job 5 73 (exps (max 73 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

/-- Verify the 74-bit jobs whose smaller exponent is 5. -/
public theorem verify5 :
    Each (exps 5 73) (fun j => Job 5 j (exps (max j 5) 73) (2 ^ 74) (2 ^ 74)) :=
  ⟨job5And5,
    job5And7,
    job5And11,
    job5And13,
    job5And17,
    job5And19,
    job5And23,
    job5And29,
    job5And31,
    job5And37,
    job5And41,
    job5And43,
    job5And47,
    job5And53,
    job5And59,
    job5And61,
    job5And67,
    job5And71,
    job5And73,
    True.intro⟩

end OAI.NumberTheory.Beal.Pair.Ranges
