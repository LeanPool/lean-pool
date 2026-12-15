/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Pair.Ranges

/-! # Pair-sieve verification for first exponent three -/

namespace OAI.NumberTheory.Beal.Pair.Ranges

private theorem job3And7 : Job 3 7 (exps 7 103) (2 ^ 102) (2 ^ 102) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job3And11 : Job 3 11 (exps 11 103) (2 ^ 102) (2 ^ 102) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job3And13 : Job 3 13 (exps 13 103) (2 ^ 102) (2 ^ 102) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job3And17 : Job 3 17 (exps 17 103) (2 ^ 102) (2 ^ 102) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job3And19 : Job 3 19 (exps 19 103) (2 ^ 102) (2 ^ 102) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job3And23 : Job 3 23 (exps 23 103) (2 ^ 102) (2 ^ 102) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job3And29 : Job 3 29 (exps 29 103) (2 ^ 102) (2 ^ 102) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job3And31 : Job 3 31 (exps 31 103) (2 ^ 102) (2 ^ 102) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job3And37 : Job 3 37 (exps 37 103) (2 ^ 102) (2 ^ 102) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job3And41 : Job 3 41 (exps 41 103) (2 ^ 102) (2 ^ 102) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job3And43 : Job 3 43 (exps 43 103) (2 ^ 102) (2 ^ 102) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job3And47 : Job 3 47 (exps 47 103) (2 ^ 102) (2 ^ 102) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job3And53 : Job 3 53 (exps 53 103) (2 ^ 102) (2 ^ 102) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job3And59 : Job 3 59 (exps 59 103) (2 ^ 102) (2 ^ 102) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job3And61 : Job 3 61 (exps 61 103) (2 ^ 102) (2 ^ 102) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job3And67 : Job 3 67 (exps 67 103) (2 ^ 102) (2 ^ 102) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job3And71 : Job 3 71 (exps 71 103) (2 ^ 102) (2 ^ 102) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job3And73 : Job 3 73 (exps 73 103) (2 ^ 102) (2 ^ 102) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job3And79 : Job 3 79 (exps 79 103) (2 ^ 102) (2 ^ 102) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job3And83 : Job 3 83 (exps 83 103) (2 ^ 102) (2 ^ 102) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job3And89 : Job 3 89 (exps 89 103) (2 ^ 102) (2 ^ 102) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job3And97 : Job 3 97 (exps 97 103) (2 ^ 102) (2 ^ 102) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job3And101 : Job 3 101 (exps 101 103) (2 ^ 102) (2 ^ 102) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job3And103 : Job 3 103 (exps 103 103) (2 ^ 102) (2 ^ 102) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job3And5 : Job 3 5 (exps 7 103) (2 ^ 75) (2 ^ 102) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

/-- Verify the 102-bit jobs with first exponent three and other exponents at least seven. -/
public theorem verifyThree :
    Each (exps 7 103) (fun j => Job 3 j (exps j 103) (2 ^ 102) (2 ^ 102)) :=
  ⟨job3And7,
    job3And11,
    job3And13,
    job3And17,
    job3And19,
    job3And23,
    job3And29,
    job3And31,
    job3And37,
    job3And41,
    job3And43,
    job3And47,
    job3And53,
    job3And59,
    job3And61,
    job3And67,
    job3And71,
    job3And73,
    job3And79,
    job3And83,
    job3And89,
    job3And97,
    job3And101,
    job3And103,
    True.intro⟩

/-- Verify the rectangular branch with first exponents three and five. -/
public theorem verifyThreeFive : Job 3 5 (exps 7 103) (2 ^ 75) (2 ^ 102) := job3And5

end OAI.NumberTheory.Beal.Pair.Ranges
