/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Pair.Ranges

/-! # Pair-sieve verification for smaller exponent 13 -/

namespace OAI.NumberTheory.Beal.Pair.Ranges

private theorem job13And13 : Job 13 13 (exps (max 13 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job13And17 : Job 13 17 (exps (max 17 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job13And19 : Job 13 19 (exps (max 19 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job13And23 : Job 13 23 (exps (max 23 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job13And29 : Job 13 29 (exps (max 29 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job13And31 : Job 13 31 (exps (max 31 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job13And37 : Job 13 37 (exps (max 37 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job13And41 : Job 13 41 (exps (max 41 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job13And43 : Job 13 43 (exps (max 43 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job13And47 : Job 13 47 (exps (max 47 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job13And53 : Job 13 53 (exps (max 53 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job13And59 : Job 13 59 (exps (max 59 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job13And61 : Job 13 61 (exps (max 61 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job13And67 : Job 13 67 (exps (max 67 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job13And71 : Job 13 71 (exps (max 71 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job13And73 : Job 13 73 (exps (max 73 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

/-- Verify the 74-bit jobs whose smaller exponent is 13. -/
public theorem verify13 :
    Each (exps 13 73) (fun j => Job 13 j (exps (max j 5) 73) (2 ^ 74) (2 ^ 74)) :=
  ⟨job13And13,
    job13And17,
    job13And19,
    job13And23,
    job13And29,
    job13And31,
    job13And37,
    job13And41,
    job13And43,
    job13And47,
    job13And53,
    job13And59,
    job13And61,
    job13And67,
    job13And71,
    job13And73,
    True.intro⟩

end OAI.NumberTheory.Beal.Pair.Ranges
