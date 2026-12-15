/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Pair.Ranges

/-! # Pair-sieve verification for smaller exponent 11 -/

namespace OAI.NumberTheory.Beal.Pair.Ranges

private theorem job11And11 : Job 11 11 (exps (max 11 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job11And13 : Job 11 13 (exps (max 13 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job11And17 : Job 11 17 (exps (max 17 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job11And19 : Job 11 19 (exps (max 19 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job11And23 : Job 11 23 (exps (max 23 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job11And29 : Job 11 29 (exps (max 29 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job11And31 : Job 11 31 (exps (max 31 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job11And37 : Job 11 37 (exps (max 37 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job11And41 : Job 11 41 (exps (max 41 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job11And43 : Job 11 43 (exps (max 43 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job11And47 : Job 11 47 (exps (max 47 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job11And53 : Job 11 53 (exps (max 53 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job11And59 : Job 11 59 (exps (max 59 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job11And61 : Job 11 61 (exps (max 61 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job11And67 : Job 11 67 (exps (max 67 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job11And71 : Job 11 71 (exps (max 71 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

private theorem job11And73 : Job 11 73 (exps (max 73 5) 73) (2 ^ 74) (2 ^ 74) := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

/-- Verify the 74-bit jobs whose smaller exponent is 11. -/
public theorem verify11 :
    Each (exps 11 73) (fun j => Job 11 j (exps (max j 5) 73) (2 ^ 74) (2 ^ 74)) :=
  ⟨job11And11,
    job11And13,
    job11And17,
    job11And19,
    job11And23,
    job11And29,
    job11And31,
    job11And37,
    job11And41,
    job11And43,
    job11And47,
    job11And53,
    job11And59,
    job11And61,
    job11And67,
    job11And71,
    job11And73,
    True.intro⟩

end OAI.NumberTheory.Beal.Pair.Ranges
