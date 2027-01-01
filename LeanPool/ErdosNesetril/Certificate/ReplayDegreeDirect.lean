/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeProgram
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness

/-! Check degree identities with certified canonical keys cited by name. -/

@[expose] public section

namespace EN.Certificate

/-- Check a degree row directly from its labels and relabeling certificates. -/
def degreeRowDirectOK (K : Pattern) (h : size K ≤ 6) (i : K.Active)
    (witnesses : List (VerifiedReplayKey × ReplayPermutation)) (row : WeightedRow) : Bool :=
  (replayDirectKeys (programDegreeInputs K h i) witnesses).any fun keys =>
    decide (replayCollect replayPatternDescending ((serialize K, (1 : ℤ)) :: keys.map fun k =>
      (k, -1)) =
      replayCollect replayPatternDescending row.terms.toList)

theorem replayDegreeOK_of_direct (K : Pattern) (h : size K ≤ 6) (i : K.Active)
    (witnesses : List (VerifiedReplayKey × ReplayPermutation)) (row : WeightedRow)
    (hc : degreeRowDirectOK K h i witnesses row = true) : replayDegreeOK K h i row = true := by
  unfold degreeRowDirectOK at hc
  cases he : replayDirectKeys (programDegreeInputs K h i) witnesses with
  | none => simp [he] at hc
  | some keys =>
    simp only [he, Option.any_some, decide_eq_true_eq] at hc
    have hk : RootedFlag.replayGluingKeys (replayDegreeInputs K h i) = keys :=
      (programDegreeInputs_eq K h i) ▸ replayDirectKeys_sound _ _ _ he
    simpa only [replayDegreeOK, replayDegreeRecipe_eq_inputs, hk, Option.any_some] using
      replayEqualRows_of_collectInt (serialize K) keys row.terms.toList hc

end EN.Certificate
