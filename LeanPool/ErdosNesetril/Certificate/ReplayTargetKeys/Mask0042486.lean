/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part060
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets

/-! Check the canonical target patterns for the selected graph mask. -/

@[expose] public section

namespace EN.Certificate.ReplayTargetKeys.Mask0042486



/-- The stored list of target pattern keys for active graph mask 42486. -/
def keys42486 : List PatternKey := [
  ⟨7, 42486, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42486, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42486, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42486, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42486, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42486, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42486, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42486, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42486, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42486, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42486, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42486, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42486, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42486, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42486, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42486, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42486, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42486, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42486, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42486, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42486, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42486, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42486, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42486, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42486, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42486, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42486, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42486, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42486, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42486, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩
]

theorem check : sharedTargetsWithActionsOK (42486 : ActiveMask 5)
    ReplayCompact.Counts7.actions523 keys42486 = true := by
  decide +kernel

theorem keys42486_valid (key : PatternKey) (h : key ∈ keys42486) : ∃ K, serialize K = key :=
  sharedTargetsWithActionsOK_sound (42486 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) ReplayCompact.Counts7.actions523
      ReplayCompact.Counts7.actionsOK523 keys42486 check key h

end EN.Certificate.ReplayTargetKeys.Mask0042486
