/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part032
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets

/-! Check the canonical target patterns for the selected graph mask. -/

@[expose] public section

namespace EN.Certificate.ReplayTargetKeys.Mask0007095



/-- The stored list of target pattern keys for active graph mask 7095. -/
def keys7095 : List PatternKey := [
  ⟨7, 7095, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7095, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7095, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7095, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7095, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7095, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7095, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7095, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7095, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7095, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7095, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7095, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7095, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7095, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7095, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7095, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7095, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7095, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7095, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7095, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7095, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7095, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7095, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7095, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7095, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7095, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7095, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7095, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7095, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7095, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7095, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7095, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7095, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7095, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7095, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7095, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7095, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7095, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7095, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7095, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7095, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7095, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7095, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7095, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7095, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7095, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7095, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7095, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7095, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7095, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7095, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7095, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7095, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7095, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7095, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩
]

theorem check : sharedTargetsWithActionsOK (7095 : ActiveMask 5)
    ReplayCompact.Counts7.actions270 keys7095 = true := by
  decide +kernel

theorem keys7095_valid (key : PatternKey) (h : key ∈ keys7095) : ∃ K, serialize K = key :=
  sharedTargetsWithActionsOK_sound (7095 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) ReplayCompact.Counts7.actions270
      ReplayCompact.Counts7.actionsOK270 keys7095 check key h

end EN.Certificate.ReplayTargetKeys.Mask0007095
