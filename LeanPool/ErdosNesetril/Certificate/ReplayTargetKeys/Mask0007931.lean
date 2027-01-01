/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part039
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets

/-! Check the canonical target patterns for the selected graph mask. -/

@[expose] public section

namespace EN.Certificate.ReplayTargetKeys.Mask0007931



/-- The stored list of target pattern keys for active graph mask 7931. -/
def keys7931 : List PatternKey := [
  ⟨7, 7931, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7931, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7931, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7931, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7931, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7931, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7931, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7931, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7931, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7931, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7931, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7931, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7931, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7931, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7931, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7931, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7931, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7931, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7931, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7931, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7931, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7931, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7931, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7931, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7931, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7931, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7931, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩
]

theorem check : sharedTargetsWithActionsOK (7931 : ActiveMask 5)
    ReplayCompact.Counts7.actions312 keys7931 = true := by
  decide +kernel

theorem keys7931_valid (key : PatternKey) (h : key ∈ keys7931) : ∃ K, serialize K = key :=
  sharedTargetsWithActionsOK_sound (7931 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) ReplayCompact.Counts7.actions312
      ReplayCompact.Counts7.actionsOK312 keys7931 check key h

end EN.Certificate.ReplayTargetKeys.Mask0007931
