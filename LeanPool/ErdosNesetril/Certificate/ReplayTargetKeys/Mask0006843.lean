/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part025
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets

/-! Check the canonical target patterns for the selected graph mask. -/

@[expose] public section

namespace EN.Certificate.ReplayTargetKeys.Mask0006843



/-- The stored list of target pattern keys for active graph mask 6843. -/
def keys6843 : List PatternKey := [
  ⟨7, 6843, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 6843, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 6843, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 6843, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 6843, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 6843, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 6843, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 6843, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 6843, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 6843, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 6843, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 6843, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 6843, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 6843, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 6843, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 6843, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 6843, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 6843, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 6843, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 6843, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 6843, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 6843, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 6843, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 6843, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 6843, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩
]

theorem check : sharedTargetsWithActionsOK (6843 : ActiveMask 5)
    ReplayCompact.Counts7.actions234 keys6843 = true := by
  decide +kernel

theorem keys6843_valid (key : PatternKey) (h : key ∈ keys6843) : ∃ K, serialize K = key :=
  sharedTargetsWithActionsOK_sound (6843 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) ReplayCompact.Counts7.actions234
      ReplayCompact.Counts7.actionsOK234 keys6843 check key h

end EN.Certificate.ReplayTargetKeys.Mask0006843
