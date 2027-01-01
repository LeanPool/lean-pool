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

namespace EN.Certificate.ReplayTargetKeys.Mask0007866



/-- The stored list of target pattern keys for active graph mask 7866. -/
def keys7866 : List PatternKey := [
  ⟨7, 7866, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7866, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7866, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7866, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7866, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7866, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7866, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7866, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7866, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7866, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7866, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7866, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7866, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7866, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7866, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7866, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7866, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7866, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7866, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7866, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7866, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7866, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7866, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7866, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7866, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7866, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7866, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7866, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7866, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7866, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7866, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩
]

theorem check : sharedTargetsWithActionsOK (7866 : ActiveMask 5)
    ReplayCompact.Counts7.actions303 keys7866 = true := by
  decide +kernel

theorem keys7866_valid (key : PatternKey) (h : key ∈ keys7866) : ∃ K, serialize K = key :=
  sharedTargetsWithActionsOK_sound (7866 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) ReplayCompact.Counts7.actions303
      ReplayCompact.Counts7.actionsOK303 keys7866 check key h

end EN.Certificate.ReplayTargetKeys.Mask0007866
