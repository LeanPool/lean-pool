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

namespace EN.Certificate.ReplayTargetKeys.Mask0007930



/-- The stored list of target pattern keys for active graph mask 7930. -/
def keys7930 : List PatternKey := [
  ⟨7, 7930, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7930, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7930, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7930, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7930, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7930, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7930, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7930, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7930, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7930, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7930, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7930, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7930, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7930, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7930, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7930, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7930, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7930, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7930, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7930, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7930, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 7930, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩
]

theorem check : sharedTargetsWithActionsOK (7930 : ActiveMask 5)
    ReplayCompact.Counts7.actions311 keys7930 = true := by
  decide +kernel

theorem keys7930_valid (key : PatternKey) (h : key ∈ keys7930) : ∃ K, serialize K = key :=
  sharedTargetsWithActionsOK_sound (7930 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) ReplayCompact.Counts7.actions311
      ReplayCompact.Counts7.actionsOK311 keys7930 check key h

end EN.Certificate.ReplayTargetKeys.Mask0007930
