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

namespace EN.Certificate.ReplayTargetKeys.Mask0042234



/-- The stored list of target pattern keys for active graph mask 42234. -/
def keys42234 : List PatternKey := [
  ⟨7, 42234, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42234, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42234, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42234, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42234, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42234, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42234, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42234, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42234, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42234, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42234, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42234, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42234, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42234, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42234, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42234, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42234, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42234, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42234, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42234, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42234, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42234, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42234, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42234, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42234, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42234, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42234, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42234, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42234, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42234, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42234, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42234, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42234, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42234, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42234, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42234, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42234, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42234, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42234, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42234, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42234, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42234, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42234, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42234, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 42234, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩
]

theorem check : sharedTargetsWithActionsOK (42234 : ActiveMask 5)
    ReplayCompact.Counts7.actions507 keys42234 = true := by
  decide +kernel

theorem keys42234_valid (key : PatternKey) (h : key ∈ keys42234) : ∃ K, serialize K = key :=
  sharedTargetsWithActionsOK_sound (42234 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) ReplayCompact.Counts7.actions507
      ReplayCompact.Counts7.actionsOK507 keys42234 check key h

end EN.Certificate.ReplayTargetKeys.Mask0042234
