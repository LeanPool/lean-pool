/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6

/-! Certify the serialized canonical keys of the patterns used in the replay. -/

@[expose] public section

namespace EN.Certificate.SharedKeys
/-- The canonical keys on 6 active vertices and adjacency mask 7101. -/
noncomputable def group6Mask7101 : List PatternKey := [⟨6, 7101, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    7101, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7101, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7101, 0, 0, #[0,
    1, 0, 0, 0, 0]⟩, ⟨6, 7101, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 0, 2, #[0, 0, 0, 0, 0, 1]⟩,
    ⟨6, 7101, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7101, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7101, 0, 2,
    #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7101, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7101, 0, 2, #[1, 0, 0, 0, 0,
    0]⟩, ⟨6, 7101, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7101,
    0, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7101, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7101, 0, 3, #[0, 0, 1,
    0, 0, 0]⟩, ⟨6, 7101, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7101, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6,
    7101, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7101, 0, 4, #[0,
    0, 0, 0, 1, 0]⟩, ⟨6, 7101, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7101, 0, 4, #[0, 0, 1, 0, 0, 0]⟩,
    ⟨6, 7101, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7101, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 0, 9,
    #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7101, 0, 9, #[0, 0, 0, 1, 0,
    0]⟩, ⟨6, 7101, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7101, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7101,
    0, 11, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7101, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7101, 0, 11, #[0, 0,
    0, 1, 0, 0]⟩, ⟨6, 7101, 0, 11, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7101, 0, 11, #[0, 1, 0, 0, 0, 0]⟩,
    ⟨6, 7101, 0, 11, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 2, 2,
    #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7101, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7101, 2, 2, #[0, 0, 0, 1, 0,
    0]⟩, ⟨6, 7101, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7101, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7101,
    2, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 2, 3, #[0, 0, 0,
    0, 0, 1]⟩, ⟨6, 7101, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7101, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, ⟨6,
    7101, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7101, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7101, 2, 3, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 7101, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 2, 4, #[0, 0, 0, 0, 0, 1]⟩,
    ⟨6, 7101, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7101, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7101, 2, 4,
    #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7101, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7101, 2, 4, #[1, 0, 0, 0, 0,
    0]⟩, ⟨6, 7101, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7101,
    2, 5, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7101, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7101, 2, 7, #[0, 0, 0,
    0, 0, 0]⟩, ⟨6, 7101, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7101, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, ⟨6,
    7101, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7101, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7101, 2, 7, #[0,
    1, 0, 0, 0, 0]⟩, ⟨6, 7101, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 2, 8, #[0, 0, 0, 0, 0, 0]⟩,
    ⟨6, 7101, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7101, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7101, 2, 8,
    #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7101, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7101, 2, 8, #[0, 1, 0, 0, 0,
    0]⟩, ⟨6, 7101, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7101,
    2, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7101, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7101, 2, 9, #[0, 0, 0,
    1, 0, 0]⟩, ⟨6, 7101, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7101, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6,
    7101, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 2, 11, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 2, 11, #[
    0, 0, 0, 0, 0, 1]⟩, ⟨6, 7101, 2, 11, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7101, 2, 11, #[0, 0, 0, 1, 0,
    0]⟩, ⟨6, 7101, 2, 11, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7101, 2, 11, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7101,
    2, 11, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 2, 12, #[0, 0,
    0, 0, 0, 1]⟩, ⟨6, 7101, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7101, 2, 12, #[0, 0, 0, 1, 0, 0]⟩,
    ⟨6, 7101, 2, 12, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7101, 2, 12, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7101, 2,
    12, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 3, 3, #[0, 0, 0,
    0, 0, 1]⟩, ⟨6, 7101, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7101, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, ⟨6,
    7101, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7101, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7101, 3, 3, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 7101, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 3, 4, #[0, 0, 0, 0, 0, 1]⟩,
    ⟨6, 7101, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7101, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7101, 3, 4,
    #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7101, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7101, 3, 4, #[1, 0, 0, 0, 0,
    0]⟩, ⟨6, 7101, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7101,
    3, 7, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7101, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7101, 3, 7, #[0, 0, 1,
    0, 0, 0]⟩, ⟨6, 7101, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7101, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, ⟨6,
    7101, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7101, 3, 8, #[0,
    0, 0, 1, 0, 0]⟩, ⟨6, 7101, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7101, 3, 9, #[0, 0, 0, 0, 0, 0]⟩,
    ⟨6, 7101, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7101, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7101, 3, 9,
    #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7101, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7101, 3, 9, #[0, 1, 0, 0, 0,
    0]⟩, ⟨6, 7101, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 3, 11, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7101,
    3, 11, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7101, 3, 11, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7101, 3, 11, #[0, 0,
    0, 1, 0, 0]⟩, ⟨6, 7101, 3, 11, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7101, 3, 11, #[0, 1, 0, 0, 0, 0]⟩,
    ⟨6, 7101, 3, 11, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 3,
    12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7101, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7101, 3, 12, #[0, 0, 0,
    1, 0, 0]⟩, ⟨6, 7101, 3, 12, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7101, 3, 12, #[0, 1, 0, 0, 0, 0]⟩, ⟨6,
    7101, 3, 12, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 4, 4, #[
    0, 0, 0, 0, 0, 1]⟩, ⟨6, 7101, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7101, 4, 4, #[0, 0, 0, 1, 0, 0
    ]⟩, ⟨6, 7101, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7101, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7101, 4,
    4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 4, 7, #[0, 0, 0, 0,
    0, 1]⟩, ⟨6, 7101, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7101, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, ⟨6,
    7101, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7101, 4, 9, #[0,
    0, 0, 0, 1, 0]⟩, ⟨6, 7101, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7101, 4, 9, #[0, 0, 1, 0, 0, 0]⟩,
    ⟨6, 7101, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7101, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 4, 11,
    #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 4, 11, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7101, 4, 11, #[0, 0, 0, 0,
    1, 0]⟩, ⟨6, 7101, 4, 11, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7101, 4, 11, #[0, 0, 1, 0, 0, 0]⟩, ⟨6,
    7101, 4, 11, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7101, 4, 11, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 4, 12,
    #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7101, 4, 12, #[0, 0, 0, 0,
    1, 0]⟩, ⟨6, 7101, 4, 12, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7101, 4, 12, #[0, 0, 1, 0, 0, 0]⟩, ⟨6,
    7101, 4, 12, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7101, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 9, 9, #[
    0, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7101, 9, 9, #[0, 0, 0, 1, 0, 0
    ]⟩, ⟨6, 7101, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7101, 9, 11, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7101,
    9, 11, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7101, 9, 11, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7101, 9, 11, #[0, 0,
    0, 1, 0, 0]⟩, ⟨6, 7101, 9, 11, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7101, 9, 11, #[0, 1, 0, 0, 0, 0]⟩,
    ⟨6, 7101, 9, 11, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 11,
    11, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7101, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7101, 11, 11, #[0, 0,
    0, 1, 0, 0]⟩, ⟨6, 7101, 11, 11, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7101, 11, 11, #[0, 1, 0, 0, 0, 0]
    ⟩, ⟨6, 7101, 11, 11, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 11, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7101,
    11, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7101, 11, 12, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7101, 11, 12, #[0,
    1, 0, 0, 0, 0]⟩]
theorem group6_7101_valid : ∀ k ∈ group6Mask7101, ∃ K, serialize K = k :=
  sharedTargetsWithActionsOK_sound (7101 : ActiveMask 4) (ReplayMin.Minimum6.minimum _ (by
    decide +kernel)) ReplayCompact.Counts6.actions145 ReplayCompact.Counts6.actionsOK145 _ (by
    decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 14684. -/
noncomputable def v14684 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 0 ⟨6, 7101, 0, 0, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14685. -/
noncomputable def v14685 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 1 ⟨6, 7101, 0, 0, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14686. -/
noncomputable def v14686 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 2 ⟨6, 7101, 0, 0, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14687. -/
noncomputable def v14687 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 3 ⟨6, 7101, 0, 0, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14688. -/
noncomputable def v14688 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 4 ⟨6, 7101, 0, 2, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14689. -/
noncomputable def v14689 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 5 ⟨6, 7101, 0, 2, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14690. -/
noncomputable def v14690 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 6 ⟨6, 7101, 0, 2, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14691. -/
noncomputable def v14691 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 7 ⟨6, 7101, 0, 2, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14692. -/
noncomputable def v14692 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 8 ⟨6, 7101, 0, 2, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14693. -/
noncomputable def v14693 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 9 ⟨6, 7101, 0, 2, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14694. -/
noncomputable def v14694 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 10 ⟨6, 7101, 0, 2, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14695. -/
noncomputable def v14695 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 11 ⟨6, 7101, 0, 3, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14696. -/
noncomputable def v14696 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 12 ⟨6, 7101, 0, 3, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14697. -/
noncomputable def v14697 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 13 ⟨6, 7101, 0, 3, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14698. -/
noncomputable def v14698 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 14 ⟨6, 7101, 0, 3, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14699. -/
noncomputable def v14699 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 15 ⟨6, 7101, 0, 3, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14700. -/
noncomputable def v14700 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 16 ⟨6, 7101, 0, 3, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14701. -/
noncomputable def v14701 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 17 ⟨6, 7101, 0, 3, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14702. -/
noncomputable def v14702 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 18 ⟨6, 7101, 0, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14703. -/
noncomputable def v14703 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 19 ⟨6, 7101, 0, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14704. -/
noncomputable def v14704 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 20 ⟨6, 7101, 0, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14705. -/
noncomputable def v14705 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 21 ⟨6, 7101, 0, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14706. -/
noncomputable def v14706 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 22 ⟨6, 7101, 0, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14707. -/
noncomputable def v14707 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 23 ⟨6, 7101, 0, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14708. -/
noncomputable def v14708 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 24 ⟨6, 7101, 0, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14709. -/
noncomputable def v14709 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 25 ⟨6, 7101, 0, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14710. -/
noncomputable def v14710 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 26 ⟨6, 7101, 0, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14711. -/
noncomputable def v14711 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 27 ⟨6, 7101, 0, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14712. -/
noncomputable def v14712 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 28 ⟨6, 7101, 0, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14713. -/
noncomputable def v14713 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 29 ⟨6, 7101, 0, 11, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14714. -/
noncomputable def v14714 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 30 ⟨6, 7101, 0, 11, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14715. -/
noncomputable def v14715 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 31 ⟨6, 7101, 0, 11, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14716. -/
noncomputable def v14716 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 32 ⟨6, 7101, 0, 11, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14717. -/
noncomputable def v14717 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 33 ⟨6, 7101, 0, 11, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14718. -/
noncomputable def v14718 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 34 ⟨6, 7101, 0, 11, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14719. -/
noncomputable def v14719 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 35 ⟨6, 7101, 0, 11, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14720. -/
noncomputable def v14720 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 36 ⟨6, 7101, 2, 2, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14721. -/
noncomputable def v14721 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 37 ⟨6, 7101, 2, 2, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14722. -/
noncomputable def v14722 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 38 ⟨6, 7101, 2, 2, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14723. -/
noncomputable def v14723 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 39 ⟨6, 7101, 2, 2, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14724. -/
noncomputable def v14724 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 40 ⟨6, 7101, 2, 2, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14725. -/
noncomputable def v14725 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 41 ⟨6, 7101, 2, 2, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14726. -/
noncomputable def v14726 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 42 ⟨6, 7101, 2, 2, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14727. -/
noncomputable def v14727 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 43 ⟨6, 7101, 2, 3, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14728. -/
noncomputable def v14728 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 44 ⟨6, 7101, 2, 3, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14729. -/
noncomputable def v14729 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 45 ⟨6, 7101, 2, 3, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14730. -/
noncomputable def v14730 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 46 ⟨6, 7101, 2, 3, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14731. -/
noncomputable def v14731 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 47 ⟨6, 7101, 2, 3, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14732. -/
noncomputable def v14732 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 48 ⟨6, 7101, 2, 3, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14733. -/
noncomputable def v14733 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 49 ⟨6, 7101, 2, 3, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14734. -/
noncomputable def v14734 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 50 ⟨6, 7101, 2, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14735. -/
noncomputable def v14735 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 51 ⟨6, 7101, 2, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14736. -/
noncomputable def v14736 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 52 ⟨6, 7101, 2, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14737. -/
noncomputable def v14737 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 53 ⟨6, 7101, 2, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14738. -/
noncomputable def v14738 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 54 ⟨6, 7101, 2, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14739. -/
noncomputable def v14739 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 55 ⟨6, 7101, 2, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14740. -/
noncomputable def v14740 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 56 ⟨6, 7101, 2, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14741. -/
noncomputable def v14741 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 57 ⟨6, 7101, 2, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14742. -/
noncomputable def v14742 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 58 ⟨6, 7101, 2, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14743. -/
noncomputable def v14743 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 59 ⟨6, 7101, 2, 5, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14744. -/
noncomputable def v14744 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 60 ⟨6, 7101, 2, 5, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14745. -/
noncomputable def v14745 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 61 ⟨6, 7101, 2, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14746. -/
noncomputable def v14746 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 62 ⟨6, 7101, 2, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14747. -/
noncomputable def v14747 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 63 ⟨6, 7101, 2, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14748. -/
noncomputable def v14748 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 64 ⟨6, 7101, 2, 7, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14749. -/
noncomputable def v14749 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 65 ⟨6, 7101, 2, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14750. -/
noncomputable def v14750 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 66 ⟨6, 7101, 2, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14751. -/
noncomputable def v14751 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 67 ⟨6, 7101, 2, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14752. -/
noncomputable def v14752 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 68 ⟨6, 7101, 2, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14753. -/
noncomputable def v14753 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 69 ⟨6, 7101, 2, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14754. -/
noncomputable def v14754 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 70 ⟨6, 7101, 2, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14755. -/
noncomputable def v14755 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 71 ⟨6, 7101, 2, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14756. -/
noncomputable def v14756 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 72 ⟨6, 7101, 2, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14757. -/
noncomputable def v14757 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 73 ⟨6, 7101, 2, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14758. -/
noncomputable def v14758 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 74 ⟨6, 7101, 2, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14759. -/
noncomputable def v14759 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 75 ⟨6, 7101, 2, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14760. -/
noncomputable def v14760 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 76 ⟨6, 7101, 2, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14761. -/
noncomputable def v14761 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 77 ⟨6, 7101, 2, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14762. -/
noncomputable def v14762 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 78 ⟨6, 7101, 2, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14763. -/
noncomputable def v14763 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 79 ⟨6, 7101, 2, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14764. -/
noncomputable def v14764 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 80 ⟨6, 7101, 2, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14765. -/
noncomputable def v14765 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 81 ⟨6, 7101, 2, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14766. -/
noncomputable def v14766 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 82 ⟨6, 7101, 2, 11, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14767. -/
noncomputable def v14767 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 83 ⟨6, 7101, 2, 11, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14768. -/
noncomputable def v14768 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 84 ⟨6, 7101, 2, 11, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14769. -/
noncomputable def v14769 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 85 ⟨6, 7101, 2, 11, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14770. -/
noncomputable def v14770 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 86 ⟨6, 7101, 2, 11, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14771. -/
noncomputable def v14771 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 87 ⟨6, 7101, 2, 11, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14772. -/
noncomputable def v14772 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 88 ⟨6, 7101, 2, 11, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14773. -/
noncomputable def v14773 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 89 ⟨6, 7101, 2, 12, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14774. -/
noncomputable def v14774 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 90 ⟨6, 7101, 2, 12, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14775. -/
noncomputable def v14775 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 91 ⟨6, 7101, 2, 12, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14776. -/
noncomputable def v14776 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 92 ⟨6, 7101, 2, 12, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14777. -/
noncomputable def v14777 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 93 ⟨6, 7101, 2, 12, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14778. -/
noncomputable def v14778 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 94 ⟨6, 7101, 2, 12, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14779. -/
noncomputable def v14779 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 95 ⟨6, 7101, 2, 12, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14780. -/
noncomputable def v14780 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 96 ⟨6, 7101, 3, 3, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14781. -/
noncomputable def v14781 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 97 ⟨6, 7101, 3, 3, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14782. -/
noncomputable def v14782 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 98 ⟨6, 7101, 3, 3, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14783. -/
noncomputable def v14783 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 99 ⟨6, 7101, 3, 3, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14784. -/
noncomputable def v14784 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 100 ⟨6, 7101, 3, 3, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14785. -/
noncomputable def v14785 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 101 ⟨6, 7101, 3, 3, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14786. -/
noncomputable def v14786 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 102 ⟨6, 7101, 3, 3, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14787. -/
noncomputable def v14787 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 103 ⟨6, 7101, 3, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14788. -/
noncomputable def v14788 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 104 ⟨6, 7101, 3, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14789. -/
noncomputable def v14789 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 105 ⟨6, 7101, 3, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14790. -/
noncomputable def v14790 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 106 ⟨6, 7101, 3, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14791. -/
noncomputable def v14791 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 107 ⟨6, 7101, 3, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14792. -/
noncomputable def v14792 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 108 ⟨6, 7101, 3, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14793. -/
noncomputable def v14793 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 109 ⟨6, 7101, 3, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14794. -/
noncomputable def v14794 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 110 ⟨6, 7101, 3, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14795. -/
noncomputable def v14795 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 111 ⟨6, 7101, 3, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14796. -/
noncomputable def v14796 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 112 ⟨6, 7101, 3, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14797. -/
noncomputable def v14797 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 113 ⟨6, 7101, 3, 7, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14798. -/
noncomputable def v14798 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 114 ⟨6, 7101, 3, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14799. -/
noncomputable def v14799 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 115 ⟨6, 7101, 3, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14800. -/
noncomputable def v14800 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 116 ⟨6, 7101, 3, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14801. -/
noncomputable def v14801 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 117 ⟨6, 7101, 3, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14802. -/
noncomputable def v14802 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 118 ⟨6, 7101, 3, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14803. -/
noncomputable def v14803 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 119 ⟨6, 7101, 3, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14804. -/
noncomputable def v14804 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 120 ⟨6, 7101, 3, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14805. -/
noncomputable def v14805 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 121 ⟨6, 7101, 3, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14806. -/
noncomputable def v14806 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 122 ⟨6, 7101, 3, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14807. -/
noncomputable def v14807 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 123 ⟨6, 7101, 3, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14808. -/
noncomputable def v14808 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 124 ⟨6, 7101, 3, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14809. -/
noncomputable def v14809 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 125 ⟨6, 7101, 3, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14810. -/
noncomputable def v14810 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 126 ⟨6, 7101, 3, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14811. -/
noncomputable def v14811 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 127 ⟨6, 7101, 3, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14812. -/
noncomputable def v14812 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 128 ⟨6, 7101, 3, 11, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14813. -/
noncomputable def v14813 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 129 ⟨6, 7101, 3, 11, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14814. -/
noncomputable def v14814 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 130 ⟨6, 7101, 3, 11, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14815. -/
noncomputable def v14815 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 131 ⟨6, 7101, 3, 11, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14816. -/
noncomputable def v14816 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 132 ⟨6, 7101, 3, 11, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14817. -/
noncomputable def v14817 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 133 ⟨6, 7101, 3, 11, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14818. -/
noncomputable def v14818 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 134 ⟨6, 7101, 3, 11, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14819. -/
noncomputable def v14819 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 135 ⟨6, 7101, 3, 12, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14820. -/
noncomputable def v14820 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 136 ⟨6, 7101, 3, 12, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14821. -/
noncomputable def v14821 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 137 ⟨6, 7101, 3, 12, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14822. -/
noncomputable def v14822 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 138 ⟨6, 7101, 3, 12, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14823. -/
noncomputable def v14823 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 139 ⟨6, 7101, 3, 12, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14824. -/
noncomputable def v14824 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 140 ⟨6, 7101, 3, 12, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14825. -/
noncomputable def v14825 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 141 ⟨6, 7101, 3, 12, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14826. -/
noncomputable def v14826 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 142 ⟨6, 7101, 4, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14827. -/
noncomputable def v14827 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 143 ⟨6, 7101, 4, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14828. -/
noncomputable def v14828 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 144 ⟨6, 7101, 4, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14829. -/
noncomputable def v14829 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 145 ⟨6, 7101, 4, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14830. -/
noncomputable def v14830 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 146 ⟨6, 7101, 4, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14831. -/
noncomputable def v14831 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 147 ⟨6, 7101, 4, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14832. -/
noncomputable def v14832 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 148 ⟨6, 7101, 4, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14833. -/
noncomputable def v14833 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 149 ⟨6, 7101, 4, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14834. -/
noncomputable def v14834 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 150 ⟨6, 7101, 4, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14835. -/
noncomputable def v14835 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 151 ⟨6, 7101, 4, 7, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14836. -/
noncomputable def v14836 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 152 ⟨6, 7101, 4, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14837. -/
noncomputable def v14837 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 153 ⟨6, 7101, 4, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14838. -/
noncomputable def v14838 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 154 ⟨6, 7101, 4, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14839. -/
noncomputable def v14839 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 155 ⟨6, 7101, 4, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14840. -/
noncomputable def v14840 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 156 ⟨6, 7101, 4, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14841. -/
noncomputable def v14841 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 157 ⟨6, 7101, 4, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14842. -/
noncomputable def v14842 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 158 ⟨6, 7101, 4, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14843. -/
noncomputable def v14843 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 159 ⟨6, 7101, 4, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14844. -/
noncomputable def v14844 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 160 ⟨6, 7101, 4, 11, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14845. -/
noncomputable def v14845 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 161 ⟨6, 7101, 4, 11, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14846. -/
noncomputable def v14846 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 162 ⟨6, 7101, 4, 11, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14847. -/
noncomputable def v14847 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 163 ⟨6, 7101, 4, 11, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14848. -/
noncomputable def v14848 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 164 ⟨6, 7101, 4, 11, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14849. -/
noncomputable def v14849 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 165 ⟨6, 7101, 4, 11, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14850. -/
noncomputable def v14850 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 166 ⟨6, 7101, 4, 11, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14851. -/
noncomputable def v14851 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 167 ⟨6, 7101, 4, 12, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14852. -/
noncomputable def v14852 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 168 ⟨6, 7101, 4, 12, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14853. -/
noncomputable def v14853 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 169 ⟨6, 7101, 4, 12, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14854. -/
noncomputable def v14854 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 170 ⟨6, 7101, 4, 12, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14855. -/
noncomputable def v14855 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 171 ⟨6, 7101, 4, 12, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14856. -/
noncomputable def v14856 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 172 ⟨6, 7101, 4, 12, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14857. -/
noncomputable def v14857 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 173 ⟨6, 7101, 4, 12, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14858. -/
noncomputable def v14858 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 174 ⟨6, 7101, 9, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14859. -/
noncomputable def v14859 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 175 ⟨6, 7101, 9, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14860. -/
noncomputable def v14860 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 176 ⟨6, 7101, 9, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14861. -/
noncomputable def v14861 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 177 ⟨6, 7101, 9, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14862. -/
noncomputable def v14862 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 178 ⟨6, 7101, 9, 11, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14863. -/
noncomputable def v14863 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 179 ⟨6, 7101, 9, 11, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14864. -/
noncomputable def v14864 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 180 ⟨6, 7101, 9, 11, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14865. -/
noncomputable def v14865 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 181 ⟨6, 7101, 9, 11, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14866. -/
noncomputable def v14866 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 182 ⟨6, 7101, 9, 11, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14867. -/
noncomputable def v14867 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 183 ⟨6, 7101, 9, 11, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14868. -/
noncomputable def v14868 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 184 ⟨6, 7101, 9, 11, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14869. -/
noncomputable def v14869 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 185 ⟨6, 7101, 11, 11, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14870. -/
noncomputable def v14870 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 186 ⟨6, 7101, 11, 11, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14871. -/
noncomputable def v14871 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 187 ⟨6, 7101, 11, 11, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14872. -/
noncomputable def v14872 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 188 ⟨6, 7101, 11, 11, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14873. -/
noncomputable def v14873 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 189 ⟨6, 7101, 11, 11, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14874. -/
noncomputable def v14874 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 190 ⟨6, 7101, 11, 11, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14875. -/
noncomputable def v14875 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 191 ⟨6, 7101, 11, 11, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14876. -/
noncomputable def v14876 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 192 ⟨6, 7101, 11, 12, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14877. -/
noncomputable def v14877 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 193 ⟨6, 7101, 11, 12, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14878. -/
noncomputable def v14878 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 194 ⟨6, 7101, 11, 12, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14879. -/
noncomputable def v14879 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7101 group6_7101_valid 195 ⟨6, 7101, 11, 12, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The canonical keys on 6 active vertices and adjacency mask 7103. -/
noncomputable def group6Mask7103 : List PatternKey := [⟨6, 7103, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    7103, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7103, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7103, 0, 0, #[0,
    0, 0, 1, 0, 0]⟩, ⟨6, 7103, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7103, 0, 0, #[0, 1, 0, 0, 0, 0]⟩,
    ⟨6, 7103, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 0, 1,
    #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7103, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7103, 0, 1, #[0, 0, 1, 0, 0,
    0]⟩, ⟨6, 7103, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7103,
    0, 2, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7103, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7103, 0, 2, #[0, 0, 0,
    1, 0, 0]⟩, ⟨6, 7103, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7103, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, ⟨6,
    7103, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 0, 3, #[0,
    0, 0, 0, 0, 1]⟩, ⟨6, 7103, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7103, 0, 3, #[0, 0, 0, 1, 0, 0]⟩,
    ⟨6, 7103, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7103, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7103, 0, 3,
    #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 0, 4, #[0, 0, 0, 0, 0,
    1]⟩, ⟨6, 7103, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7103, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7103,
    0, 4, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7103, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7103, 0, 4, #[1, 0, 0,
    0, 0, 0]⟩, ⟨6, 7103, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, ⟨6,
    7103, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7103, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7103, 0, 5, #[0,
    0, 1, 0, 0, 0]⟩, ⟨6, 7103, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7103, 0, 5, #[1, 0, 0, 0, 0, 0]⟩,
    ⟨6, 7103, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7103, 0, 7,
    #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7103, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7103, 0, 7, #[0, 0, 1, 0, 0,
    0]⟩, ⟨6, 7103, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7103, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7103,
    0, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7103, 0, 8, #[0, 0, 0,
    0, 1, 0]⟩, ⟨6, 7103, 0, 8, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7103, 0, 8, #[0, 0, 1, 0, 0, 0]⟩, ⟨6,
    7103, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7103, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 0, 9, #[0,
    0, 0, 0, 0, 0]⟩, ⟨6, 7103, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7103, 0, 9, #[0, 0, 0, 0, 1, 0]⟩,
    ⟨6, 7103, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7103, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7103, 0, 9,
    #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7103, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 0, 11, #[0, 0, 0, 0,
    0, 0]⟩, ⟨6, 7103, 0, 11, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7103, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, ⟨6,
    7103, 0, 11, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7103, 0, 11, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7103, 0, 11,
    #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7103, 0, 11, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 0, 12, #[0, 0, 0, 0,
    0, 0]⟩, ⟨6, 7103, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7103, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6,
    7103, 0, 12, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7103, 0, 12, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7103, 0, 12,
    #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7103, 0, 12, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 2, 2, #[0, 0, 0, 0,
    0, 0]⟩, ⟨6, 7103, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7103, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, ⟨6,
    7103, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7103, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7103, 2, 2, #[0,
    1, 0, 0, 0, 0]⟩, ⟨6, 7103, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 2, 3, #[0, 0, 0, 0, 0, 0]⟩,
    ⟨6, 7103, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7103, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7103, 2, 3,
    #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7103, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 2, 4, #[0, 0, 0, 0, 0,
    0]⟩, ⟨6, 7103, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7103, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7103,
    2, 4, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7103, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7103, 2, 4, #[0, 1, 0,
    0, 0, 0]⟩, ⟨6, 7103, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    7103, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7103, 2, 5, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7103, 2, 5, #[0,
    0, 0, 1, 0, 0]⟩, ⟨6, 7103, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7103, 2, 5, #[0, 1, 0, 0, 0, 0]⟩,
    ⟨6, 7103, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 2, 7,
    #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7103, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7103, 2, 7, #[0, 0, 0, 1, 0,
    0]⟩, ⟨6, 7103, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7103, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7103,
    2, 7, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 2, 8, #[0, 0, 0,
    0, 0, 1]⟩, ⟨6, 7103, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7103, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, ⟨6,
    7103, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7103, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7103, 2, 8, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 7103, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 2, 9, #[0, 0, 0, 0, 0, 1]⟩,
    ⟨6, 7103, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7103, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7103, 2, 9,
    #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7103, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7103, 2, 9, #[1, 0, 0, 0, 0,
    0]⟩, ⟨6, 7103, 2, 11, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 2, 11, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7103,
    2, 11, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7103, 2, 11, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7103, 2, 11, #[0, 0,
    1, 0, 0, 0]⟩, ⟨6, 7103, 2, 11, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7103, 2, 11, #[1, 0, 0, 0, 0, 0]⟩,
    ⟨6, 7103, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7103, 2,
    12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7103, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7103, 2, 12, #[0, 0, 1,
    0, 0, 0]⟩, ⟨6, 7103, 2, 12, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7103, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, ⟨6,
    7103, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7103, 4, 4, #[0,
    0, 0, 0, 1, 0]⟩, ⟨6, 7103, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7103, 4, 4, #[1, 0, 0, 0, 0, 0]⟩,
    ⟨6, 7103, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7103, 4, 5,
    #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7103, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7103, 4, 5, #[1, 0, 0, 0, 0,
    0]⟩, ⟨6, 7103, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7103,
    4, 7, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7103, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7103, 4, 7, #[0, 0, 1,
    0, 0, 0]⟩, ⟨6, 7103, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7103, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, ⟨6,
    7103, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7103, 4, 8, #[0,
    0, 0, 0, 1, 0]⟩, ⟨6, 7103, 4, 8, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7103, 4, 8, #[0, 0, 1, 0, 0, 0]⟩,
    ⟨6, 7103, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7103, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 4, 12,
    #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7103, 4, 12, #[0, 0, 0, 0,
    1, 0]⟩, ⟨6, 7103, 4, 12, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7103, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, ⟨6,
    7103, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7103, 5, 5, #[0,
    0, 0, 0, 1, 0]⟩, ⟨6, 7103, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7103, 5, 5, #[1, 0, 0, 0, 0, 0]⟩,
    ⟨6, 7103, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7103, 5, 7,
    #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7103, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7103, 5, 7, #[0, 0, 1, 0, 0,
    0]⟩, ⟨6, 7103, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7103, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7103,
    5, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7103, 5, 8, #[0, 0, 0,
    0, 1, 0]⟩, ⟨6, 7103, 5, 8, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7103, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, ⟨6,
    7103, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7103, 5, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 5, 12, #[
    0, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 5, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7103, 5, 12, #[0, 0, 0, 0, 1,
    0]⟩, ⟨6, 7103, 5, 12, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7103, 5, 12, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7103,
    7, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7103, 7, 7, #[0, 0, 0,
    0, 1, 0]⟩, ⟨6, 7103, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7103, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, ⟨6,
    7103, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7103, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 7, 8, #[0,
    0, 0, 0, 0, 0]⟩, ⟨6, 7103, 7, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7103, 7, 8, #[0, 0, 0, 0, 1, 0]⟩,
    ⟨6, 7103, 7, 8, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7103, 7, 8, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7103, 7, 8,
    #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7103, 7, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 7, 9, #[0, 0, 0, 0, 0,
    0]⟩, ⟨6, 7103, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7103, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7103,
    7, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7103, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 7, 11, #[0, 0,
    0, 0, 0, 0]⟩, ⟨6, 7103, 7, 11, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7103, 7, 11, #[0, 0, 0, 0, 1, 0]⟩,
    ⟨6, 7103, 7, 11, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7103, 7, 11, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7103, 7,
    11, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7103, 7, 11, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 7, 12, #[0, 0, 0,
    0, 0, 0]⟩, ⟨6, 7103, 7, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7103, 7, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6,
    7103, 7, 12, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7103, 7, 12, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7103, 7, 12,
    #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7103, 7, 12, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 8, 8, #[0, 0, 0, 0,
    0, 0]⟩, ⟨6, 7103, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7103, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, ⟨6,
    7103, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7103, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7103, 8, 8, #[0,
    1, 0, 0, 0, 0]⟩, ⟨6, 7103, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 8, 11, #[0, 0, 0, 0, 0, 0]
    ⟩, ⟨6, 7103, 8, 11, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7103, 8, 11, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7103,
    8, 11, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7103, 8, 11, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 8, 12, #[0, 0,
    0, 0, 0, 0]⟩, ⟨6, 7103, 8, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7103, 8, 12, #[0, 0, 0, 0, 1, 0]⟩,
    ⟨6, 7103, 8, 12, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7103, 8, 12, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7103, 8,
    12, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7103, 8, 12, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 12, 12, #[0, 0,
    0, 0, 0, 0]⟩, ⟨6, 7103, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7103, 12, 12, #[0, 0, 0, 0, 1, 0]
    ⟩, ⟨6, 7103, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7103, 12, 12, #[1, 0, 0, 0, 0, 0]⟩]
theorem group6_7103_valid : ∀ k ∈ group6Mask7103, ∃ K, serialize K = k :=
  sharedTargetsWithActionsOK_sound (7103 : ActiveMask 4) (ReplayMin.Minimum6.minimum _ (by
    decide +kernel)) ReplayCompact.Counts6.actions146 ReplayCompact.Counts6.actionsOK146 _ (by
    decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 14880. -/
noncomputable def v14880 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 0 ⟨6, 7103, 0, 0, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14881. -/
noncomputable def v14881 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 1 ⟨6, 7103, 0, 0, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14882. -/
noncomputable def v14882 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 2 ⟨6, 7103, 0, 0, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14883. -/
noncomputable def v14883 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 3 ⟨6, 7103, 0, 0, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14884. -/
noncomputable def v14884 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 4 ⟨6, 7103, 0, 0, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14885. -/
noncomputable def v14885 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 5 ⟨6, 7103, 0, 0, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14886. -/
noncomputable def v14886 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 6 ⟨6, 7103, 0, 0, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14887. -/
noncomputable def v14887 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 7 ⟨6, 7103, 0, 1, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14888. -/
noncomputable def v14888 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 8 ⟨6, 7103, 0, 1, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14889. -/
noncomputable def v14889 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 9 ⟨6, 7103, 0, 1, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14890. -/
noncomputable def v14890 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 10 ⟨6, 7103, 0, 1, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14891. -/
noncomputable def v14891 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 11 ⟨6, 7103, 0, 1, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14892. -/
noncomputable def v14892 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 12 ⟨6, 7103, 0, 2, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14893. -/
noncomputable def v14893 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 13 ⟨6, 7103, 0, 2, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14894. -/
noncomputable def v14894 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 14 ⟨6, 7103, 0, 2, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14895. -/
noncomputable def v14895 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 15 ⟨6, 7103, 0, 2, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14896. -/
noncomputable def v14896 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 16 ⟨6, 7103, 0, 2, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14897. -/
noncomputable def v14897 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 17 ⟨6, 7103, 0, 2, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14898. -/
noncomputable def v14898 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 18 ⟨6, 7103, 0, 2, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14899. -/
noncomputable def v14899 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 19 ⟨6, 7103, 0, 3, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14900. -/
noncomputable def v14900 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 20 ⟨6, 7103, 0, 3, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14901. -/
noncomputable def v14901 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 21 ⟨6, 7103, 0, 3, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14902. -/
noncomputable def v14902 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 22 ⟨6, 7103, 0, 3, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14903. -/
noncomputable def v14903 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 23 ⟨6, 7103, 0, 3, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14904. -/
noncomputable def v14904 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 24 ⟨6, 7103, 0, 3, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14905. -/
noncomputable def v14905 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 25 ⟨6, 7103, 0, 3, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14906. -/
noncomputable def v14906 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 26 ⟨6, 7103, 0, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14907. -/
noncomputable def v14907 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 27 ⟨6, 7103, 0, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14908. -/
noncomputable def v14908 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 28 ⟨6, 7103, 0, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14909. -/
noncomputable def v14909 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 29 ⟨6, 7103, 0, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14910. -/
noncomputable def v14910 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 30 ⟨6, 7103, 0, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14911. -/
noncomputable def v14911 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 31 ⟨6, 7103, 0, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14912. -/
noncomputable def v14912 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 32 ⟨6, 7103, 0, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14913. -/
noncomputable def v14913 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 33 ⟨6, 7103, 0, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14914. -/
noncomputable def v14914 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 34 ⟨6, 7103, 0, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14915. -/
noncomputable def v14915 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 35 ⟨6, 7103, 0, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14916. -/
noncomputable def v14916 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 36 ⟨6, 7103, 0, 5, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14917. -/
noncomputable def v14917 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 37 ⟨6, 7103, 0, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14918. -/
noncomputable def v14918 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 38 ⟨6, 7103, 0, 5, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14919. -/
noncomputable def v14919 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 39 ⟨6, 7103, 0, 5, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14920. -/
noncomputable def v14920 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 40 ⟨6, 7103, 0, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14921. -/
noncomputable def v14921 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 41 ⟨6, 7103, 0, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14922. -/
noncomputable def v14922 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 42 ⟨6, 7103, 0, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14923. -/
noncomputable def v14923 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 43 ⟨6, 7103, 0, 7, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14924. -/
noncomputable def v14924 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 44 ⟨6, 7103, 0, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14925. -/
noncomputable def v14925 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 45 ⟨6, 7103, 0, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14926. -/
noncomputable def v14926 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 46 ⟨6, 7103, 0, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14927. -/
noncomputable def v14927 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 47 ⟨6, 7103, 0, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14928. -/
noncomputable def v14928 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 48 ⟨6, 7103, 0, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14929. -/
noncomputable def v14929 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 49 ⟨6, 7103, 0, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14930. -/
noncomputable def v14930 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 50 ⟨6, 7103, 0, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14931. -/
noncomputable def v14931 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 51 ⟨6, 7103, 0, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14932. -/
noncomputable def v14932 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 52 ⟨6, 7103, 0, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14933. -/
noncomputable def v14933 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 53 ⟨6, 7103, 0, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14934. -/
noncomputable def v14934 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 54 ⟨6, 7103, 0, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14935. -/
noncomputable def v14935 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 55 ⟨6, 7103, 0, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14936. -/
noncomputable def v14936 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 56 ⟨6, 7103, 0, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14937. -/
noncomputable def v14937 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 57 ⟨6, 7103, 0, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14938. -/
noncomputable def v14938 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 58 ⟨6, 7103, 0, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14939. -/
noncomputable def v14939 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 59 ⟨6, 7103, 0, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14940. -/
noncomputable def v14940 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 60 ⟨6, 7103, 0, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14941. -/
noncomputable def v14941 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 61 ⟨6, 7103, 0, 11, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14942. -/
noncomputable def v14942 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 62 ⟨6, 7103, 0, 11, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14943. -/
noncomputable def v14943 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 63 ⟨6, 7103, 0, 11, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14944. -/
noncomputable def v14944 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 64 ⟨6, 7103, 0, 11, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14945. -/
noncomputable def v14945 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 65 ⟨6, 7103, 0, 11, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14946. -/
noncomputable def v14946 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 66 ⟨6, 7103, 0, 11, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14947. -/
noncomputable def v14947 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 67 ⟨6, 7103, 0, 11, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14948. -/
noncomputable def v14948 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 68 ⟨6, 7103, 0, 12, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14949. -/
noncomputable def v14949 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 69 ⟨6, 7103, 0, 12, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14950. -/
noncomputable def v14950 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 70 ⟨6, 7103, 0, 12, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14951. -/
noncomputable def v14951 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 71 ⟨6, 7103, 0, 12, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14952. -/
noncomputable def v14952 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 72 ⟨6, 7103, 0, 12, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14953. -/
noncomputable def v14953 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 73 ⟨6, 7103, 0, 12, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14954. -/
noncomputable def v14954 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 74 ⟨6, 7103, 0, 12, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14955. -/
noncomputable def v14955 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 75 ⟨6, 7103, 2, 2, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14956. -/
noncomputable def v14956 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 76 ⟨6, 7103, 2, 2, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14957. -/
noncomputable def v14957 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 77 ⟨6, 7103, 2, 2, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14958. -/
noncomputable def v14958 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 78 ⟨6, 7103, 2, 2, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14959. -/
noncomputable def v14959 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 79 ⟨6, 7103, 2, 2, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14960. -/
noncomputable def v14960 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 80 ⟨6, 7103, 2, 2, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14961. -/
noncomputable def v14961 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 81 ⟨6, 7103, 2, 2, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14962. -/
noncomputable def v14962 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 82 ⟨6, 7103, 2, 3, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14963. -/
noncomputable def v14963 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 83 ⟨6, 7103, 2, 3, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14964. -/
noncomputable def v14964 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 84 ⟨6, 7103, 2, 3, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14965. -/
noncomputable def v14965 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 85 ⟨6, 7103, 2, 3, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14966. -/
noncomputable def v14966 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 86 ⟨6, 7103, 2, 3, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14967. -/
noncomputable def v14967 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 87 ⟨6, 7103, 2, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14968. -/
noncomputable def v14968 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 88 ⟨6, 7103, 2, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14969. -/
noncomputable def v14969 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 89 ⟨6, 7103, 2, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14970. -/
noncomputable def v14970 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 90 ⟨6, 7103, 2, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14971. -/
noncomputable def v14971 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 91 ⟨6, 7103, 2, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14972. -/
noncomputable def v14972 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 92 ⟨6, 7103, 2, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14973. -/
noncomputable def v14973 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 93 ⟨6, 7103, 2, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14974. -/
noncomputable def v14974 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 94 ⟨6, 7103, 2, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14975. -/
noncomputable def v14975 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 95 ⟨6, 7103, 2, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14976. -/
noncomputable def v14976 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 96 ⟨6, 7103, 2, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14977. -/
noncomputable def v14977 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 97 ⟨6, 7103, 2, 5, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14978. -/
noncomputable def v14978 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 98 ⟨6, 7103, 2, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14979. -/
noncomputable def v14979 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 99 ⟨6, 7103, 2, 5, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14980. -/
noncomputable def v14980 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 100 ⟨6, 7103, 2, 5, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14981. -/
noncomputable def v14981 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 101 ⟨6, 7103, 2, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14982. -/
noncomputable def v14982 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 102 ⟨6, 7103, 2, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14983. -/
noncomputable def v14983 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 103 ⟨6, 7103, 2, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14984. -/
noncomputable def v14984 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 104 ⟨6, 7103, 2, 7, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14985. -/
noncomputable def v14985 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 105 ⟨6, 7103, 2, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14986. -/
noncomputable def v14986 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 106 ⟨6, 7103, 2, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14987. -/
noncomputable def v14987 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 107 ⟨6, 7103, 2, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14988. -/
noncomputable def v14988 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 108 ⟨6, 7103, 2, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14989. -/
noncomputable def v14989 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 109 ⟨6, 7103, 2, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14990. -/
noncomputable def v14990 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 110 ⟨6, 7103, 2, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14991. -/
noncomputable def v14991 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 111 ⟨6, 7103, 2, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14992. -/
noncomputable def v14992 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 112 ⟨6, 7103, 2, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14993. -/
noncomputable def v14993 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 113 ⟨6, 7103, 2, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14994. -/
noncomputable def v14994 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 114 ⟨6, 7103, 2, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14995. -/
noncomputable def v14995 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 115 ⟨6, 7103, 2, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14996. -/
noncomputable def v14996 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 116 ⟨6, 7103, 2, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14997. -/
noncomputable def v14997 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 117 ⟨6, 7103, 2, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14998. -/
noncomputable def v14998 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 118 ⟨6, 7103, 2, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14999. -/
noncomputable def v14999 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 119 ⟨6, 7103, 2, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15000. -/
noncomputable def v15000 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 120 ⟨6, 7103, 2, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15001. -/
noncomputable def v15001 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 121 ⟨6, 7103, 2, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15002. -/
noncomputable def v15002 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 122 ⟨6, 7103, 2, 11, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15003. -/
noncomputable def v15003 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 123 ⟨6, 7103, 2, 11, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15004. -/
noncomputable def v15004 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 124 ⟨6, 7103, 2, 11, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15005. -/
noncomputable def v15005 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 125 ⟨6, 7103, 2, 11, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15006. -/
noncomputable def v15006 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 126 ⟨6, 7103, 2, 11, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15007. -/
noncomputable def v15007 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 127 ⟨6, 7103, 2, 11, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15008. -/
noncomputable def v15008 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 128 ⟨6, 7103, 2, 11, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15009. -/
noncomputable def v15009 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 129 ⟨6, 7103, 2, 12, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15010. -/
noncomputable def v15010 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 130 ⟨6, 7103, 2, 12, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15011. -/
noncomputable def v15011 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 131 ⟨6, 7103, 2, 12, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15012. -/
noncomputable def v15012 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 132 ⟨6, 7103, 2, 12, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15013. -/
noncomputable def v15013 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 133 ⟨6, 7103, 2, 12, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15014. -/
noncomputable def v15014 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 134 ⟨6, 7103, 2, 12, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15015. -/
noncomputable def v15015 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 135 ⟨6, 7103, 2, 12, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15016. -/
noncomputable def v15016 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 136 ⟨6, 7103, 4, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15017. -/
noncomputable def v15017 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 137 ⟨6, 7103, 4, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15018. -/
noncomputable def v15018 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 138 ⟨6, 7103, 4, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15019. -/
noncomputable def v15019 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 139 ⟨6, 7103, 4, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15020. -/
noncomputable def v15020 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 140 ⟨6, 7103, 4, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15021. -/
noncomputable def v15021 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 141 ⟨6, 7103, 4, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15022. -/
noncomputable def v15022 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 142 ⟨6, 7103, 4, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15023. -/
noncomputable def v15023 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 143 ⟨6, 7103, 4, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15024. -/
noncomputable def v15024 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 144 ⟨6, 7103, 4, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15025. -/
noncomputable def v15025 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 145 ⟨6, 7103, 4, 5, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15026. -/
noncomputable def v15026 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 146 ⟨6, 7103, 4, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15027. -/
noncomputable def v15027 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 147 ⟨6, 7103, 4, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15028. -/
noncomputable def v15028 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 148 ⟨6, 7103, 4, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15029. -/
noncomputable def v15029 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 149 ⟨6, 7103, 4, 7, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15030. -/
noncomputable def v15030 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 150 ⟨6, 7103, 4, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15031. -/
noncomputable def v15031 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 151 ⟨6, 7103, 4, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15032. -/
noncomputable def v15032 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 152 ⟨6, 7103, 4, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15033. -/
noncomputable def v15033 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 153 ⟨6, 7103, 4, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15034. -/
noncomputable def v15034 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 154 ⟨6, 7103, 4, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15035. -/
noncomputable def v15035 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 155 ⟨6, 7103, 4, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15036. -/
noncomputable def v15036 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 156 ⟨6, 7103, 4, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15037. -/
noncomputable def v15037 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 157 ⟨6, 7103, 4, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15038. -/
noncomputable def v15038 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 158 ⟨6, 7103, 4, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15039. -/
noncomputable def v15039 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 159 ⟨6, 7103, 4, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15040. -/
noncomputable def v15040 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 160 ⟨6, 7103, 4, 12, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15041. -/
noncomputable def v15041 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 161 ⟨6, 7103, 4, 12, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15042. -/
noncomputable def v15042 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 162 ⟨6, 7103, 4, 12, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15043. -/
noncomputable def v15043 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 163 ⟨6, 7103, 4, 12, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15044. -/
noncomputable def v15044 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 164 ⟨6, 7103, 4, 12, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15045. -/
noncomputable def v15045 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 165 ⟨6, 7103, 5, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15046. -/
noncomputable def v15046 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 166 ⟨6, 7103, 5, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15047. -/
noncomputable def v15047 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 167 ⟨6, 7103, 5, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15048. -/
noncomputable def v15048 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 168 ⟨6, 7103, 5, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15049. -/
noncomputable def v15049 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 169 ⟨6, 7103, 5, 5, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15050. -/
noncomputable def v15050 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 170 ⟨6, 7103, 5, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15051. -/
noncomputable def v15051 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 171 ⟨6, 7103, 5, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15052. -/
noncomputable def v15052 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 172 ⟨6, 7103, 5, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15053. -/
noncomputable def v15053 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 173 ⟨6, 7103, 5, 7, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15054. -/
noncomputable def v15054 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 174 ⟨6, 7103, 5, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15055. -/
noncomputable def v15055 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 175 ⟨6, 7103, 5, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15056. -/
noncomputable def v15056 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 176 ⟨6, 7103, 5, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15057. -/
noncomputable def v15057 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 177 ⟨6, 7103, 5, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15058. -/
noncomputable def v15058 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 178 ⟨6, 7103, 5, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15059. -/
noncomputable def v15059 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 179 ⟨6, 7103, 5, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15060. -/
noncomputable def v15060 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 180 ⟨6, 7103, 5, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15061. -/
noncomputable def v15061 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 181 ⟨6, 7103, 5, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15062. -/
noncomputable def v15062 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 182 ⟨6, 7103, 5, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15063. -/
noncomputable def v15063 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 183 ⟨6, 7103, 5, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15064. -/
noncomputable def v15064 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 184 ⟨6, 7103, 5, 12, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15065. -/
noncomputable def v15065 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 185 ⟨6, 7103, 5, 12, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15066. -/
noncomputable def v15066 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 186 ⟨6, 7103, 5, 12, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15067. -/
noncomputable def v15067 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 187 ⟨6, 7103, 5, 12, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15068. -/
noncomputable def v15068 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 188 ⟨6, 7103, 5, 12, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15069. -/
noncomputable def v15069 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 189 ⟨6, 7103, 7, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15070. -/
noncomputable def v15070 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 190 ⟨6, 7103, 7, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15071. -/
noncomputable def v15071 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 191 ⟨6, 7103, 7, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15072. -/
noncomputable def v15072 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 192 ⟨6, 7103, 7, 7, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15073. -/
noncomputable def v15073 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 193 ⟨6, 7103, 7, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15074. -/
noncomputable def v15074 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 194 ⟨6, 7103, 7, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15075. -/
noncomputable def v15075 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 195 ⟨6, 7103, 7, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15076. -/
noncomputable def v15076 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 196 ⟨6, 7103, 7, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15077. -/
noncomputable def v15077 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 197 ⟨6, 7103, 7, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15078. -/
noncomputable def v15078 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 198 ⟨6, 7103, 7, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15079. -/
noncomputable def v15079 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 199 ⟨6, 7103, 7, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15080. -/
noncomputable def v15080 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 200 ⟨6, 7103, 7, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15081. -/
noncomputable def v15081 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 201 ⟨6, 7103, 7, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15082. -/
noncomputable def v15082 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 202 ⟨6, 7103, 7, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15083. -/
noncomputable def v15083 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 203 ⟨6, 7103, 7, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15084. -/
noncomputable def v15084 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 204 ⟨6, 7103, 7, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15085. -/
noncomputable def v15085 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 205 ⟨6, 7103, 7, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15086. -/
noncomputable def v15086 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 206 ⟨6, 7103, 7, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15087. -/
noncomputable def v15087 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 207 ⟨6, 7103, 7, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15088. -/
noncomputable def v15088 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 208 ⟨6, 7103, 7, 11, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15089. -/
noncomputable def v15089 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 209 ⟨6, 7103, 7, 11, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15090. -/
noncomputable def v15090 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 210 ⟨6, 7103, 7, 11, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15091. -/
noncomputable def v15091 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 211 ⟨6, 7103, 7, 11, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15092. -/
noncomputable def v15092 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 212 ⟨6, 7103, 7, 11, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15093. -/
noncomputable def v15093 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 213 ⟨6, 7103, 7, 11, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15094. -/
noncomputable def v15094 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 214 ⟨6, 7103, 7, 11, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15095. -/
noncomputable def v15095 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 215 ⟨6, 7103, 7, 12, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15096. -/
noncomputable def v15096 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 216 ⟨6, 7103, 7, 12, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15097. -/
noncomputable def v15097 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 217 ⟨6, 7103, 7, 12, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15098. -/
noncomputable def v15098 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 218 ⟨6, 7103, 7, 12, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15099. -/
noncomputable def v15099 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 219 ⟨6, 7103, 7, 12, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15100. -/
noncomputable def v15100 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 220 ⟨6, 7103, 7, 12, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15101. -/
noncomputable def v15101 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 221 ⟨6, 7103, 7, 12, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15102. -/
noncomputable def v15102 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 222 ⟨6, 7103, 8, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15103. -/
noncomputable def v15103 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 223 ⟨6, 7103, 8, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15104. -/
noncomputable def v15104 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 224 ⟨6, 7103, 8, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15105. -/
noncomputable def v15105 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 225 ⟨6, 7103, 8, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15106. -/
noncomputable def v15106 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 226 ⟨6, 7103, 8, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15107. -/
noncomputable def v15107 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 227 ⟨6, 7103, 8, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15108. -/
noncomputable def v15108 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 228 ⟨6, 7103, 8, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15109. -/
noncomputable def v15109 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 229 ⟨6, 7103, 8, 11, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15110. -/
noncomputable def v15110 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 230 ⟨6, 7103, 8, 11, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15111. -/
noncomputable def v15111 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 231 ⟨6, 7103, 8, 11, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15112. -/
noncomputable def v15112 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 232 ⟨6, 7103, 8, 11, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15113. -/
noncomputable def v15113 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 233 ⟨6, 7103, 8, 11, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15114. -/
noncomputable def v15114 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 234 ⟨6, 7103, 8, 12, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15115. -/
noncomputable def v15115 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 235 ⟨6, 7103, 8, 12, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15116. -/
noncomputable def v15116 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 236 ⟨6, 7103, 8, 12, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15117. -/
noncomputable def v15117 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 237 ⟨6, 7103, 8, 12, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15118. -/
noncomputable def v15118 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 238 ⟨6, 7103, 8, 12, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15119. -/
noncomputable def v15119 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 239 ⟨6, 7103, 8, 12, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15120. -/
noncomputable def v15120 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 240 ⟨6, 7103, 8, 12, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15121. -/
noncomputable def v15121 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 241 ⟨6, 7103, 12, 12, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15122. -/
noncomputable def v15122 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 242 ⟨6, 7103, 12, 12, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15123. -/
noncomputable def v15123 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 243 ⟨6, 7103, 12, 12, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15124. -/
noncomputable def v15124 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 244 ⟨6, 7103, 12, 12, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15125. -/
noncomputable def v15125 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7103 group6_7103_valid 245 ⟨6, 7103, 12, 12, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The canonical keys on 6 active vertices and adjacency mask 7166. -/
noncomputable def group6Mask7166 : List PatternKey := [⟨6, 7166, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    7166, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7166, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7166, 1, 1, #[0,
    0, 0, 1, 0, 0]⟩, ⟨6, 7166, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7166, 1, 1, #[0, 1, 0, 0, 0, 0]⟩,
    ⟨6, 7166, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7166, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7166, 1, 2,
    #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7166, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7166, 1, 2, #[0, 1, 0, 0, 0,
    0]⟩, ⟨6, 7166, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7166, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7166,
    1, 3, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7166, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7166, 1, 3, #[0, 0, 0,
    1, 0, 0]⟩, ⟨6, 7166, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7166, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, ⟨6,
    7166, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7166, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7166, 1, 4, #[0,
    0, 0, 0, 0, 1]⟩, ⟨6, 7166, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7166, 1, 4, #[0, 0, 0, 1, 0, 0]⟩,
    ⟨6, 7166, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7166, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7166, 1, 4,
    #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7166, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7166, 1, 5, #[0, 0, 0, 0, 0,
    1]⟩, ⟨6, 7166, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7166, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7166,
    1, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7166, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7166, 1, 6, #[0, 0, 0,
    0, 0, 0]⟩, ⟨6, 7166, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7166, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, ⟨6,
    7166, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7166, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7166, 1, 7, #[0,
    0, 0, 0, 0, 1]⟩, ⟨6, 7166, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7166, 1, 7, #[0, 0, 0, 1, 0, 0]⟩,
    ⟨6, 7166, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7166, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7166, 1, 7,
    #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7166, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7166, 1, 8, #[0, 0, 0, 0, 0,
    1]⟩, ⟨6, 7166, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7166, 1, 8, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7166,
    1, 8, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7166, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7166, 1, 8, #[1, 0, 0,
    0, 0, 0]⟩, ⟨6, 7166, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7166, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6,
    7166, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7166, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7166, 1, 9, #[0,
    0, 1, 0, 0, 0]⟩, ⟨6, 7166, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7166, 1, 9, #[1, 0, 0, 0, 0, 0]⟩,
    ⟨6, 7166, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7166, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7166, 1,
    11, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7166, 1, 11, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7166, 1, 11, #[0, 0, 1,
    0, 0, 0]⟩, ⟨6, 7166, 1, 11, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7166, 1, 11, #[1, 0, 0, 0, 0, 0]⟩, ⟨6,
    7166, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7166, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7166, 1, 12,
    #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7166, 1, 12, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7166, 1, 12, #[0, 0, 1, 0,
    0, 0]⟩, ⟨6, 7166, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7166, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, ⟨6,
    7166, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7166, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7166, 3, 3, #[0,
    0, 0, 0, 1, 0]⟩, ⟨6, 7166, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7166, 3, 3, #[0, 0, 1, 0, 0, 0]⟩,
    ⟨6, 7166, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7166, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7166, 3, 4,
    #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7166, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7166, 3, 4, #[0, 0, 0, 1, 0,
    0]⟩, ⟨6, 7166, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7166, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7166,
    3, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7166, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7166, 3, 7, #[0, 0, 0,
    0, 1, 0]⟩, ⟨6, 7166, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7166, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, ⟨6,
    7166, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7166, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7166, 3, 8, #[0,
    0, 0, 0, 0, 1]⟩, ⟨6, 7166, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7166, 3, 8, #[0, 1, 0, 0, 0, 0]⟩,
    ⟨6, 7166, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7166, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7166, 3, 9,
    #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7166, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7166, 3, 9, #[0, 0, 1, 0, 0,
    0]⟩, ⟨6, 7166, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7166, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7166,
    3, 11, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7166, 3, 11, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7166, 3, 11, #[0, 0,
    0, 0, 1, 0]⟩, ⟨6, 7166, 3, 11, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7166, 3, 11, #[0, 0, 1, 0, 0, 0]⟩,
    ⟨6, 7166, 3, 11, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7166, 3, 11, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7166, 3,
    12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7166, 3, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7166, 3, 12, #[0, 0, 0,
    0, 1, 0]⟩, ⟨6, 7166, 3, 12, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7166, 3, 12, #[0, 0, 1, 0, 0, 0]⟩, ⟨6,
    7166, 3, 12, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7166, 3, 12, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7166, 9, 9, #[
    0, 0, 0, 0, 0, 0]⟩, ⟨6, 7166, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7166, 9, 9, #[0, 0, 0, 1, 0, 0
    ]⟩, ⟨6, 7166, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7166, 9, 11, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7166,
    9, 11, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7166, 9, 11, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7166, 9, 11, #[0, 0,
    0, 1, 0, 0]⟩, ⟨6, 7166, 9, 11, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7166, 9, 11, #[0, 1, 0, 0, 0, 0]⟩,
    ⟨6, 7166, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7166, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7166,
    11, 11, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7166, 11, 11, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7166, 11, 11, #[0,
    0, 1, 0, 0, 0]⟩, ⟨6, 7166, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7166, 11, 12, #[0, 0, 0, 0, 0,
    0]⟩, ⟨6, 7166, 11, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7166, 11, 12, #[0, 0, 0, 1, 0, 0]⟩, ⟨6,
    7166, 11, 12, #[0, 1, 0, 0, 0, 0]⟩]
theorem group6_7166_valid : ∀ k ∈ group6Mask7166, ∃ K, serialize K = k :=
  sharedTargetsWithActionsOK_sound (7166 : ActiveMask 4) (ReplayMin.Minimum6.minimum _ (by
    decide +kernel)) ReplayCompact.Counts6.actions147 ReplayCompact.Counts6.actionsOK147 _ (by
    decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 15126. -/
noncomputable def v15126 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 0 ⟨6, 7166, 1, 1, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15127. -/
noncomputable def v15127 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 1 ⟨6, 7166, 1, 1, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15128. -/
noncomputable def v15128 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 2 ⟨6, 7166, 1, 1, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15129. -/
noncomputable def v15129 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 3 ⟨6, 7166, 1, 1, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15130. -/
noncomputable def v15130 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 4 ⟨6, 7166, 1, 1, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15131. -/
noncomputable def v15131 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 5 ⟨6, 7166, 1, 1, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15132. -/
noncomputable def v15132 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 6 ⟨6, 7166, 1, 1, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15133. -/
noncomputable def v15133 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 7 ⟨6, 7166, 1, 2, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15134. -/
noncomputable def v15134 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 8 ⟨6, 7166, 1, 2, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15135. -/
noncomputable def v15135 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 9 ⟨6, 7166, 1, 2, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15136. -/
noncomputable def v15136 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 10 ⟨6, 7166, 1, 2, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15137. -/
noncomputable def v15137 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 11 ⟨6, 7166, 1, 2, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15138. -/
noncomputable def v15138 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 12 ⟨6, 7166, 1, 3, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15139. -/
noncomputable def v15139 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 13 ⟨6, 7166, 1, 3, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15140. -/
noncomputable def v15140 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 14 ⟨6, 7166, 1, 3, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15141. -/
noncomputable def v15141 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 15 ⟨6, 7166, 1, 3, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15142. -/
noncomputable def v15142 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 16 ⟨6, 7166, 1, 3, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15143. -/
noncomputable def v15143 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 17 ⟨6, 7166, 1, 3, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15144. -/
noncomputable def v15144 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 18 ⟨6, 7166, 1, 3, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15145. -/
noncomputable def v15145 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 19 ⟨6, 7166, 1, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15146. -/
noncomputable def v15146 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 20 ⟨6, 7166, 1, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15147. -/
noncomputable def v15147 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 21 ⟨6, 7166, 1, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15148. -/
noncomputable def v15148 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 22 ⟨6, 7166, 1, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15149. -/
noncomputable def v15149 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 23 ⟨6, 7166, 1, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15150. -/
noncomputable def v15150 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 24 ⟨6, 7166, 1, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15151. -/
noncomputable def v15151 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 25 ⟨6, 7166, 1, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15152. -/
noncomputable def v15152 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 26 ⟨6, 7166, 1, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15153. -/
noncomputable def v15153 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 27 ⟨6, 7166, 1, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15154. -/
noncomputable def v15154 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 28 ⟨6, 7166, 1, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15155. -/
noncomputable def v15155 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 29 ⟨6, 7166, 1, 5, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15156. -/
noncomputable def v15156 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 30 ⟨6, 7166, 1, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15157. -/
noncomputable def v15157 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 31 ⟨6, 7166, 1, 5, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15158. -/
noncomputable def v15158 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 32 ⟨6, 7166, 1, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15159. -/
noncomputable def v15159 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 33 ⟨6, 7166, 1, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15160. -/
noncomputable def v15160 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 34 ⟨6, 7166, 1, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15161. -/
noncomputable def v15161 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 35 ⟨6, 7166, 1, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15162. -/
noncomputable def v15162 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 36 ⟨6, 7166, 1, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15163. -/
noncomputable def v15163 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 37 ⟨6, 7166, 1, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15164. -/
noncomputable def v15164 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 38 ⟨6, 7166, 1, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15165. -/
noncomputable def v15165 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 39 ⟨6, 7166, 1, 7, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15166. -/
noncomputable def v15166 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 40 ⟨6, 7166, 1, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15167. -/
noncomputable def v15167 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 41 ⟨6, 7166, 1, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15168. -/
noncomputable def v15168 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 42 ⟨6, 7166, 1, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15169. -/
noncomputable def v15169 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 43 ⟨6, 7166, 1, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15170. -/
noncomputable def v15170 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 44 ⟨6, 7166, 1, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15171. -/
noncomputable def v15171 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 45 ⟨6, 7166, 1, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15172. -/
noncomputable def v15172 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 46 ⟨6, 7166, 1, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15173. -/
noncomputable def v15173 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 47 ⟨6, 7166, 1, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15174. -/
noncomputable def v15174 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 48 ⟨6, 7166, 1, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15175. -/
noncomputable def v15175 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 49 ⟨6, 7166, 1, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15176. -/
noncomputable def v15176 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 50 ⟨6, 7166, 1, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15177. -/
noncomputable def v15177 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 51 ⟨6, 7166, 1, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15178. -/
noncomputable def v15178 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 52 ⟨6, 7166, 1, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15179. -/
noncomputable def v15179 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 53 ⟨6, 7166, 1, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15180. -/
noncomputable def v15180 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 54 ⟨6, 7166, 1, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15181. -/
noncomputable def v15181 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 55 ⟨6, 7166, 1, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15182. -/
noncomputable def v15182 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 56 ⟨6, 7166, 1, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15183. -/
noncomputable def v15183 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 57 ⟨6, 7166, 1, 11, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15184. -/
noncomputable def v15184 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 58 ⟨6, 7166, 1, 11, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15185. -/
noncomputable def v15185 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 59 ⟨6, 7166, 1, 11, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15186. -/
noncomputable def v15186 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 60 ⟨6, 7166, 1, 11, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15187. -/
noncomputable def v15187 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 61 ⟨6, 7166, 1, 11, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15188. -/
noncomputable def v15188 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 62 ⟨6, 7166, 1, 11, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15189. -/
noncomputable def v15189 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 63 ⟨6, 7166, 1, 11, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15190. -/
noncomputable def v15190 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 64 ⟨6, 7166, 1, 12, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15191. -/
noncomputable def v15191 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 65 ⟨6, 7166, 1, 12, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15192. -/
noncomputable def v15192 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 66 ⟨6, 7166, 1, 12, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15193. -/
noncomputable def v15193 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 67 ⟨6, 7166, 1, 12, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15194. -/
noncomputable def v15194 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 68 ⟨6, 7166, 1, 12, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15195. -/
noncomputable def v15195 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 69 ⟨6, 7166, 1, 12, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15196. -/
noncomputable def v15196 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 70 ⟨6, 7166, 1, 12, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15197. -/
noncomputable def v15197 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 71 ⟨6, 7166, 3, 3, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15198. -/
noncomputable def v15198 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 72 ⟨6, 7166, 3, 3, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15199. -/
noncomputable def v15199 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 73 ⟨6, 7166, 3, 3, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15200. -/
noncomputable def v15200 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 74 ⟨6, 7166, 3, 3, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15201. -/
noncomputable def v15201 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 75 ⟨6, 7166, 3, 3, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15202. -/
noncomputable def v15202 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 76 ⟨6, 7166, 3, 3, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15203. -/
noncomputable def v15203 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 77 ⟨6, 7166, 3, 3, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15204. -/
noncomputable def v15204 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 78 ⟨6, 7166, 3, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15205. -/
noncomputable def v15205 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 79 ⟨6, 7166, 3, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15206. -/
noncomputable def v15206 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 80 ⟨6, 7166, 3, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15207. -/
noncomputable def v15207 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 81 ⟨6, 7166, 3, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15208. -/
noncomputable def v15208 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 82 ⟨6, 7166, 3, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15209. -/
noncomputable def v15209 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 83 ⟨6, 7166, 3, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15210. -/
noncomputable def v15210 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 84 ⟨6, 7166, 3, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15211. -/
noncomputable def v15211 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 85 ⟨6, 7166, 3, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15212. -/
noncomputable def v15212 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 86 ⟨6, 7166, 3, 7, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15213. -/
noncomputable def v15213 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 87 ⟨6, 7166, 3, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15214. -/
noncomputable def v15214 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 88 ⟨6, 7166, 3, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15215. -/
noncomputable def v15215 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 89 ⟨6, 7166, 3, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15216. -/
noncomputable def v15216 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 90 ⟨6, 7166, 3, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15217. -/
noncomputable def v15217 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 91 ⟨6, 7166, 3, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15218. -/
noncomputable def v15218 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 92 ⟨6, 7166, 3, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15219. -/
noncomputable def v15219 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 93 ⟨6, 7166, 3, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15220. -/
noncomputable def v15220 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 94 ⟨6, 7166, 3, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15221. -/
noncomputable def v15221 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 95 ⟨6, 7166, 3, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15222. -/
noncomputable def v15222 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 96 ⟨6, 7166, 3, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15223. -/
noncomputable def v15223 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 97 ⟨6, 7166, 3, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15224. -/
noncomputable def v15224 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 98 ⟨6, 7166, 3, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15225. -/
noncomputable def v15225 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 99 ⟨6, 7166, 3, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15226. -/
noncomputable def v15226 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 100 ⟨6, 7166, 3, 11, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15227. -/
noncomputable def v15227 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 101 ⟨6, 7166, 3, 11, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15228. -/
noncomputable def v15228 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 102 ⟨6, 7166, 3, 11, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15229. -/
noncomputable def v15229 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 103 ⟨6, 7166, 3, 11, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15230. -/
noncomputable def v15230 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 104 ⟨6, 7166, 3, 11, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15231. -/
noncomputable def v15231 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 105 ⟨6, 7166, 3, 11, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15232. -/
noncomputable def v15232 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 106 ⟨6, 7166, 3, 11, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15233. -/
noncomputable def v15233 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 107 ⟨6, 7166, 3, 12, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15234. -/
noncomputable def v15234 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 108 ⟨6, 7166, 3, 12, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15235. -/
noncomputable def v15235 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 109 ⟨6, 7166, 3, 12, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15236. -/
noncomputable def v15236 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 110 ⟨6, 7166, 3, 12, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15237. -/
noncomputable def v15237 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 111 ⟨6, 7166, 3, 12, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15238. -/
noncomputable def v15238 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 112 ⟨6, 7166, 3, 12, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15239. -/
noncomputable def v15239 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 113 ⟨6, 7166, 3, 12, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15240. -/
noncomputable def v15240 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 114 ⟨6, 7166, 9, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15241. -/
noncomputable def v15241 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 115 ⟨6, 7166, 9, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15242. -/
noncomputable def v15242 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 116 ⟨6, 7166, 9, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15243. -/
noncomputable def v15243 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 117 ⟨6, 7166, 9, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15244. -/
noncomputable def v15244 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 118 ⟨6, 7166, 9, 11, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15245. -/
noncomputable def v15245 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 119 ⟨6, 7166, 9, 11, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15246. -/
noncomputable def v15246 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 120 ⟨6, 7166, 9, 11, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15247. -/
noncomputable def v15247 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 121 ⟨6, 7166, 9, 11, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15248. -/
noncomputable def v15248 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 122 ⟨6, 7166, 9, 11, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15249. -/
noncomputable def v15249 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 123 ⟨6, 7166, 9, 11, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15250. -/
noncomputable def v15250 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 124 ⟨6, 7166, 11, 11, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15251. -/
noncomputable def v15251 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 125 ⟨6, 7166, 11, 11, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15252. -/
noncomputable def v15252 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 126 ⟨6, 7166, 11, 11, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15253. -/
noncomputable def v15253 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 127 ⟨6, 7166, 11, 11, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15254. -/
noncomputable def v15254 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 128 ⟨6, 7166, 11, 11, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15255. -/
noncomputable def v15255 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 129 ⟨6, 7166, 11, 11, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15256. -/
noncomputable def v15256 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 130 ⟨6, 7166, 11, 12, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15257. -/
noncomputable def v15257 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 131 ⟨6, 7166, 11, 12, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15258. -/
noncomputable def v15258 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 132 ⟨6, 7166, 11, 12, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15259. -/
noncomputable def v15259 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7166 group6_7166_valid 133 ⟨6, 7166, 11, 12, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
end EN.Certificate.SharedKeys
