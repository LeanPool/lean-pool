/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6

/-! Certify the serialized canonical keys of the patterns used in the replay. -/

@[expose] public section

namespace EN.Certificate.SharedKeys
/-- The canonical keys on 6 active vertices and adjacency mask 8159. -/
noncomputable def group6Mask8159 : List PatternKey := [⟨6, 8159, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    8159, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8159, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8159, 0, 0, #[0,
    0, 1, 0, 0, 0]⟩, ⟨6, 8159, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 8159, 0, 0, #[1, 0, 0, 0, 0, 0]⟩,
    ⟨6, 8159, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8159, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8159, 0, 1,
    #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8159, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 8159, 0, 1, #[1, 0, 0, 0, 0,
    0]⟩, ⟨6, 8159, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8159, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8159,
    0, 2, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8159, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 8159, 0, 2, #[0, 0, 1,
    0, 0, 0]⟩, ⟨6, 8159, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 8159, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6,
    8159, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8159, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8159, 0, 4, #[0,
    0, 0, 0, 1, 0]⟩, ⟨6, 8159, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 8159, 0, 4, #[0, 1, 0, 0, 0, 0]⟩,
    ⟨6, 8159, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 8159, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8159, 0, 6,
    #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8159, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8159, 0, 6, #[0, 0, 0, 1, 0,
    0]⟩, ⟨6, 8159, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 8159, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 8159,
    0, 6, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 8159, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8159, 0, 8, #[0, 0, 0,
    0, 0, 1]⟩, ⟨6, 8159, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8159, 0, 8, #[0, 0, 1, 0, 0, 0]⟩, ⟨6,
    8159, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 8159, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 8159, 0, 9, #[0,
    0, 0, 0, 0, 0]⟩, ⟨6, 8159, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8159, 0, 9, #[0, 0, 0, 0, 1, 0]⟩,
    ⟨6, 8159, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 8159, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 8159, 0, 9,
    #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 8159, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 8159, 0, 11, #[0, 0, 0, 0,
    0, 0]⟩, ⟨6, 8159, 0, 11, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8159, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, ⟨6,
    8159, 0, 11, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 8159, 0, 11, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 8159, 0, 11,
    #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 8159, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8159, 0, 12, #[0, 0, 0, 0,
    0, 1]⟩, ⟨6, 8159, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8159, 0, 12, #[0, 0, 1, 0, 0, 0]⟩, ⟨6,
    8159, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 8159, 0, 12, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 8159, 2, 2, #[
    0, 0, 0, 0, 0, 0]⟩, ⟨6, 8159, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8159, 2, 2, #[0, 0, 0, 0, 1, 0
    ]⟩, ⟨6, 8159, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 8159, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 8159, 2,
    2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 8159, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8159, 2, 3, #[0, 0, 0, 0,
    0, 1]⟩, ⟨6, 8159, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8159, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, ⟨6,
    8159, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 8159, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8159, 2, 4, #[0,
    0, 0, 0, 0, 1]⟩, ⟨6, 8159, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8159, 2, 4, #[0, 0, 0, 1, 0, 0]⟩,
    ⟨6, 8159, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 8159, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 8159, 2, 6,
    #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8159, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8159, 2, 6, #[0, 0, 0, 0, 1,
    0]⟩, ⟨6, 8159, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 8159, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 8159,
    2, 6, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 8159, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 8159, 2, 7, #[0, 0, 0,
    0, 0, 0]⟩, ⟨6, 8159, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8159, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, ⟨6,
    8159, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 8159, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 8159, 2, 7, #[0,
    1, 0, 0, 0, 0]⟩, ⟨6, 8159, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 8159, 2, 8, #[0, 0, 0, 0, 0, 0]⟩,
    ⟨6, 8159, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8159, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8159, 2, 8,
    #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 8159, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 8159, 2, 8, #[0, 1, 0, 0, 0,
    0]⟩, ⟨6, 8159, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 8159, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8159,
    2, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8159, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8159, 2, 12, #[0, 0,
    0, 1, 0, 0]⟩, ⟨6, 8159, 2, 12, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 8159, 2, 12, #[1, 0, 0, 0, 0, 0]⟩,
    ⟨6, 8159, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8159, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8159, 4, 4,
    #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8159, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 8159, 4, 4, #[1, 0, 0, 0, 0,
    0]⟩, ⟨6, 8159, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8159, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8159,
    4, 6, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8159, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 8159, 4, 6, #[0, 0, 1,
    0, 0, 0]⟩, ⟨6, 8159, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 8159, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, ⟨6,
    8159, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8159, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8159, 4, 8, #[0,
    0, 0, 0, 1, 0]⟩, ⟨6, 8159, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 8159, 4, 8, #[0, 1, 0, 0, 0, 0]⟩,
    ⟨6, 8159, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 8159, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8159, 4,
    12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8159, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8159, 4, 12, #[0, 0, 1,
    0, 0, 0]⟩, ⟨6, 8159, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 8159, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    8159, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8159, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8159, 6, 6, #[0,
    0, 0, 1, 0, 0]⟩, ⟨6, 8159, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 8159, 6, 6, #[0, 1, 0, 0, 0, 0]⟩,
    ⟨6, 8159, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 8159, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8159, 6, 7,
    #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8159, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8159, 6, 7, #[0, 0, 1, 0, 0,
    0]⟩, ⟨6, 8159, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 8159, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 8159,
    6, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8159, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8159, 6, 8, #[0, 0, 0,
    0, 1, 0]⟩, ⟨6, 8159, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 8159, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, ⟨6,
    8159, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 8159, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 8159, 6, 9, #[0,
    0, 0, 0, 0, 0]⟩, ⟨6, 8159, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8159, 6, 9, #[0, 0, 0, 0, 1, 0]⟩,
    ⟨6, 8159, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 8159, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 8159, 6, 9,
    #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 8159, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8159, 6, 10, #[0, 0, 0, 0,
    0, 1]⟩, ⟨6, 8159, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8159, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, ⟨6,
    8159, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 8159, 6, 11, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8159, 6, 11,
    #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8159, 6, 11, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8159, 6, 11, #[0, 0, 0, 1,
    0, 0]⟩, ⟨6, 8159, 6, 11, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 8159, 6, 11, #[0, 1, 0, 0, 0, 0]⟩, ⟨6,
    8159, 6, 11, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 8159, 6, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8159, 6, 12,
    #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8159, 6, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8159, 6, 12, #[0, 0, 0, 1,
    0, 0]⟩, ⟨6, 8159, 6, 12, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 8159, 6, 12, #[0, 1, 0, 0, 0, 0]⟩, ⟨6,
    8159, 6, 12, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 8159, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8159, 8, 8, #[
    0, 0, 0, 0, 0, 1]⟩, ⟨6, 8159, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8159, 8, 8, #[0, 0, 1, 0, 0, 0
    ]⟩, ⟨6, 8159, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 8159, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 8159, 8,
    11, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8159, 8, 11, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8159, 8, 11, #[0, 0, 0,
    0, 1, 0]⟩, ⟨6, 8159, 8, 11, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 8159, 8, 11, #[1, 0, 0, 0, 0, 0]⟩, ⟨6,
    8159, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8159, 8, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8159, 8, 12,
    #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8159, 8, 12, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 8159, 8, 12, #[0, 1, 0, 0,
    0, 0]⟩, ⟨6, 8159, 8, 12, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 8159, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    8159, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8159, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8159, 12,
    12, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 8159, 12, 12, #[1, 0, 0, 0, 0, 0]⟩]
theorem group6_8159_valid : ∀ k ∈ group6Mask8159, ∃ K, serialize K = k :=
  sharedTargetsWithActionsOK_sound (8159 : ActiveMask 4) (ReplayMin.Minimum6.minimum _ (by
    decide +kernel)) ReplayCompact.Counts6.actions150 ReplayCompact.Counts6.actionsOK150 _ (by
    decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 15509. -/
noncomputable def v15509 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 0 ⟨6, 8159, 0, 0, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15510. -/
noncomputable def v15510 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 1 ⟨6, 8159, 0, 0, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15511. -/
noncomputable def v15511 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 2 ⟨6, 8159, 0, 0, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15512. -/
noncomputable def v15512 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 3 ⟨6, 8159, 0, 0, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15513. -/
noncomputable def v15513 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 4 ⟨6, 8159, 0, 0, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15514. -/
noncomputable def v15514 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 5 ⟨6, 8159, 0, 0, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15515. -/
noncomputable def v15515 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 6 ⟨6, 8159, 0, 1, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15516. -/
noncomputable def v15516 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 7 ⟨6, 8159, 0, 1, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15517. -/
noncomputable def v15517 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 8 ⟨6, 8159, 0, 1, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15518. -/
noncomputable def v15518 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 9 ⟨6, 8159, 0, 1, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15519. -/
noncomputable def v15519 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 10 ⟨6, 8159, 0, 1, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15520. -/
noncomputable def v15520 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 11 ⟨6, 8159, 0, 2, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15521. -/
noncomputable def v15521 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 12 ⟨6, 8159, 0, 2, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15522. -/
noncomputable def v15522 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 13 ⟨6, 8159, 0, 2, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15523. -/
noncomputable def v15523 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 14 ⟨6, 8159, 0, 2, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15524. -/
noncomputable def v15524 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 15 ⟨6, 8159, 0, 2, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15525. -/
noncomputable def v15525 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 16 ⟨6, 8159, 0, 2, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15526. -/
noncomputable def v15526 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 17 ⟨6, 8159, 0, 2, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15527. -/
noncomputable def v15527 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 18 ⟨6, 8159, 0, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15528. -/
noncomputable def v15528 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 19 ⟨6, 8159, 0, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15529. -/
noncomputable def v15529 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 20 ⟨6, 8159, 0, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15530. -/
noncomputable def v15530 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 21 ⟨6, 8159, 0, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15531. -/
noncomputable def v15531 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 22 ⟨6, 8159, 0, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15532. -/
noncomputable def v15532 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 23 ⟨6, 8159, 0, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15533. -/
noncomputable def v15533 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 24 ⟨6, 8159, 0, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15534. -/
noncomputable def v15534 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 25 ⟨6, 8159, 0, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15535. -/
noncomputable def v15535 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 26 ⟨6, 8159, 0, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15536. -/
noncomputable def v15536 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 27 ⟨6, 8159, 0, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15537. -/
noncomputable def v15537 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 28 ⟨6, 8159, 0, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15538. -/
noncomputable def v15538 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 29 ⟨6, 8159, 0, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15539. -/
noncomputable def v15539 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 30 ⟨6, 8159, 0, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15540. -/
noncomputable def v15540 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 31 ⟨6, 8159, 0, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15541. -/
noncomputable def v15541 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 32 ⟨6, 8159, 0, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15542. -/
noncomputable def v15542 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 33 ⟨6, 8159, 0, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15543. -/
noncomputable def v15543 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 34 ⟨6, 8159, 0, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15544. -/
noncomputable def v15544 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 35 ⟨6, 8159, 0, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15545. -/
noncomputable def v15545 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 36 ⟨6, 8159, 0, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15546. -/
noncomputable def v15546 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 37 ⟨6, 8159, 0, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15547. -/
noncomputable def v15547 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 38 ⟨6, 8159, 0, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15548. -/
noncomputable def v15548 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 39 ⟨6, 8159, 0, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15549. -/
noncomputable def v15549 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 40 ⟨6, 8159, 0, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15550. -/
noncomputable def v15550 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 41 ⟨6, 8159, 0, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15551. -/
noncomputable def v15551 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 42 ⟨6, 8159, 0, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15552. -/
noncomputable def v15552 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 43 ⟨6, 8159, 0, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15553. -/
noncomputable def v15553 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 44 ⟨6, 8159, 0, 11, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15554. -/
noncomputable def v15554 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 45 ⟨6, 8159, 0, 11, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15555. -/
noncomputable def v15555 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 46 ⟨6, 8159, 0, 11, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15556. -/
noncomputable def v15556 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 47 ⟨6, 8159, 0, 11, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15557. -/
noncomputable def v15557 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 48 ⟨6, 8159, 0, 11, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15558. -/
noncomputable def v15558 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 49 ⟨6, 8159, 0, 11, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15559. -/
noncomputable def v15559 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 50 ⟨6, 8159, 0, 12, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15560. -/
noncomputable def v15560 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 51 ⟨6, 8159, 0, 12, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15561. -/
noncomputable def v15561 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 52 ⟨6, 8159, 0, 12, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15562. -/
noncomputable def v15562 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 53 ⟨6, 8159, 0, 12, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15563. -/
noncomputable def v15563 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 54 ⟨6, 8159, 0, 12, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15564. -/
noncomputable def v15564 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 55 ⟨6, 8159, 0, 12, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15565. -/
noncomputable def v15565 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 56 ⟨6, 8159, 2, 2, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15566. -/
noncomputable def v15566 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 57 ⟨6, 8159, 2, 2, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15567. -/
noncomputable def v15567 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 58 ⟨6, 8159, 2, 2, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15568. -/
noncomputable def v15568 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 59 ⟨6, 8159, 2, 2, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15569. -/
noncomputable def v15569 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 60 ⟨6, 8159, 2, 2, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15570. -/
noncomputable def v15570 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 61 ⟨6, 8159, 2, 2, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15571. -/
noncomputable def v15571 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 62 ⟨6, 8159, 2, 3, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15572. -/
noncomputable def v15572 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 63 ⟨6, 8159, 2, 3, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15573. -/
noncomputable def v15573 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 64 ⟨6, 8159, 2, 3, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15574. -/
noncomputable def v15574 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 65 ⟨6, 8159, 2, 3, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15575. -/
noncomputable def v15575 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 66 ⟨6, 8159, 2, 3, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15576. -/
noncomputable def v15576 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 67 ⟨6, 8159, 2, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15577. -/
noncomputable def v15577 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 68 ⟨6, 8159, 2, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15578. -/
noncomputable def v15578 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 69 ⟨6, 8159, 2, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15579. -/
noncomputable def v15579 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 70 ⟨6, 8159, 2, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15580. -/
noncomputable def v15580 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 71 ⟨6, 8159, 2, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15581. -/
noncomputable def v15581 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 72 ⟨6, 8159, 2, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15582. -/
noncomputable def v15582 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 73 ⟨6, 8159, 2, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15583. -/
noncomputable def v15583 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 74 ⟨6, 8159, 2, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15584. -/
noncomputable def v15584 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 75 ⟨6, 8159, 2, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15585. -/
noncomputable def v15585 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 76 ⟨6, 8159, 2, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15586. -/
noncomputable def v15586 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 77 ⟨6, 8159, 2, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15587. -/
noncomputable def v15587 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 78 ⟨6, 8159, 2, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15588. -/
noncomputable def v15588 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 79 ⟨6, 8159, 2, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15589. -/
noncomputable def v15589 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 80 ⟨6, 8159, 2, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15590. -/
noncomputable def v15590 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 81 ⟨6, 8159, 2, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15591. -/
noncomputable def v15591 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 82 ⟨6, 8159, 2, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15592. -/
noncomputable def v15592 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 83 ⟨6, 8159, 2, 7, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15593. -/
noncomputable def v15593 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 84 ⟨6, 8159, 2, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15594. -/
noncomputable def v15594 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 85 ⟨6, 8159, 2, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15595. -/
noncomputable def v15595 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 86 ⟨6, 8159, 2, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15596. -/
noncomputable def v15596 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 87 ⟨6, 8159, 2, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15597. -/
noncomputable def v15597 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 88 ⟨6, 8159, 2, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15598. -/
noncomputable def v15598 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 89 ⟨6, 8159, 2, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15599. -/
noncomputable def v15599 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 90 ⟨6, 8159, 2, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15600. -/
noncomputable def v15600 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 91 ⟨6, 8159, 2, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15601. -/
noncomputable def v15601 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 92 ⟨6, 8159, 2, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15602. -/
noncomputable def v15602 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 93 ⟨6, 8159, 2, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15603. -/
noncomputable def v15603 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 94 ⟨6, 8159, 2, 12, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15604. -/
noncomputable def v15604 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 95 ⟨6, 8159, 2, 12, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15605. -/
noncomputable def v15605 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 96 ⟨6, 8159, 2, 12, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15606. -/
noncomputable def v15606 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 97 ⟨6, 8159, 2, 12, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15607. -/
noncomputable def v15607 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 98 ⟨6, 8159, 2, 12, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15608. -/
noncomputable def v15608 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 99 ⟨6, 8159, 2, 12, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15609. -/
noncomputable def v15609 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 100 ⟨6, 8159, 4, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15610. -/
noncomputable def v15610 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 101 ⟨6, 8159, 4, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15611. -/
noncomputable def v15611 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 102 ⟨6, 8159, 4, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15612. -/
noncomputable def v15612 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 103 ⟨6, 8159, 4, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15613. -/
noncomputable def v15613 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 104 ⟨6, 8159, 4, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15614. -/
noncomputable def v15614 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 105 ⟨6, 8159, 4, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15615. -/
noncomputable def v15615 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 106 ⟨6, 8159, 4, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15616. -/
noncomputable def v15616 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 107 ⟨6, 8159, 4, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15617. -/
noncomputable def v15617 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 108 ⟨6, 8159, 4, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15618. -/
noncomputable def v15618 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 109 ⟨6, 8159, 4, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15619. -/
noncomputable def v15619 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 110 ⟨6, 8159, 4, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15620. -/
noncomputable def v15620 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 111 ⟨6, 8159, 4, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15621. -/
noncomputable def v15621 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 112 ⟨6, 8159, 4, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15622. -/
noncomputable def v15622 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 113 ⟨6, 8159, 4, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15623. -/
noncomputable def v15623 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 114 ⟨6, 8159, 4, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15624. -/
noncomputable def v15624 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 115 ⟨6, 8159, 4, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15625. -/
noncomputable def v15625 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 116 ⟨6, 8159, 4, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15626. -/
noncomputable def v15626 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 117 ⟨6, 8159, 4, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15627. -/
noncomputable def v15627 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 118 ⟨6, 8159, 4, 12, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15628. -/
noncomputable def v15628 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 119 ⟨6, 8159, 4, 12, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15629. -/
noncomputable def v15629 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 120 ⟨6, 8159, 4, 12, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15630. -/
noncomputable def v15630 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 121 ⟨6, 8159, 4, 12, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15631. -/
noncomputable def v15631 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 122 ⟨6, 8159, 4, 12, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15632. -/
noncomputable def v15632 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 123 ⟨6, 8159, 6, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15633. -/
noncomputable def v15633 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 124 ⟨6, 8159, 6, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15634. -/
noncomputable def v15634 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 125 ⟨6, 8159, 6, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15635. -/
noncomputable def v15635 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 126 ⟨6, 8159, 6, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15636. -/
noncomputable def v15636 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 127 ⟨6, 8159, 6, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15637. -/
noncomputable def v15637 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 128 ⟨6, 8159, 6, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15638. -/
noncomputable def v15638 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 129 ⟨6, 8159, 6, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15639. -/
noncomputable def v15639 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 130 ⟨6, 8159, 6, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15640. -/
noncomputable def v15640 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 131 ⟨6, 8159, 6, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15641. -/
noncomputable def v15641 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 132 ⟨6, 8159, 6, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15642. -/
noncomputable def v15642 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 133 ⟨6, 8159, 6, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15643. -/
noncomputable def v15643 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 134 ⟨6, 8159, 6, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15644. -/
noncomputable def v15644 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 135 ⟨6, 8159, 6, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15645. -/
noncomputable def v15645 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 136 ⟨6, 8159, 6, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15646. -/
noncomputable def v15646 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 137 ⟨6, 8159, 6, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15647. -/
noncomputable def v15647 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 138 ⟨6, 8159, 6, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15648. -/
noncomputable def v15648 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 139 ⟨6, 8159, 6, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15649. -/
noncomputable def v15649 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 140 ⟨6, 8159, 6, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15650. -/
noncomputable def v15650 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 141 ⟨6, 8159, 6, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15651. -/
noncomputable def v15651 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 142 ⟨6, 8159, 6, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15652. -/
noncomputable def v15652 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 143 ⟨6, 8159, 6, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15653. -/
noncomputable def v15653 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 144 ⟨6, 8159, 6, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15654. -/
noncomputable def v15654 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 145 ⟨6, 8159, 6, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15655. -/
noncomputable def v15655 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 146 ⟨6, 8159, 6, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15656. -/
noncomputable def v15656 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 147 ⟨6, 8159, 6, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15657. -/
noncomputable def v15657 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 148 ⟨6, 8159, 6, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15658. -/
noncomputable def v15658 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 149 ⟨6, 8159, 6, 10, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15659. -/
noncomputable def v15659 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 150 ⟨6, 8159, 6, 10, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15660. -/
noncomputable def v15660 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 151 ⟨6, 8159, 6, 10, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15661. -/
noncomputable def v15661 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 152 ⟨6, 8159, 6, 10, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15662. -/
noncomputable def v15662 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 153 ⟨6, 8159, 6, 10, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15663. -/
noncomputable def v15663 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 154 ⟨6, 8159, 6, 11, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15664. -/
noncomputable def v15664 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 155 ⟨6, 8159, 6, 11, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15665. -/
noncomputable def v15665 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 156 ⟨6, 8159, 6, 11, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15666. -/
noncomputable def v15666 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 157 ⟨6, 8159, 6, 11, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15667. -/
noncomputable def v15667 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 158 ⟨6, 8159, 6, 11, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15668. -/
noncomputable def v15668 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 159 ⟨6, 8159, 6, 11, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15669. -/
noncomputable def v15669 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 160 ⟨6, 8159, 6, 11, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15670. -/
noncomputable def v15670 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 161 ⟨6, 8159, 6, 12, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15671. -/
noncomputable def v15671 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 162 ⟨6, 8159, 6, 12, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15672. -/
noncomputable def v15672 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 163 ⟨6, 8159, 6, 12, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15673. -/
noncomputable def v15673 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 164 ⟨6, 8159, 6, 12, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15674. -/
noncomputable def v15674 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 165 ⟨6, 8159, 6, 12, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15675. -/
noncomputable def v15675 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 166 ⟨6, 8159, 6, 12, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15676. -/
noncomputable def v15676 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 167 ⟨6, 8159, 6, 12, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15677. -/
noncomputable def v15677 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 168 ⟨6, 8159, 8, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15678. -/
noncomputable def v15678 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 169 ⟨6, 8159, 8, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15679. -/
noncomputable def v15679 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 170 ⟨6, 8159, 8, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15680. -/
noncomputable def v15680 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 171 ⟨6, 8159, 8, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15681. -/
noncomputable def v15681 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 172 ⟨6, 8159, 8, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15682. -/
noncomputable def v15682 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 173 ⟨6, 8159, 8, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15683. -/
noncomputable def v15683 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 174 ⟨6, 8159, 8, 11, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15684. -/
noncomputable def v15684 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 175 ⟨6, 8159, 8, 11, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15685. -/
noncomputable def v15685 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 176 ⟨6, 8159, 8, 11, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15686. -/
noncomputable def v15686 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 177 ⟨6, 8159, 8, 11, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15687. -/
noncomputable def v15687 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 178 ⟨6, 8159, 8, 11, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15688. -/
noncomputable def v15688 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 179 ⟨6, 8159, 8, 12, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15689. -/
noncomputable def v15689 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 180 ⟨6, 8159, 8, 12, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15690. -/
noncomputable def v15690 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 181 ⟨6, 8159, 8, 12, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15691. -/
noncomputable def v15691 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 182 ⟨6, 8159, 8, 12, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15692. -/
noncomputable def v15692 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 183 ⟨6, 8159, 8, 12, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15693. -/
noncomputable def v15693 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 184 ⟨6, 8159, 8, 12, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15694. -/
noncomputable def v15694 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 185 ⟨6, 8159, 12, 12, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15695. -/
noncomputable def v15695 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 186 ⟨6, 8159, 12, 12, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15696. -/
noncomputable def v15696 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 187 ⟨6, 8159, 12, 12, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15697. -/
noncomputable def v15697 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 188 ⟨6, 8159, 12, 12, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15698. -/
noncomputable def v15698 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8159 group6_8159_valid 189 ⟨6, 8159, 12, 12, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
end EN.Certificate.SharedKeys
