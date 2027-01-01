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
/-- The canonical keys on 6 active vertices and adjacency mask 6010. -/
noncomputable def group6Mask6010 : List PatternKey := [⟨6, 6010, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    6010, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6010, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6010, 1, 1, #[0,
    0, 0, 1, 0, 0]⟩, ⟨6, 6010, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6010, 1, 1, #[0, 1, 0, 0, 0, 0]⟩,
    ⟨6, 6010, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6010, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6010, 1, 3,
    #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6010, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6010, 1, 3, #[0, 0, 0, 1, 0,
    0]⟩, ⟨6, 6010, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6010, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6010,
    1, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6010, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6010, 1, 4, #[0, 0, 0,
    0, 0, 1]⟩, ⟨6, 6010, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6010, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, ⟨6,
    6010, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6010, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6010, 1, 4, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 6010, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6010, 1, 5, #[0, 0, 0, 0, 0, 1]⟩,
    ⟨6, 6010, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6010, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6010, 1, 5,
    #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6010, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6010, 1, 6, #[0, 0, 0, 0, 0,
    1]⟩, ⟨6, 6010, 1, 6, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6010, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6010,
    1, 6, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6010, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6010, 1, 6, #[1, 0, 0,
    0, 0, 0]⟩, ⟨6, 6010, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6010, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6,
    6010, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6010, 1, 8, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6010, 1, 8, #[0,
    0, 1, 0, 0, 0]⟩, ⟨6, 6010, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6010, 1, 8, #[1, 0, 0, 0, 0, 0]⟩,
    ⟨6, 6010, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6010, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6010, 1, 9,
    #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6010, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6010, 1, 9, #[0, 0, 1, 0, 0,
    0]⟩, ⟨6, 6010, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6010, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6010,
    1, 10, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6010, 1, 10, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6010, 1, 10, #[0, 0,
    0, 0, 1, 0]⟩, ⟨6, 6010, 1, 10, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6010, 1, 10, #[0, 0, 1, 0, 0, 0]⟩,
    ⟨6, 6010, 1, 10, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6010, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6010, 1,
    12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6010, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6010, 1, 12, #[0, 0, 0,
    0, 1, 0]⟩, ⟨6, 6010, 1, 12, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6010, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, ⟨6,
    6010, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6010, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6010, 3, 3, #[
    0, 0, 0, 0, 0, 0]⟩, ⟨6, 6010, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6010, 3, 3, #[0, 0, 0, 0, 1, 0
    ]⟩, ⟨6, 6010, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6010, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6010, 3,
    3, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6010, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6010, 3, 4, #[0, 0, 0, 0,
    0, 0]⟩, ⟨6, 6010, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6010, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6,
    6010, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6010, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6010, 3, 4, #[0,
    1, 0, 0, 0, 0]⟩, ⟨6, 6010, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6010, 3, 6, #[0, 0, 0, 0, 0, 0]⟩,
    ⟨6, 6010, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6010, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6010, 3, 6,
    #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6010, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6010, 3, 8, #[0, 0, 0, 0, 0,
    0]⟩, ⟨6, 6010, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6010, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6010,
    3, 8, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6010, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6010, 3, 8, #[0, 1, 0,
    0, 0, 0]⟩, ⟨6, 6010, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6010, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    6010, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6010, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6010, 3, 9, #[0,
    0, 0, 1, 0, 0]⟩, ⟨6, 6010, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6010, 3, 9, #[0, 1, 0, 0, 0, 0]⟩,
    ⟨6, 6010, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6010, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6010, 3,
    10, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6010, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6010, 3, 10, #[0, 0, 0,
    1, 0, 0]⟩, ⟨6, 6010, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6010, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, ⟨6,
    6010, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6010, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6010, 3, 12,
    #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6010, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6010, 3, 12, #[0, 0, 0, 1,
    0, 0]⟩, ⟨6, 6010, 3, 12, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6010, 3, 12, #[0, 1, 0, 0, 0, 0]⟩, ⟨6,
    6010, 3, 12, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6010, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6010, 4, 4, #[
    0, 0, 0, 0, 0, 1]⟩, ⟨6, 6010, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6010, 4, 4, #[0, 0, 0, 1, 0, 0
    ]⟩, ⟨6, 6010, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6010, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6010, 4,
    4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6010, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6010, 4, 8, #[0, 0, 0, 0,
    0, 1]⟩, ⟨6, 6010, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6010, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, ⟨6,
    6010, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6010, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6010, 4, 9, #[0,
    0, 0, 0, 0, 1]⟩, ⟨6, 6010, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6010, 4, 9, #[0, 0, 0, 1, 0, 0]⟩,
    ⟨6, 6010, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6010, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6010, 4, 9,
    #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6010, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6010, 4, 10, #[0, 0, 0, 0,
    0, 1]⟩, ⟨6, 6010, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6010, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, ⟨6,
    6010, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6010, 4, 10, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6010, 4, 10,
    #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6010, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6010, 4, 12, #[0, 0, 0, 0,
    0, 1]⟩, ⟨6, 6010, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6010, 4, 12, #[0, 0, 0, 1, 0, 0]⟩, ⟨6,
    6010, 4, 12, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6010, 4, 12, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6010, 4, 12,
    #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6010, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6010, 9, 9, #[0, 0, 0, 0, 0,
    1]⟩, ⟨6, 6010, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6010, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6010,
    9, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6010, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6010, 9, 9, #[1, 0, 0,
    0, 0, 0]⟩, ⟨6, 6010, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6010, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, ⟨6,
    6010, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6010, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6010, 9, 10,
    #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6010, 9, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6010, 9, 12, #[0, 0, 0, 0,
    0, 1]⟩, ⟨6, 6010, 9, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6010, 9, 12, #[0, 0, 0, 1, 0, 0]⟩, ⟨6,
    6010, 9, 12, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6010, 9, 12, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6010, 9, 12,
    #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6010, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6010, 12, 12, #[0, 0, 0,
    0, 0, 1]⟩, ⟨6, 6010, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6010, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, ⟨
    6, 6010, 12, 12, #[0, 1, 0, 0, 0, 0]⟩]
theorem group6_6010_valid : ∀ k ∈ group6Mask6010, ∃ K, serialize K = k :=
  sharedTargetsWithActionsOK_sound (6010 : ActiveMask 4) (ReplayMin.Minimum6.minimum _ (by
    decide +kernel)) ReplayCompact.Counts6.actions135 ReplayCompact.Counts6.actionsOK135 _ (by
    decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 13458. -/
noncomputable def v13458 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 0 ⟨6, 6010, 1, 1, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13459. -/
noncomputable def v13459 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 1 ⟨6, 6010, 1, 1, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13460. -/
noncomputable def v13460 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 2 ⟨6, 6010, 1, 1, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13461. -/
noncomputable def v13461 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 3 ⟨6, 6010, 1, 1, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13462. -/
noncomputable def v13462 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 4 ⟨6, 6010, 1, 1, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13463. -/
noncomputable def v13463 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 5 ⟨6, 6010, 1, 1, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13464. -/
noncomputable def v13464 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 6 ⟨6, 6010, 1, 1, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13465. -/
noncomputable def v13465 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 7 ⟨6, 6010, 1, 3, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13466. -/
noncomputable def v13466 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 8 ⟨6, 6010, 1, 3, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13467. -/
noncomputable def v13467 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 9 ⟨6, 6010, 1, 3, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13468. -/
noncomputable def v13468 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 10 ⟨6, 6010, 1, 3, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13469. -/
noncomputable def v13469 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 11 ⟨6, 6010, 1, 3, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13470. -/
noncomputable def v13470 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 12 ⟨6, 6010, 1, 3, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13471. -/
noncomputable def v13471 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 13 ⟨6, 6010, 1, 3, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13472. -/
noncomputable def v13472 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 14 ⟨6, 6010, 1, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13473. -/
noncomputable def v13473 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 15 ⟨6, 6010, 1, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13474. -/
noncomputable def v13474 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 16 ⟨6, 6010, 1, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13475. -/
noncomputable def v13475 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 17 ⟨6, 6010, 1, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13476. -/
noncomputable def v13476 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 18 ⟨6, 6010, 1, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13477. -/
noncomputable def v13477 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 19 ⟨6, 6010, 1, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13478. -/
noncomputable def v13478 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 20 ⟨6, 6010, 1, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13479. -/
noncomputable def v13479 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 21 ⟨6, 6010, 1, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13480. -/
noncomputable def v13480 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 22 ⟨6, 6010, 1, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13481. -/
noncomputable def v13481 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 23 ⟨6, 6010, 1, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13482. -/
noncomputable def v13482 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 24 ⟨6, 6010, 1, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13483. -/
noncomputable def v13483 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 25 ⟨6, 6010, 1, 5, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13484. -/
noncomputable def v13484 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 26 ⟨6, 6010, 1, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13485. -/
noncomputable def v13485 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 27 ⟨6, 6010, 1, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13486. -/
noncomputable def v13486 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 28 ⟨6, 6010, 1, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13487. -/
noncomputable def v13487 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 29 ⟨6, 6010, 1, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13488. -/
noncomputable def v13488 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 30 ⟨6, 6010, 1, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13489. -/
noncomputable def v13489 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 31 ⟨6, 6010, 1, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13490. -/
noncomputable def v13490 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 32 ⟨6, 6010, 1, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13491. -/
noncomputable def v13491 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 33 ⟨6, 6010, 1, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13492. -/
noncomputable def v13492 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 34 ⟨6, 6010, 1, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13493. -/
noncomputable def v13493 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 35 ⟨6, 6010, 1, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13494. -/
noncomputable def v13494 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 36 ⟨6, 6010, 1, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13495. -/
noncomputable def v13495 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 37 ⟨6, 6010, 1, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13496. -/
noncomputable def v13496 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 38 ⟨6, 6010, 1, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13497. -/
noncomputable def v13497 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 39 ⟨6, 6010, 1, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13498. -/
noncomputable def v13498 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 40 ⟨6, 6010, 1, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13499. -/
noncomputable def v13499 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 41 ⟨6, 6010, 1, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13500. -/
noncomputable def v13500 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 42 ⟨6, 6010, 1, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13501. -/
noncomputable def v13501 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 43 ⟨6, 6010, 1, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13502. -/
noncomputable def v13502 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 44 ⟨6, 6010, 1, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13503. -/
noncomputable def v13503 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 45 ⟨6, 6010, 1, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13504. -/
noncomputable def v13504 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 46 ⟨6, 6010, 1, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13505. -/
noncomputable def v13505 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 47 ⟨6, 6010, 1, 10, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13506. -/
noncomputable def v13506 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 48 ⟨6, 6010, 1, 10, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13507. -/
noncomputable def v13507 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 49 ⟨6, 6010, 1, 10, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13508. -/
noncomputable def v13508 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 50 ⟨6, 6010, 1, 10, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13509. -/
noncomputable def v13509 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 51 ⟨6, 6010, 1, 10, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13510. -/
noncomputable def v13510 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 52 ⟨6, 6010, 1, 10, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13511. -/
noncomputable def v13511 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 53 ⟨6, 6010, 1, 10, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13512. -/
noncomputable def v13512 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 54 ⟨6, 6010, 1, 12, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13513. -/
noncomputable def v13513 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 55 ⟨6, 6010, 1, 12, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13514. -/
noncomputable def v13514 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 56 ⟨6, 6010, 1, 12, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13515. -/
noncomputable def v13515 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 57 ⟨6, 6010, 1, 12, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13516. -/
noncomputable def v13516 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 58 ⟨6, 6010, 1, 12, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13517. -/
noncomputable def v13517 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 59 ⟨6, 6010, 1, 12, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13518. -/
noncomputable def v13518 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 60 ⟨6, 6010, 1, 12, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13519. -/
noncomputable def v13519 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 61 ⟨6, 6010, 3, 3, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13520. -/
noncomputable def v13520 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 62 ⟨6, 6010, 3, 3, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13521. -/
noncomputable def v13521 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 63 ⟨6, 6010, 3, 3, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13522. -/
noncomputable def v13522 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 64 ⟨6, 6010, 3, 3, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13523. -/
noncomputable def v13523 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 65 ⟨6, 6010, 3, 3, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13524. -/
noncomputable def v13524 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 66 ⟨6, 6010, 3, 3, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13525. -/
noncomputable def v13525 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 67 ⟨6, 6010, 3, 3, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13526. -/
noncomputable def v13526 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 68 ⟨6, 6010, 3, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13527. -/
noncomputable def v13527 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 69 ⟨6, 6010, 3, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13528. -/
noncomputable def v13528 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 70 ⟨6, 6010, 3, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13529. -/
noncomputable def v13529 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 71 ⟨6, 6010, 3, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13530. -/
noncomputable def v13530 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 72 ⟨6, 6010, 3, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13531. -/
noncomputable def v13531 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 73 ⟨6, 6010, 3, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13532. -/
noncomputable def v13532 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 74 ⟨6, 6010, 3, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13533. -/
noncomputable def v13533 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 75 ⟨6, 6010, 3, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13534. -/
noncomputable def v13534 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 76 ⟨6, 6010, 3, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13535. -/
noncomputable def v13535 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 77 ⟨6, 6010, 3, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13536. -/
noncomputable def v13536 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 78 ⟨6, 6010, 3, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13537. -/
noncomputable def v13537 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 79 ⟨6, 6010, 3, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13538. -/
noncomputable def v13538 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 80 ⟨6, 6010, 3, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13539. -/
noncomputable def v13539 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 81 ⟨6, 6010, 3, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13540. -/
noncomputable def v13540 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 82 ⟨6, 6010, 3, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13541. -/
noncomputable def v13541 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 83 ⟨6, 6010, 3, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13542. -/
noncomputable def v13542 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 84 ⟨6, 6010, 3, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13543. -/
noncomputable def v13543 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 85 ⟨6, 6010, 3, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13544. -/
noncomputable def v13544 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 86 ⟨6, 6010, 3, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13545. -/
noncomputable def v13545 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 87 ⟨6, 6010, 3, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13546. -/
noncomputable def v13546 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 88 ⟨6, 6010, 3, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13547. -/
noncomputable def v13547 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 89 ⟨6, 6010, 3, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13548. -/
noncomputable def v13548 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 90 ⟨6, 6010, 3, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13549. -/
noncomputable def v13549 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 91 ⟨6, 6010, 3, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13550. -/
noncomputable def v13550 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 92 ⟨6, 6010, 3, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13551. -/
noncomputable def v13551 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 93 ⟨6, 6010, 3, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13552. -/
noncomputable def v13552 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 94 ⟨6, 6010, 3, 10, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13553. -/
noncomputable def v13553 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 95 ⟨6, 6010, 3, 10, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13554. -/
noncomputable def v13554 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 96 ⟨6, 6010, 3, 10, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13555. -/
noncomputable def v13555 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 97 ⟨6, 6010, 3, 10, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13556. -/
noncomputable def v13556 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 98 ⟨6, 6010, 3, 10, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13557. -/
noncomputable def v13557 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 99 ⟨6, 6010, 3, 10, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13558. -/
noncomputable def v13558 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 100 ⟨6, 6010, 3, 10, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13559. -/
noncomputable def v13559 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 101 ⟨6, 6010, 3, 12, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13560. -/
noncomputable def v13560 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 102 ⟨6, 6010, 3, 12, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13561. -/
noncomputable def v13561 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 103 ⟨6, 6010, 3, 12, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13562. -/
noncomputable def v13562 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 104 ⟨6, 6010, 3, 12, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13563. -/
noncomputable def v13563 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 105 ⟨6, 6010, 3, 12, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13564. -/
noncomputable def v13564 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 106 ⟨6, 6010, 3, 12, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13565. -/
noncomputable def v13565 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 107 ⟨6, 6010, 3, 12, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13566. -/
noncomputable def v13566 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 108 ⟨6, 6010, 4, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13567. -/
noncomputable def v13567 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 109 ⟨6, 6010, 4, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13568. -/
noncomputable def v13568 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 110 ⟨6, 6010, 4, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13569. -/
noncomputable def v13569 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 111 ⟨6, 6010, 4, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13570. -/
noncomputable def v13570 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 112 ⟨6, 6010, 4, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13571. -/
noncomputable def v13571 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 113 ⟨6, 6010, 4, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13572. -/
noncomputable def v13572 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 114 ⟨6, 6010, 4, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13573. -/
noncomputable def v13573 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 115 ⟨6, 6010, 4, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13574. -/
noncomputable def v13574 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 116 ⟨6, 6010, 4, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13575. -/
noncomputable def v13575 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 117 ⟨6, 6010, 4, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13576. -/
noncomputable def v13576 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 118 ⟨6, 6010, 4, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13577. -/
noncomputable def v13577 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 119 ⟨6, 6010, 4, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13578. -/
noncomputable def v13578 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 120 ⟨6, 6010, 4, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13579. -/
noncomputable def v13579 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 121 ⟨6, 6010, 4, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13580. -/
noncomputable def v13580 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 122 ⟨6, 6010, 4, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13581. -/
noncomputable def v13581 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 123 ⟨6, 6010, 4, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13582. -/
noncomputable def v13582 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 124 ⟨6, 6010, 4, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13583. -/
noncomputable def v13583 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 125 ⟨6, 6010, 4, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13584. -/
noncomputable def v13584 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 126 ⟨6, 6010, 4, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13585. -/
noncomputable def v13585 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 127 ⟨6, 6010, 4, 10, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13586. -/
noncomputable def v13586 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 128 ⟨6, 6010, 4, 10, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13587. -/
noncomputable def v13587 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 129 ⟨6, 6010, 4, 10, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13588. -/
noncomputable def v13588 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 130 ⟨6, 6010, 4, 10, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13589. -/
noncomputable def v13589 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 131 ⟨6, 6010, 4, 10, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13590. -/
noncomputable def v13590 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 132 ⟨6, 6010, 4, 10, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13591. -/
noncomputable def v13591 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 133 ⟨6, 6010, 4, 10, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13592. -/
noncomputable def v13592 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 134 ⟨6, 6010, 4, 12, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13593. -/
noncomputable def v13593 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 135 ⟨6, 6010, 4, 12, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13594. -/
noncomputable def v13594 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 136 ⟨6, 6010, 4, 12, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13595. -/
noncomputable def v13595 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 137 ⟨6, 6010, 4, 12, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13596. -/
noncomputable def v13596 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 138 ⟨6, 6010, 4, 12, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13597. -/
noncomputable def v13597 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 139 ⟨6, 6010, 4, 12, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13598. -/
noncomputable def v13598 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 140 ⟨6, 6010, 4, 12, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13599. -/
noncomputable def v13599 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 141 ⟨6, 6010, 9, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13600. -/
noncomputable def v13600 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 142 ⟨6, 6010, 9, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13601. -/
noncomputable def v13601 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 143 ⟨6, 6010, 9, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13602. -/
noncomputable def v13602 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 144 ⟨6, 6010, 9, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13603. -/
noncomputable def v13603 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 145 ⟨6, 6010, 9, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13604. -/
noncomputable def v13604 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 146 ⟨6, 6010, 9, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13605. -/
noncomputable def v13605 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 147 ⟨6, 6010, 9, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13606. -/
noncomputable def v13606 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 148 ⟨6, 6010, 9, 10, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13607. -/
noncomputable def v13607 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 149 ⟨6, 6010, 9, 10, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13608. -/
noncomputable def v13608 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 150 ⟨6, 6010, 9, 10, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13609. -/
noncomputable def v13609 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 151 ⟨6, 6010, 9, 10, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13610. -/
noncomputable def v13610 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 152 ⟨6, 6010, 9, 10, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13611. -/
noncomputable def v13611 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 153 ⟨6, 6010, 9, 12, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13612. -/
noncomputable def v13612 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 154 ⟨6, 6010, 9, 12, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13613. -/
noncomputable def v13613 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 155 ⟨6, 6010, 9, 12, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13614. -/
noncomputable def v13614 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 156 ⟨6, 6010, 9, 12, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13615. -/
noncomputable def v13615 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 157 ⟨6, 6010, 9, 12, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13616. -/
noncomputable def v13616 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 158 ⟨6, 6010, 9, 12, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13617. -/
noncomputable def v13617 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 159 ⟨6, 6010, 9, 12, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13618. -/
noncomputable def v13618 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 160 ⟨6, 6010, 12, 12, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13619. -/
noncomputable def v13619 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 161 ⟨6, 6010, 12, 12, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13620. -/
noncomputable def v13620 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 162 ⟨6, 6010, 12, 12, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13621. -/
noncomputable def v13621 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 163 ⟨6, 6010, 12, 12, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13622. -/
noncomputable def v13622 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6010 group6_6010_valid 164 ⟨6, 6010, 12, 12, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The canonical keys on 6 active vertices and adjacency mask 6011. -/
noncomputable def group6Mask6011 : List PatternKey := [⟨6, 6011, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    6011, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6011, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6011, 0, 0, #[0,
    0, 1, 0, 0, 0]⟩, ⟨6, 6011, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6011, 0, 1, #[0, 0, 0, 0, 0, 0]⟩,
    ⟨6, 6011, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6011, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6011, 0, 1,
    #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6011, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6011, 0, 1, #[0, 1, 0, 0, 0,
    0]⟩, ⟨6, 6011, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6011, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6011,
    0, 3, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6011, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6011, 0, 3, #[0, 0, 0,
    1, 0, 0]⟩, ⟨6, 6011, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6011, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, ⟨6,
    6011, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6011, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6011, 0, 4, #[0,
    0, 0, 0, 0, 1]⟩, ⟨6, 6011, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6011, 0, 4, #[0, 0, 0, 1, 0, 0]⟩,
    ⟨6, 6011, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6011, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6011, 0, 4,
    #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6011, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6011, 0, 9, #[0, 0, 0, 0, 0,
    1]⟩, ⟨6, 6011, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6011, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6011,
    0, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6011, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6011, 0, 9, #[1, 0, 0,
    0, 0, 0]⟩, ⟨6, 6011, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6011, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6,
    6011, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6011, 0, 12, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6011, 0, 12,
    #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6011, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6011, 1, 1, #[0, 0, 0, 0, 0,
    1]⟩, ⟨6, 6011, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6011, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6011,
    1, 1, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6011, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6011, 1, 1, #[1, 0, 0,
    0, 0, 0]⟩, ⟨6, 6011, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6011, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, ⟨6,
    6011, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6011, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6011, 1, 3, #[0,
    0, 1, 0, 0, 0]⟩, ⟨6, 6011, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6011, 1, 3, #[1, 0, 0, 0, 0, 0]⟩,
    ⟨6, 6011, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6011, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6011, 1, 4,
    #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6011, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6011, 1, 4, #[0, 0, 1, 0, 0,
    0]⟩, ⟨6, 6011, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6011, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6011,
    1, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6011, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6011, 1, 5, #[0, 0, 0,
    0, 1, 0]⟩, ⟨6, 6011, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6011, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, ⟨6,
    6011, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6011, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6011, 1, 6, #[0,
    0, 0, 0, 1, 0]⟩, ⟨6, 6011, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6011, 1, 6, #[0, 0, 1, 0, 0, 0]⟩,
    ⟨6, 6011, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6011, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6011, 1, 8,
    #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6011, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6011, 1, 8, #[0, 0, 0, 0, 1,
    0]⟩, ⟨6, 6011, 1, 8, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6011, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6011,
    1, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6011, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6011, 1, 9, #[0, 0, 0,
    0, 0, 0]⟩, ⟨6, 6011, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6011, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6,
    6011, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6011, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6011, 1, 9, #[0,
    1, 0, 0, 0, 0]⟩, ⟨6, 6011, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6011, 1, 10, #[0, 0, 0, 0, 0, 0]
    ⟩, ⟨6, 6011, 1, 10, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6011, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6011,
    1, 10, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6011, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6011, 1, 10, #[0, 1,
    0, 0, 0, 0]⟩, ⟨6, 6011, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6011, 1, 12, #[0, 0, 0, 0, 0, 0]⟩,
    ⟨6, 6011, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6011, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6011, 1,
    12, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6011, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6011, 1, 12, #[0, 1, 0,
    0, 0, 0]⟩, ⟨6, 6011, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6011, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    6011, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6011, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6011, 3, 3, #[0,
    0, 0, 1, 0, 0]⟩, ⟨6, 6011, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6011, 3, 3, #[0, 1, 0, 0, 0, 0]⟩,
    ⟨6, 6011, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6011, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6011, 3, 4,
    #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6011, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6011, 3, 4, #[0, 0, 0, 1, 0,
    0]⟩, ⟨6, 6011, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6011, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6011,
    3, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6011, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6011, 3, 6, #[0, 0, 0,
    0, 0, 1]⟩, ⟨6, 6011, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6011, 3, 6, #[0, 0, 1, 0, 0, 0]⟩, ⟨6,
    6011, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6011, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6011, 3, 8, #[0,
    0, 0, 0, 0, 1]⟩, ⟨6, 6011, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6011, 3, 8, #[0, 0, 0, 1, 0, 0]⟩,
    ⟨6, 6011, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6011, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6011, 3, 8,
    #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6011, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6011, 3, 9, #[0, 0, 0, 0, 0,
    1]⟩, ⟨6, 6011, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6011, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6011,
    3, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6011, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6011, 3, 9, #[1, 0, 0,
    0, 0, 0]⟩, ⟨6, 6011, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6011, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, ⟨6,
    6011, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6011, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6011, 3, 10,
    #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6011, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6011, 3, 10, #[1, 0, 0, 0,
    0, 0]⟩, ⟨6, 6011, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6011, 3, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6,
    6011, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6011, 3, 12, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6011, 3, 12,
    #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6011, 3, 12, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6011, 3, 12, #[1, 0, 0, 0,
    0, 0]⟩, ⟨6, 6011, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6011, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6,
    6011, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6011, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6011, 4, 4, #[0,
    0, 1, 0, 0, 0]⟩, ⟨6, 6011, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6011, 4, 4, #[1, 0, 0, 0, 0, 0]⟩,
    ⟨6, 6011, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6011, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6011, 4, 8,
    #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6011, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6011, 4, 8, #[0, 1, 0, 0, 0,
    0]⟩, ⟨6, 6011, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6011, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6011,
    4, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6011, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6011, 4, 9, #[0, 0, 1,
    0, 0, 0]⟩, ⟨6, 6011, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6011, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6,
    6011, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6011, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6011, 4, 10,
    #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6011, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6011, 4, 10, #[0, 0, 1, 0,
    0, 0]⟩, ⟨6, 6011, 4, 10, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6011, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, ⟨6,
    6011, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6011, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6011, 4, 12,
    #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6011, 4, 12, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6011, 4, 12, #[0, 0, 1, 0,
    0, 0]⟩, ⟨6, 6011, 4, 12, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6011, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, ⟨6,
    6011, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6011, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6011, 9, 9, #[0,
    0, 0, 0, 1, 0]⟩, ⟨6, 6011, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6011, 9, 9, #[0, 0, 1, 0, 0, 0]⟩,
    ⟨6, 6011, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6011, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6011, 9, 10,
    #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6011, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6011, 9, 10, #[0, 0, 0, 0,
    1, 0]⟩, ⟨6, 6011, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6011, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, ⟨6,
    6011, 9, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6011, 9, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6011, 9, 12,
    #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6011, 9, 12, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6011, 9, 12, #[0, 0, 1, 0,
    0, 0]⟩, ⟨6, 6011, 9, 12, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6011, 9, 12, #[1, 0, 0, 0, 0, 0]⟩, ⟨6,
    6011, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6011, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6011, 12,
    12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6011, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6011, 12, 12, #[0, 1,
    0, 0, 0, 0]⟩]
theorem group6_6011_valid : ∀ k ∈ group6Mask6011, ∃ K, serialize K = k :=
  sharedTargetsWithActionsOK_sound (6011 : ActiveMask 4) (ReplayMin.Minimum6.minimum _ (by
    decide +kernel)) ReplayCompact.Counts6.actions136 ReplayCompact.Counts6.actionsOK136 _ (by
    decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 13623. -/
noncomputable def v13623 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 0 ⟨6, 6011, 0, 0, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13624. -/
noncomputable def v13624 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 1 ⟨6, 6011, 0, 0, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13625. -/
noncomputable def v13625 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 2 ⟨6, 6011, 0, 0, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13626. -/
noncomputable def v13626 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 3 ⟨6, 6011, 0, 0, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13627. -/
noncomputable def v13627 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 4 ⟨6, 6011, 0, 0, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13628. -/
noncomputable def v13628 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 5 ⟨6, 6011, 0, 1, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13629. -/
noncomputable def v13629 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 6 ⟨6, 6011, 0, 1, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13630. -/
noncomputable def v13630 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 7 ⟨6, 6011, 0, 1, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13631. -/
noncomputable def v13631 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 8 ⟨6, 6011, 0, 1, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13632. -/
noncomputable def v13632 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 9 ⟨6, 6011, 0, 1, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13633. -/
noncomputable def v13633 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 10 ⟨6, 6011, 0, 1, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13634. -/
noncomputable def v13634 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 11 ⟨6, 6011, 0, 1, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13635. -/
noncomputable def v13635 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 12 ⟨6, 6011, 0, 3, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13636. -/
noncomputable def v13636 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 13 ⟨6, 6011, 0, 3, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13637. -/
noncomputable def v13637 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 14 ⟨6, 6011, 0, 3, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13638. -/
noncomputable def v13638 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 15 ⟨6, 6011, 0, 3, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13639. -/
noncomputable def v13639 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 16 ⟨6, 6011, 0, 3, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13640. -/
noncomputable def v13640 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 17 ⟨6, 6011, 0, 3, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13641. -/
noncomputable def v13641 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 18 ⟨6, 6011, 0, 3, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13642. -/
noncomputable def v13642 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 19 ⟨6, 6011, 0, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13643. -/
noncomputable def v13643 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 20 ⟨6, 6011, 0, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13644. -/
noncomputable def v13644 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 21 ⟨6, 6011, 0, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13645. -/
noncomputable def v13645 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 22 ⟨6, 6011, 0, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13646. -/
noncomputable def v13646 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 23 ⟨6, 6011, 0, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13647. -/
noncomputable def v13647 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 24 ⟨6, 6011, 0, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13648. -/
noncomputable def v13648 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 25 ⟨6, 6011, 0, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13649. -/
noncomputable def v13649 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 26 ⟨6, 6011, 0, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13650. -/
noncomputable def v13650 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 27 ⟨6, 6011, 0, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13651. -/
noncomputable def v13651 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 28 ⟨6, 6011, 0, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13652. -/
noncomputable def v13652 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 29 ⟨6, 6011, 0, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13653. -/
noncomputable def v13653 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 30 ⟨6, 6011, 0, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13654. -/
noncomputable def v13654 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 31 ⟨6, 6011, 0, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13655. -/
noncomputable def v13655 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 32 ⟨6, 6011, 0, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13656. -/
noncomputable def v13656 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 33 ⟨6, 6011, 0, 12, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13657. -/
noncomputable def v13657 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 34 ⟨6, 6011, 0, 12, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13658. -/
noncomputable def v13658 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 35 ⟨6, 6011, 0, 12, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13659. -/
noncomputable def v13659 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 36 ⟨6, 6011, 0, 12, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13660. -/
noncomputable def v13660 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 37 ⟨6, 6011, 0, 12, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13661. -/
noncomputable def v13661 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 38 ⟨6, 6011, 1, 1, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13662. -/
noncomputable def v13662 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 39 ⟨6, 6011, 1, 1, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13663. -/
noncomputable def v13663 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 40 ⟨6, 6011, 1, 1, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13664. -/
noncomputable def v13664 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 41 ⟨6, 6011, 1, 1, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13665. -/
noncomputable def v13665 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 42 ⟨6, 6011, 1, 1, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13666. -/
noncomputable def v13666 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 43 ⟨6, 6011, 1, 1, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13667. -/
noncomputable def v13667 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 44 ⟨6, 6011, 1, 1, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13668. -/
noncomputable def v13668 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 45 ⟨6, 6011, 1, 3, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13669. -/
noncomputable def v13669 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 46 ⟨6, 6011, 1, 3, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13670. -/
noncomputable def v13670 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 47 ⟨6, 6011, 1, 3, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13671. -/
noncomputable def v13671 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 48 ⟨6, 6011, 1, 3, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13672. -/
noncomputable def v13672 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 49 ⟨6, 6011, 1, 3, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13673. -/
noncomputable def v13673 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 50 ⟨6, 6011, 1, 3, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13674. -/
noncomputable def v13674 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 51 ⟨6, 6011, 1, 3, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13675. -/
noncomputable def v13675 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 52 ⟨6, 6011, 1, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13676. -/
noncomputable def v13676 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 53 ⟨6, 6011, 1, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13677. -/
noncomputable def v13677 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 54 ⟨6, 6011, 1, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13678. -/
noncomputable def v13678 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 55 ⟨6, 6011, 1, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13679. -/
noncomputable def v13679 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 56 ⟨6, 6011, 1, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13680. -/
noncomputable def v13680 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 57 ⟨6, 6011, 1, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13681. -/
noncomputable def v13681 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 58 ⟨6, 6011, 1, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13682. -/
noncomputable def v13682 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 59 ⟨6, 6011, 1, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13683. -/
noncomputable def v13683 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 60 ⟨6, 6011, 1, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13684. -/
noncomputable def v13684 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 61 ⟨6, 6011, 1, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13685. -/
noncomputable def v13685 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 62 ⟨6, 6011, 1, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13686. -/
noncomputable def v13686 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 63 ⟨6, 6011, 1, 5, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13687. -/
noncomputable def v13687 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 64 ⟨6, 6011, 1, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13688. -/
noncomputable def v13688 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 65 ⟨6, 6011, 1, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13689. -/
noncomputable def v13689 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 66 ⟨6, 6011, 1, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13690. -/
noncomputable def v13690 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 67 ⟨6, 6011, 1, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13691. -/
noncomputable def v13691 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 68 ⟨6, 6011, 1, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13692. -/
noncomputable def v13692 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 69 ⟨6, 6011, 1, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13693. -/
noncomputable def v13693 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 70 ⟨6, 6011, 1, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13694. -/
noncomputable def v13694 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 71 ⟨6, 6011, 1, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13695. -/
noncomputable def v13695 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 72 ⟨6, 6011, 1, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13696. -/
noncomputable def v13696 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 73 ⟨6, 6011, 1, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13697. -/
noncomputable def v13697 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 74 ⟨6, 6011, 1, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13698. -/
noncomputable def v13698 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 75 ⟨6, 6011, 1, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13699. -/
noncomputable def v13699 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 76 ⟨6, 6011, 1, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13700. -/
noncomputable def v13700 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 77 ⟨6, 6011, 1, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13701. -/
noncomputable def v13701 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 78 ⟨6, 6011, 1, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13702. -/
noncomputable def v13702 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 79 ⟨6, 6011, 1, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13703. -/
noncomputable def v13703 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 80 ⟨6, 6011, 1, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13704. -/
noncomputable def v13704 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 81 ⟨6, 6011, 1, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13705. -/
noncomputable def v13705 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 82 ⟨6, 6011, 1, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13706. -/
noncomputable def v13706 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 83 ⟨6, 6011, 1, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13707. -/
noncomputable def v13707 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 84 ⟨6, 6011, 1, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13708. -/
noncomputable def v13708 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 85 ⟨6, 6011, 1, 10, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13709. -/
noncomputable def v13709 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 86 ⟨6, 6011, 1, 10, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13710. -/
noncomputable def v13710 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 87 ⟨6, 6011, 1, 10, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13711. -/
noncomputable def v13711 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 88 ⟨6, 6011, 1, 10, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13712. -/
noncomputable def v13712 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 89 ⟨6, 6011, 1, 10, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13713. -/
noncomputable def v13713 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 90 ⟨6, 6011, 1, 10, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13714. -/
noncomputable def v13714 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 91 ⟨6, 6011, 1, 10, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13715. -/
noncomputable def v13715 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 92 ⟨6, 6011, 1, 12, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13716. -/
noncomputable def v13716 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 93 ⟨6, 6011, 1, 12, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13717. -/
noncomputable def v13717 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 94 ⟨6, 6011, 1, 12, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13718. -/
noncomputable def v13718 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 95 ⟨6, 6011, 1, 12, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13719. -/
noncomputable def v13719 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 96 ⟨6, 6011, 1, 12, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13720. -/
noncomputable def v13720 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 97 ⟨6, 6011, 1, 12, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13721. -/
noncomputable def v13721 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 98 ⟨6, 6011, 1, 12, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13722. -/
noncomputable def v13722 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 99 ⟨6, 6011, 3, 3, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13723. -/
noncomputable def v13723 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 100 ⟨6, 6011, 3, 3, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13724. -/
noncomputable def v13724 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 101 ⟨6, 6011, 3, 3, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13725. -/
noncomputable def v13725 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 102 ⟨6, 6011, 3, 3, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13726. -/
noncomputable def v13726 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 103 ⟨6, 6011, 3, 3, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13727. -/
noncomputable def v13727 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 104 ⟨6, 6011, 3, 3, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13728. -/
noncomputable def v13728 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 105 ⟨6, 6011, 3, 3, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13729. -/
noncomputable def v13729 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 106 ⟨6, 6011, 3, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13730. -/
noncomputable def v13730 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 107 ⟨6, 6011, 3, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13731. -/
noncomputable def v13731 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 108 ⟨6, 6011, 3, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13732. -/
noncomputable def v13732 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 109 ⟨6, 6011, 3, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13733. -/
noncomputable def v13733 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 110 ⟨6, 6011, 3, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13734. -/
noncomputable def v13734 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 111 ⟨6, 6011, 3, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13735. -/
noncomputable def v13735 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 112 ⟨6, 6011, 3, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13736. -/
noncomputable def v13736 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 113 ⟨6, 6011, 3, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13737. -/
noncomputable def v13737 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 114 ⟨6, 6011, 3, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13738. -/
noncomputable def v13738 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 115 ⟨6, 6011, 3, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13739. -/
noncomputable def v13739 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 116 ⟨6, 6011, 3, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13740. -/
noncomputable def v13740 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 117 ⟨6, 6011, 3, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13741. -/
noncomputable def v13741 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 118 ⟨6, 6011, 3, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13742. -/
noncomputable def v13742 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 119 ⟨6, 6011, 3, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13743. -/
noncomputable def v13743 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 120 ⟨6, 6011, 3, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13744. -/
noncomputable def v13744 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 121 ⟨6, 6011, 3, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13745. -/
noncomputable def v13745 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 122 ⟨6, 6011, 3, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13746. -/
noncomputable def v13746 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 123 ⟨6, 6011, 3, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13747. -/
noncomputable def v13747 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 124 ⟨6, 6011, 3, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13748. -/
noncomputable def v13748 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 125 ⟨6, 6011, 3, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13749. -/
noncomputable def v13749 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 126 ⟨6, 6011, 3, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13750. -/
noncomputable def v13750 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 127 ⟨6, 6011, 3, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13751. -/
noncomputable def v13751 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 128 ⟨6, 6011, 3, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13752. -/
noncomputable def v13752 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 129 ⟨6, 6011, 3, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13753. -/
noncomputable def v13753 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 130 ⟨6, 6011, 3, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13754. -/
noncomputable def v13754 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 131 ⟨6, 6011, 3, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13755. -/
noncomputable def v13755 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 132 ⟨6, 6011, 3, 10, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13756. -/
noncomputable def v13756 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 133 ⟨6, 6011, 3, 10, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13757. -/
noncomputable def v13757 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 134 ⟨6, 6011, 3, 10, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13758. -/
noncomputable def v13758 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 135 ⟨6, 6011, 3, 10, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13759. -/
noncomputable def v13759 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 136 ⟨6, 6011, 3, 10, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13760. -/
noncomputable def v13760 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 137 ⟨6, 6011, 3, 10, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13761. -/
noncomputable def v13761 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 138 ⟨6, 6011, 3, 10, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13762. -/
noncomputable def v13762 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 139 ⟨6, 6011, 3, 12, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13763. -/
noncomputable def v13763 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 140 ⟨6, 6011, 3, 12, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13764. -/
noncomputable def v13764 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 141 ⟨6, 6011, 3, 12, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13765. -/
noncomputable def v13765 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 142 ⟨6, 6011, 3, 12, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13766. -/
noncomputable def v13766 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 143 ⟨6, 6011, 3, 12, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13767. -/
noncomputable def v13767 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 144 ⟨6, 6011, 3, 12, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13768. -/
noncomputable def v13768 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 145 ⟨6, 6011, 3, 12, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13769. -/
noncomputable def v13769 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 146 ⟨6, 6011, 4, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13770. -/
noncomputable def v13770 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 147 ⟨6, 6011, 4, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13771. -/
noncomputable def v13771 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 148 ⟨6, 6011, 4, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13772. -/
noncomputable def v13772 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 149 ⟨6, 6011, 4, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13773. -/
noncomputable def v13773 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 150 ⟨6, 6011, 4, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13774. -/
noncomputable def v13774 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 151 ⟨6, 6011, 4, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13775. -/
noncomputable def v13775 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 152 ⟨6, 6011, 4, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13776. -/
noncomputable def v13776 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 153 ⟨6, 6011, 4, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13777. -/
noncomputable def v13777 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 154 ⟨6, 6011, 4, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13778. -/
noncomputable def v13778 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 155 ⟨6, 6011, 4, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13779. -/
noncomputable def v13779 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 156 ⟨6, 6011, 4, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13780. -/
noncomputable def v13780 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 157 ⟨6, 6011, 4, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13781. -/
noncomputable def v13781 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 158 ⟨6, 6011, 4, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13782. -/
noncomputable def v13782 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 159 ⟨6, 6011, 4, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13783. -/
noncomputable def v13783 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 160 ⟨6, 6011, 4, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13784. -/
noncomputable def v13784 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 161 ⟨6, 6011, 4, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13785. -/
noncomputable def v13785 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 162 ⟨6, 6011, 4, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13786. -/
noncomputable def v13786 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 163 ⟨6, 6011, 4, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13787. -/
noncomputable def v13787 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 164 ⟨6, 6011, 4, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13788. -/
noncomputable def v13788 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 165 ⟨6, 6011, 4, 10, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13789. -/
noncomputable def v13789 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 166 ⟨6, 6011, 4, 10, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13790. -/
noncomputable def v13790 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 167 ⟨6, 6011, 4, 10, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13791. -/
noncomputable def v13791 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 168 ⟨6, 6011, 4, 10, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13792. -/
noncomputable def v13792 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 169 ⟨6, 6011, 4, 10, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13793. -/
noncomputable def v13793 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 170 ⟨6, 6011, 4, 10, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13794. -/
noncomputable def v13794 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 171 ⟨6, 6011, 4, 10, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13795. -/
noncomputable def v13795 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 172 ⟨6, 6011, 4, 12, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13796. -/
noncomputable def v13796 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 173 ⟨6, 6011, 4, 12, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13797. -/
noncomputable def v13797 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 174 ⟨6, 6011, 4, 12, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13798. -/
noncomputable def v13798 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 175 ⟨6, 6011, 4, 12, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13799. -/
noncomputable def v13799 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 176 ⟨6, 6011, 4, 12, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13800. -/
noncomputable def v13800 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 177 ⟨6, 6011, 4, 12, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13801. -/
noncomputable def v13801 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 178 ⟨6, 6011, 4, 12, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13802. -/
noncomputable def v13802 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 179 ⟨6, 6011, 9, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13803. -/
noncomputable def v13803 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 180 ⟨6, 6011, 9, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13804. -/
noncomputable def v13804 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 181 ⟨6, 6011, 9, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13805. -/
noncomputable def v13805 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 182 ⟨6, 6011, 9, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13806. -/
noncomputable def v13806 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 183 ⟨6, 6011, 9, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13807. -/
noncomputable def v13807 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 184 ⟨6, 6011, 9, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13808. -/
noncomputable def v13808 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 185 ⟨6, 6011, 9, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13809. -/
noncomputable def v13809 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 186 ⟨6, 6011, 9, 10, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13810. -/
noncomputable def v13810 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 187 ⟨6, 6011, 9, 10, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13811. -/
noncomputable def v13811 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 188 ⟨6, 6011, 9, 10, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13812. -/
noncomputable def v13812 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 189 ⟨6, 6011, 9, 10, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13813. -/
noncomputable def v13813 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 190 ⟨6, 6011, 9, 10, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13814. -/
noncomputable def v13814 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 191 ⟨6, 6011, 9, 12, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13815. -/
noncomputable def v13815 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 192 ⟨6, 6011, 9, 12, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13816. -/
noncomputable def v13816 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 193 ⟨6, 6011, 9, 12, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13817. -/
noncomputable def v13817 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 194 ⟨6, 6011, 9, 12, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13818. -/
noncomputable def v13818 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 195 ⟨6, 6011, 9, 12, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13819. -/
noncomputable def v13819 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 196 ⟨6, 6011, 9, 12, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13820. -/
noncomputable def v13820 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 197 ⟨6, 6011, 9, 12, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13821. -/
noncomputable def v13821 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 198 ⟨6, 6011, 12, 12, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13822. -/
noncomputable def v13822 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 199 ⟨6, 6011, 12, 12, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13823. -/
noncomputable def v13823 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 200 ⟨6, 6011, 12, 12, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13824. -/
noncomputable def v13824 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 201 ⟨6, 6011, 12, 12, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13825. -/
noncomputable def v13825 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6011 group6_6011_valid 202 ⟨6, 6011, 12, 12, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The canonical keys on 6 active vertices and adjacency mask 6014. -/
noncomputable def group6Mask6014 : List PatternKey := [⟨6, 6014, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    6014, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6014, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6014, 1, 1, #[0,
    0, 0, 1, 0, 0]⟩, ⟨6, 6014, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6014, 1, 1, #[0, 1, 0, 0, 0, 0]⟩,
    ⟨6, 6014, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 1, 2,
    #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6014, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6014, 1, 2, #[0, 0, 0, 1, 0,
    0]⟩, ⟨6, 6014, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6014, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6014,
    1, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6014, 1, 3, #[0, 0, 0,
    0, 1, 0]⟩, ⟨6, 6014, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6014, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, ⟨6,
    6014, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6014, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 1, 4, #[0,
    0, 0, 0, 0, 0]⟩, ⟨6, 6014, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6014, 1, 4, #[0, 0, 0, 0, 1, 0]⟩,
    ⟨6, 6014, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6014, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6014, 1, 4,
    #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6014, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 1, 5, #[0, 0, 0, 0, 0,
    0]⟩, ⟨6, 6014, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6014, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6014,
    1, 5, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6014, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6014, 1, 5, #[0, 1, 0,
    0, 0, 0]⟩, ⟨6, 6014, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    6014, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6014, 1, 6, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6014, 1, 6, #[0,
    0, 0, 1, 0, 0]⟩, ⟨6, 6014, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6014, 1, 6, #[0, 1, 0, 0, 0, 0]⟩,
    ⟨6, 6014, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 1, 8,
    #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6014, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6014, 1, 8, #[0, 0, 0, 1, 0,
    0]⟩, ⟨6, 6014, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6014, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6014,
    1, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 1, 9, #[0, 0, 0,
    0, 0, 1]⟩, ⟨6, 6014, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6014, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6,
    6014, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6014, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6014, 1, 9, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 6014, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 1, 10, #[0, 0, 0, 0, 0, 1]
    ⟩, ⟨6, 6014, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6014, 1, 10, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6014,
    1, 10, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6014, 1, 10, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6014, 1, 10, #[1, 0,
    0, 0, 0, 0]⟩, ⟨6, 6014, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 1, 12, #[0, 0, 0, 0, 0, 1]⟩,
    ⟨6, 6014, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6014, 1, 12, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6014, 1,
    12, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6014, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6014, 1, 12, #[1, 0, 0,
    0, 0, 0]⟩, ⟨6, 6014, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, ⟨6,
    6014, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6014, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6014, 3, 3, #[0,
    1, 0, 0, 0, 0]⟩, ⟨6, 6014, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 3, 4, #[0, 0, 0, 0, 0, 0]⟩,
    ⟨6, 6014, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6014, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6014, 3, 4,
    #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6014, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6014, 3, 4, #[1, 0, 0, 0, 0,
    0]⟩, ⟨6, 6014, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6014,
    3, 5, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6014, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6014, 3, 5, #[0, 0, 1,
    0, 0, 0]⟩, ⟨6, 6014, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6014, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, ⟨6,
    6014, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6014, 3, 8, #[0,
    0, 0, 0, 1, 0]⟩, ⟨6, 6014, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6014, 3, 8, #[0, 1, 0, 0, 0, 0]⟩,
    ⟨6, 6014, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 3, 9,
    #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6014, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6014, 3, 9, #[0, 0, 0, 1, 0,
    0]⟩, ⟨6, 6014, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6014, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6014,
    3, 10, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6014, 3, 10, #[0, 0,
    0, 0, 1, 0]⟩, ⟨6, 6014, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6014, 3, 10, #[0, 0, 1, 0, 0, 0]⟩,
    ⟨6, 6014, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6014, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 4,
    4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6014, 4, 4, #[0, 0, 0, 0,
    1, 0]⟩, ⟨6, 6014, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6014, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6,
    6014, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 4, 5, #[0,
    0, 0, 0, 0, 1]⟩, ⟨6, 6014, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6014, 4, 5, #[0, 0, 0, 1, 0, 0]⟩,
    ⟨6, 6014, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6014, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6014, 4, 5,
    #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 4, 8, #[0, 0, 0, 0, 0,
    1]⟩, ⟨6, 6014, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6014, 4, 8, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6014,
    4, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6014, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 4, 9, #[0, 0, 0,
    0, 0, 0]⟩, ⟨6, 6014, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6014, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6,
    6014, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6014, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6014, 4, 9, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 6014, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 4, 10, #[0, 0, 0, 0, 0, 1]
    ⟩, ⟨6, 6014, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6014, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6014,
    4, 10, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6014, 4, 10, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6014, 4, 10, #[1, 0,
    0, 0, 0, 0]⟩, ⟨6, 6014, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, ⟨
    6, 6014, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6014, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6014, 5, 5,
    #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6014, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6014, 5, 5, #[1, 0, 0, 0, 0,
    0]⟩, ⟨6, 6014, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6014,
    5, 6, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6014, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6014, 5, 6, #[0, 1, 0,
    0, 0, 0]⟩, ⟨6, 6014, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    6014, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6014, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6014, 5, 8, #[0,
    0, 0, 1, 0, 0]⟩, ⟨6, 6014, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6014, 5, 8, #[0, 1, 0, 0, 0, 0]⟩,
    ⟨6, 6014, 5, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 5, 9,
    #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6014, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6014, 5, 9, #[0, 0, 0, 1, 0,
    0]⟩, ⟨6, 6014, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6014, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6014,
    5, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 5, 10, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 5, 10, #[0, 0,
    0, 0, 0, 1]⟩, ⟨6, 6014, 5, 10, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6014, 5, 10, #[0, 0, 0, 1, 0, 0]⟩,
    ⟨6, 6014, 5, 10, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6014, 5, 10, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6014, 5,
    10, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 5, 12, #[0, 0, 0,
    0, 0, 1]⟩, ⟨6, 6014, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6014, 5, 12, #[0, 0, 0, 1, 0, 0]⟩, ⟨6,
    6014, 5, 12, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6014, 5, 12, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6014, 5, 12,
    #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 8, 8, #[0, 0, 0, 0, 0,
    1]⟩, ⟨6, 6014, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6014, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6014,
    8, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6014, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 8, 9, #[0, 0, 0,
    0, 0, 0]⟩, ⟨6, 6014, 8, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6014, 8, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6,
    6014, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6014, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6014, 8, 9, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 6014, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 8, 10, #[0, 0, 0, 0, 0, 1]
    ⟩, ⟨6, 6014, 8, 10, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6014, 8, 10, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6014,
    8, 10, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6014, 8, 10, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6014, 8, 10, #[1, 0,
    0, 0, 0, 0]⟩, ⟨6, 6014, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨
    6, 6014, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6014, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6014, 9, 9,
    #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6014, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 9, 10, #[0, 0, 0, 0,
    0, 0]⟩, ⟨6, 6014, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6014, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, ⟨6,
    6014, 9, 10, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6014, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6014, 9, 10,
    #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6014, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 10, 10, #[0, 0, 0, 0,
    0, 0]⟩, ⟨6, 6014, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6014, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, ⟨6,
    6014, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6014, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6014, 10,
    10, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6014, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 10, 12, #[0, 0,
    0, 0, 0, 0]⟩, ⟨6, 6014, 10, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6014, 10, 12, #[0, 0, 0, 0, 1, 0]
    ⟩, ⟨6, 6014, 10, 12, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6014, 10, 12, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6014,
    10, 12, #[1, 0, 0, 0, 0, 0]⟩]
theorem group6_6014_valid : ∀ k ∈ group6Mask6014, ∃ K, serialize K = k :=
  sharedTargetsWithActionsOK_sound (6014 : ActiveMask 4) (ReplayMin.Minimum6.minimum _ (by
    decide +kernel)) ReplayCompact.Counts6.actions137 ReplayCompact.Counts6.actionsOK137 _ (by
    decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 13826. -/
noncomputable def v13826 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 0 ⟨6, 6014, 1, 1, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13827. -/
noncomputable def v13827 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 1 ⟨6, 6014, 1, 1, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13828. -/
noncomputable def v13828 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 2 ⟨6, 6014, 1, 1, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13829. -/
noncomputable def v13829 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 3 ⟨6, 6014, 1, 1, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13830. -/
noncomputable def v13830 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 4 ⟨6, 6014, 1, 1, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13831. -/
noncomputable def v13831 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 5 ⟨6, 6014, 1, 1, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13832. -/
noncomputable def v13832 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 6 ⟨6, 6014, 1, 1, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13833. -/
noncomputable def v13833 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 7 ⟨6, 6014, 1, 2, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13834. -/
noncomputable def v13834 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 8 ⟨6, 6014, 1, 2, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13835. -/
noncomputable def v13835 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 9 ⟨6, 6014, 1, 2, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13836. -/
noncomputable def v13836 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 10 ⟨6, 6014, 1, 2, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13837. -/
noncomputable def v13837 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 11 ⟨6, 6014, 1, 2, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13838. -/
noncomputable def v13838 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 12 ⟨6, 6014, 1, 2, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13839. -/
noncomputable def v13839 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 13 ⟨6, 6014, 1, 3, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13840. -/
noncomputable def v13840 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 14 ⟨6, 6014, 1, 3, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13841. -/
noncomputable def v13841 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 15 ⟨6, 6014, 1, 3, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13842. -/
noncomputable def v13842 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 16 ⟨6, 6014, 1, 3, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13843. -/
noncomputable def v13843 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 17 ⟨6, 6014, 1, 3, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13844. -/
noncomputable def v13844 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 18 ⟨6, 6014, 1, 3, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13845. -/
noncomputable def v13845 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 19 ⟨6, 6014, 1, 3, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13846. -/
noncomputable def v13846 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 20 ⟨6, 6014, 1, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13847. -/
noncomputable def v13847 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 21 ⟨6, 6014, 1, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13848. -/
noncomputable def v13848 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 22 ⟨6, 6014, 1, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13849. -/
noncomputable def v13849 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 23 ⟨6, 6014, 1, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13850. -/
noncomputable def v13850 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 24 ⟨6, 6014, 1, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13851. -/
noncomputable def v13851 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 25 ⟨6, 6014, 1, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13852. -/
noncomputable def v13852 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 26 ⟨6, 6014, 1, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13853. -/
noncomputable def v13853 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 27 ⟨6, 6014, 1, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13854. -/
noncomputable def v13854 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 28 ⟨6, 6014, 1, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13855. -/
noncomputable def v13855 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 29 ⟨6, 6014, 1, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13856. -/
noncomputable def v13856 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 30 ⟨6, 6014, 1, 5, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13857. -/
noncomputable def v13857 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 31 ⟨6, 6014, 1, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13858. -/
noncomputable def v13858 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 32 ⟨6, 6014, 1, 5, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13859. -/
noncomputable def v13859 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 33 ⟨6, 6014, 1, 5, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13860. -/
noncomputable def v13860 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 34 ⟨6, 6014, 1, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13861. -/
noncomputable def v13861 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 35 ⟨6, 6014, 1, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13862. -/
noncomputable def v13862 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 36 ⟨6, 6014, 1, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13863. -/
noncomputable def v13863 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 37 ⟨6, 6014, 1, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13864. -/
noncomputable def v13864 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 38 ⟨6, 6014, 1, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13865. -/
noncomputable def v13865 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 39 ⟨6, 6014, 1, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13866. -/
noncomputable def v13866 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 40 ⟨6, 6014, 1, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13867. -/
noncomputable def v13867 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 41 ⟨6, 6014, 1, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13868. -/
noncomputable def v13868 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 42 ⟨6, 6014, 1, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13869. -/
noncomputable def v13869 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 43 ⟨6, 6014, 1, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13870. -/
noncomputable def v13870 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 44 ⟨6, 6014, 1, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13871. -/
noncomputable def v13871 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 45 ⟨6, 6014, 1, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13872. -/
noncomputable def v13872 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 46 ⟨6, 6014, 1, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13873. -/
noncomputable def v13873 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 47 ⟨6, 6014, 1, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13874. -/
noncomputable def v13874 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 48 ⟨6, 6014, 1, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13875. -/
noncomputable def v13875 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 49 ⟨6, 6014, 1, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13876. -/
noncomputable def v13876 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 50 ⟨6, 6014, 1, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13877. -/
noncomputable def v13877 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 51 ⟨6, 6014, 1, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13878. -/
noncomputable def v13878 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 52 ⟨6, 6014, 1, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13879. -/
noncomputable def v13879 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 53 ⟨6, 6014, 1, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13880. -/
noncomputable def v13880 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 54 ⟨6, 6014, 1, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13881. -/
noncomputable def v13881 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 55 ⟨6, 6014, 1, 10, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13882. -/
noncomputable def v13882 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 56 ⟨6, 6014, 1, 10, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13883. -/
noncomputable def v13883 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 57 ⟨6, 6014, 1, 10, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13884. -/
noncomputable def v13884 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 58 ⟨6, 6014, 1, 10, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13885. -/
noncomputable def v13885 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 59 ⟨6, 6014, 1, 10, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13886. -/
noncomputable def v13886 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 60 ⟨6, 6014, 1, 10, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13887. -/
noncomputable def v13887 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 61 ⟨6, 6014, 1, 10, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13888. -/
noncomputable def v13888 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 62 ⟨6, 6014, 1, 12, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13889. -/
noncomputable def v13889 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 63 ⟨6, 6014, 1, 12, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13890. -/
noncomputable def v13890 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 64 ⟨6, 6014, 1, 12, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13891. -/
noncomputable def v13891 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 65 ⟨6, 6014, 1, 12, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13892. -/
noncomputable def v13892 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 66 ⟨6, 6014, 1, 12, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13893. -/
noncomputable def v13893 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 67 ⟨6, 6014, 1, 12, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13894. -/
noncomputable def v13894 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 68 ⟨6, 6014, 1, 12, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13895. -/
noncomputable def v13895 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 69 ⟨6, 6014, 3, 3, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13896. -/
noncomputable def v13896 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 70 ⟨6, 6014, 3, 3, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13897. -/
noncomputable def v13897 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 71 ⟨6, 6014, 3, 3, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13898. -/
noncomputable def v13898 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 72 ⟨6, 6014, 3, 3, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13899. -/
noncomputable def v13899 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 73 ⟨6, 6014, 3, 3, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13900. -/
noncomputable def v13900 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 74 ⟨6, 6014, 3, 3, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13901. -/
noncomputable def v13901 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 75 ⟨6, 6014, 3, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13902. -/
noncomputable def v13902 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 76 ⟨6, 6014, 3, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13903. -/
noncomputable def v13903 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 77 ⟨6, 6014, 3, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13904. -/
noncomputable def v13904 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 78 ⟨6, 6014, 3, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13905. -/
noncomputable def v13905 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 79 ⟨6, 6014, 3, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13906. -/
noncomputable def v13906 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 80 ⟨6, 6014, 3, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13907. -/
noncomputable def v13907 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 81 ⟨6, 6014, 3, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13908. -/
noncomputable def v13908 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 82 ⟨6, 6014, 3, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13909. -/
noncomputable def v13909 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 83 ⟨6, 6014, 3, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13910. -/
noncomputable def v13910 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 84 ⟨6, 6014, 3, 5, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13911. -/
noncomputable def v13911 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 85 ⟨6, 6014, 3, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13912. -/
noncomputable def v13912 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 86 ⟨6, 6014, 3, 5, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13913. -/
noncomputable def v13913 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 87 ⟨6, 6014, 3, 5, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13914. -/
noncomputable def v13914 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 88 ⟨6, 6014, 3, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13915. -/
noncomputable def v13915 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 89 ⟨6, 6014, 3, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13916. -/
noncomputable def v13916 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 90 ⟨6, 6014, 3, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13917. -/
noncomputable def v13917 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 91 ⟨6, 6014, 3, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13918. -/
noncomputable def v13918 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 92 ⟨6, 6014, 3, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13919. -/
noncomputable def v13919 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 93 ⟨6, 6014, 3, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13920. -/
noncomputable def v13920 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 94 ⟨6, 6014, 3, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13921. -/
noncomputable def v13921 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 95 ⟨6, 6014, 3, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13922. -/
noncomputable def v13922 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 96 ⟨6, 6014, 3, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13923. -/
noncomputable def v13923 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 97 ⟨6, 6014, 3, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13924. -/
noncomputable def v13924 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 98 ⟨6, 6014, 3, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13925. -/
noncomputable def v13925 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 99 ⟨6, 6014, 3, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13926. -/
noncomputable def v13926 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 100 ⟨6, 6014, 3, 10, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13927. -/
noncomputable def v13927 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 101 ⟨6, 6014, 3, 10, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13928. -/
noncomputable def v13928 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 102 ⟨6, 6014, 3, 10, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13929. -/
noncomputable def v13929 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 103 ⟨6, 6014, 3, 10, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13930. -/
noncomputable def v13930 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 104 ⟨6, 6014, 3, 10, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13931. -/
noncomputable def v13931 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 105 ⟨6, 6014, 3, 10, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13932. -/
noncomputable def v13932 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 106 ⟨6, 6014, 3, 10, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13933. -/
noncomputable def v13933 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 107 ⟨6, 6014, 4, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13934. -/
noncomputable def v13934 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 108 ⟨6, 6014, 4, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13935. -/
noncomputable def v13935 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 109 ⟨6, 6014, 4, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13936. -/
noncomputable def v13936 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 110 ⟨6, 6014, 4, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13937. -/
noncomputable def v13937 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 111 ⟨6, 6014, 4, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13938. -/
noncomputable def v13938 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 112 ⟨6, 6014, 4, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13939. -/
noncomputable def v13939 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 113 ⟨6, 6014, 4, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13940. -/
noncomputable def v13940 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 114 ⟨6, 6014, 4, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13941. -/
noncomputable def v13941 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 115 ⟨6, 6014, 4, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13942. -/
noncomputable def v13942 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 116 ⟨6, 6014, 4, 5, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13943. -/
noncomputable def v13943 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 117 ⟨6, 6014, 4, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13944. -/
noncomputable def v13944 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 118 ⟨6, 6014, 4, 5, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13945. -/
noncomputable def v13945 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 119 ⟨6, 6014, 4, 5, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13946. -/
noncomputable def v13946 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 120 ⟨6, 6014, 4, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13947. -/
noncomputable def v13947 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 121 ⟨6, 6014, 4, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13948. -/
noncomputable def v13948 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 122 ⟨6, 6014, 4, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13949. -/
noncomputable def v13949 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 123 ⟨6, 6014, 4, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13950. -/
noncomputable def v13950 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 124 ⟨6, 6014, 4, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13951. -/
noncomputable def v13951 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 125 ⟨6, 6014, 4, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13952. -/
noncomputable def v13952 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 126 ⟨6, 6014, 4, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13953. -/
noncomputable def v13953 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 127 ⟨6, 6014, 4, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13954. -/
noncomputable def v13954 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 128 ⟨6, 6014, 4, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13955. -/
noncomputable def v13955 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 129 ⟨6, 6014, 4, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13956. -/
noncomputable def v13956 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 130 ⟨6, 6014, 4, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13957. -/
noncomputable def v13957 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 131 ⟨6, 6014, 4, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13958. -/
noncomputable def v13958 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 132 ⟨6, 6014, 4, 10, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13959. -/
noncomputable def v13959 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 133 ⟨6, 6014, 4, 10, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13960. -/
noncomputable def v13960 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 134 ⟨6, 6014, 4, 10, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13961. -/
noncomputable def v13961 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 135 ⟨6, 6014, 4, 10, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13962. -/
noncomputable def v13962 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 136 ⟨6, 6014, 4, 10, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13963. -/
noncomputable def v13963 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 137 ⟨6, 6014, 4, 10, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13964. -/
noncomputable def v13964 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 138 ⟨6, 6014, 4, 10, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13965. -/
noncomputable def v13965 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 139 ⟨6, 6014, 5, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13966. -/
noncomputable def v13966 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 140 ⟨6, 6014, 5, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13967. -/
noncomputable def v13967 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 141 ⟨6, 6014, 5, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13968. -/
noncomputable def v13968 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 142 ⟨6, 6014, 5, 5, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13969. -/
noncomputable def v13969 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 143 ⟨6, 6014, 5, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13970. -/
noncomputable def v13970 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 144 ⟨6, 6014, 5, 5, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13971. -/
noncomputable def v13971 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 145 ⟨6, 6014, 5, 5, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13972. -/
noncomputable def v13972 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 146 ⟨6, 6014, 5, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13973. -/
noncomputable def v13973 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 147 ⟨6, 6014, 5, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13974. -/
noncomputable def v13974 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 148 ⟨6, 6014, 5, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13975. -/
noncomputable def v13975 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 149 ⟨6, 6014, 5, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13976. -/
noncomputable def v13976 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 150 ⟨6, 6014, 5, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13977. -/
noncomputable def v13977 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 151 ⟨6, 6014, 5, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13978. -/
noncomputable def v13978 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 152 ⟨6, 6014, 5, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13979. -/
noncomputable def v13979 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 153 ⟨6, 6014, 5, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13980. -/
noncomputable def v13980 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 154 ⟨6, 6014, 5, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13981. -/
noncomputable def v13981 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 155 ⟨6, 6014, 5, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13982. -/
noncomputable def v13982 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 156 ⟨6, 6014, 5, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13983. -/
noncomputable def v13983 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 157 ⟨6, 6014, 5, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13984. -/
noncomputable def v13984 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 158 ⟨6, 6014, 5, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13985. -/
noncomputable def v13985 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 159 ⟨6, 6014, 5, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13986. -/
noncomputable def v13986 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 160 ⟨6, 6014, 5, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13987. -/
noncomputable def v13987 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 161 ⟨6, 6014, 5, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13988. -/
noncomputable def v13988 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 162 ⟨6, 6014, 5, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13989. -/
noncomputable def v13989 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 163 ⟨6, 6014, 5, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13990. -/
noncomputable def v13990 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 164 ⟨6, 6014, 5, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13991. -/
noncomputable def v13991 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 165 ⟨6, 6014, 5, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13992. -/
noncomputable def v13992 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 166 ⟨6, 6014, 5, 10, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13993. -/
noncomputable def v13993 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 167 ⟨6, 6014, 5, 10, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13994. -/
noncomputable def v13994 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 168 ⟨6, 6014, 5, 10, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13995. -/
noncomputable def v13995 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 169 ⟨6, 6014, 5, 10, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13996. -/
noncomputable def v13996 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 170 ⟨6, 6014, 5, 10, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13997. -/
noncomputable def v13997 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 171 ⟨6, 6014, 5, 10, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13998. -/
noncomputable def v13998 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 172 ⟨6, 6014, 5, 10, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 13999. -/
noncomputable def v13999 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 173 ⟨6, 6014, 5, 12, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14000. -/
noncomputable def v14000 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 174 ⟨6, 6014, 5, 12, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14001. -/
noncomputable def v14001 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 175 ⟨6, 6014, 5, 12, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14002. -/
noncomputable def v14002 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 176 ⟨6, 6014, 5, 12, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14003. -/
noncomputable def v14003 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 177 ⟨6, 6014, 5, 12, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14004. -/
noncomputable def v14004 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 178 ⟨6, 6014, 5, 12, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14005. -/
noncomputable def v14005 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 179 ⟨6, 6014, 5, 12, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14006. -/
noncomputable def v14006 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 180 ⟨6, 6014, 8, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14007. -/
noncomputable def v14007 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 181 ⟨6, 6014, 8, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14008. -/
noncomputable def v14008 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 182 ⟨6, 6014, 8, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14009. -/
noncomputable def v14009 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 183 ⟨6, 6014, 8, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14010. -/
noncomputable def v14010 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 184 ⟨6, 6014, 8, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14011. -/
noncomputable def v14011 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 185 ⟨6, 6014, 8, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14012. -/
noncomputable def v14012 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 186 ⟨6, 6014, 8, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14013. -/
noncomputable def v14013 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 187 ⟨6, 6014, 8, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14014. -/
noncomputable def v14014 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 188 ⟨6, 6014, 8, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14015. -/
noncomputable def v14015 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 189 ⟨6, 6014, 8, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14016. -/
noncomputable def v14016 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 190 ⟨6, 6014, 8, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14017. -/
noncomputable def v14017 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 191 ⟨6, 6014, 8, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14018. -/
noncomputable def v14018 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 192 ⟨6, 6014, 8, 10, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14019. -/
noncomputable def v14019 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 193 ⟨6, 6014, 8, 10, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14020. -/
noncomputable def v14020 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 194 ⟨6, 6014, 8, 10, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14021. -/
noncomputable def v14021 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 195 ⟨6, 6014, 8, 10, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14022. -/
noncomputable def v14022 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 196 ⟨6, 6014, 8, 10, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14023. -/
noncomputable def v14023 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 197 ⟨6, 6014, 8, 10, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14024. -/
noncomputable def v14024 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 198 ⟨6, 6014, 8, 10, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14025. -/
noncomputable def v14025 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 199 ⟨6, 6014, 9, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14026. -/
noncomputable def v14026 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 200 ⟨6, 6014, 9, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14027. -/
noncomputable def v14027 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 201 ⟨6, 6014, 9, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14028. -/
noncomputable def v14028 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 202 ⟨6, 6014, 9, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14029. -/
noncomputable def v14029 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 203 ⟨6, 6014, 9, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14030. -/
noncomputable def v14030 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 204 ⟨6, 6014, 9, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14031. -/
noncomputable def v14031 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 205 ⟨6, 6014, 9, 10, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14032. -/
noncomputable def v14032 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 206 ⟨6, 6014, 9, 10, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14033. -/
noncomputable def v14033 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 207 ⟨6, 6014, 9, 10, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14034. -/
noncomputable def v14034 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 208 ⟨6, 6014, 9, 10, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14035. -/
noncomputable def v14035 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 209 ⟨6, 6014, 9, 10, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14036. -/
noncomputable def v14036 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 210 ⟨6, 6014, 9, 10, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14037. -/
noncomputable def v14037 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 211 ⟨6, 6014, 9, 10, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14038. -/
noncomputable def v14038 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 212 ⟨6, 6014, 10, 10, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14039. -/
noncomputable def v14039 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 213 ⟨6, 6014, 10, 10, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14040. -/
noncomputable def v14040 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 214 ⟨6, 6014, 10, 10, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14041. -/
noncomputable def v14041 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 215 ⟨6, 6014, 10, 10, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14042. -/
noncomputable def v14042 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 216 ⟨6, 6014, 10, 10, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14043. -/
noncomputable def v14043 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 217 ⟨6, 6014, 10, 10, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14044. -/
noncomputable def v14044 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 218 ⟨6, 6014, 10, 10, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14045. -/
noncomputable def v14045 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 219 ⟨6, 6014, 10, 12, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14046. -/
noncomputable def v14046 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 220 ⟨6, 6014, 10, 12, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14047. -/
noncomputable def v14047 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 221 ⟨6, 6014, 10, 12, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14048. -/
noncomputable def v14048 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 222 ⟨6, 6014, 10, 12, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14049. -/
noncomputable def v14049 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 223 ⟨6, 6014, 10, 12, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14050. -/
noncomputable def v14050 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6014 group6_6014_valid 224 ⟨6, 6014, 10, 12, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
end EN.Certificate.SharedKeys
