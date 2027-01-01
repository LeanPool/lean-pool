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
/-- The canonical keys on 6 active vertices and adjacency mask 2047. -/
noncomputable def group6Mask2047 : List PatternKey := [⟨6, 2047, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    2047, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 2047, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 2047, 0, 0, #[0,
    0, 1, 0, 0, 0]⟩, ⟨6, 2047, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2047, 0, 1, #[0, 0, 0, 0, 0, 0]⟩,
    ⟨6, 2047, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 2047, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 2047, 0, 1,
    #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 2047, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2047, 0, 1, #[1, 0, 0, 0, 0,
    0]⟩, ⟨6, 2047, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2047, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 2047,
    0, 2, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 2047, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 2047, 0, 2, #[0, 0, 1,
    0, 0, 0]⟩, ⟨6, 2047, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2047, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6,
    2047, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2047, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 2047, 0, 4, #[0,
    0, 0, 0, 1, 0]⟩, ⟨6, 2047, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 2047, 0, 4, #[0, 1, 0, 0, 0, 0]⟩,
    ⟨6, 2047, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 2047, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2047, 0, 9,
    #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 2047, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 2047, 0, 9, #[0, 0, 0, 1, 0,
    0]⟩, ⟨6, 2047, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 2047, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2047,
    1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2047, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 2047, 1, 1, #[0, 0, 0,
    0, 1, 0]⟩, ⟨6, 2047, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 2047, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, ⟨6,
    2047, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 2047, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2047, 1, 2, #[0,
    0, 0, 0, 0, 1]⟩, ⟨6, 2047, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 2047, 1, 2, #[0, 0, 0, 1, 0, 0]⟩,
    ⟨6, 2047, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 2047, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2047, 1, 2,
    #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 2047, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2047, 1, 4, #[0, 0, 0, 0, 0,
    1]⟩, ⟨6, 2047, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 2047, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 2047,
    1, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2047, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 2047, 1, 5, #[0, 0, 0,
    0, 0, 0]⟩, ⟨6, 2047, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 2047, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, ⟨6,
    2047, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 2047, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2047, 1, 6, #[0,
    0, 0, 0, 0, 0]⟩, ⟨6, 2047, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 2047, 1, 6, #[0, 0, 0, 0, 1, 0]⟩,
    ⟨6, 2047, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 2047, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 2047, 1, 6,
    #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2047, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 2047, 1, 8, #[0, 0, 0, 0, 0,
    0]⟩, ⟨6, 2047, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 2047, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 2047,
    1, 8, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 2047, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2047, 1, 8, #[1, 0, 0,
    0, 0, 0]⟩, ⟨6, 2047, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2047, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6,
    2047, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 2047, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 2047, 1, 9, #[0,
    0, 1, 0, 0, 0]⟩, ⟨6, 2047, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2047, 1, 9, #[1, 0, 0, 0, 0, 0]⟩,
    ⟨6, 2047, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2047, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 2047, 2, 2,
    #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 2047, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 2047, 2, 2, #[0, 0, 1, 0, 0,
    0]⟩, ⟨6, 2047, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2047, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 2047,
    2, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2047, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 2047, 2, 3, #[0, 0, 0,
    0, 1, 0]⟩, ⟨6, 2047, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 2047, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, ⟨6,
    2047, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 2047, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2047, 2, 4, #[0,
    0, 0, 0, 0, 1]⟩, ⟨6, 2047, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 2047, 2, 4, #[0, 0, 0, 1, 0, 0]⟩,
    ⟨6, 2047, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 2047, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2047, 2, 4,
    #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 2047, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2047, 2, 6, #[0, 0, 0, 0, 0,
    1]⟩, ⟨6, 2047, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 2047, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 2047,
    2, 6, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 2047, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2047, 2, 7, #[0, 0, 0,
    0, 0, 0]⟩, ⟨6, 2047, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 2047, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, ⟨6,
    2047, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 2047, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2047, 2, 8, #[0,
    0, 0, 0, 0, 0]⟩, ⟨6, 2047, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 2047, 2, 8, #[0, 0, 0, 0, 1, 0]⟩,
    ⟨6, 2047, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 2047, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 2047, 2, 8,
    #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2047, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 2047, 2, 9, #[0, 0, 0, 0, 0,
    0]⟩, ⟨6, 2047, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 2047, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 2047,
    2, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 2047, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 2047, 2, 9, #[0, 1, 0,
    0, 0, 0]⟩, ⟨6, 2047, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 2047, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    2047, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 2047, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 2047, 2, 10,
    #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 2047, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 2047, 2, 10, #[0, 1, 0, 0,
    0, 0]⟩, ⟨6, 2047, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 2047, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    2047, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 2047, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 2047, 4, 4, #[0,
    0, 1, 0, 0, 0]⟩, ⟨6, 2047, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2047, 4, 4, #[1, 0, 0, 0, 0, 0]⟩,
    ⟨6, 2047, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2047, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 2047, 4, 8,
    #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 2047, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 2047, 4, 8, #[0, 1, 0, 0, 0,
    0]⟩, ⟨6, 2047, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2047, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 2047,
    4, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 2047, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 2047, 4, 9, #[0, 0, 1,
    0, 0, 0]⟩, ⟨6, 2047, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2047, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6,
    2047, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2047, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 2047, 9, 9, #[0,
    0, 0, 0, 1, 0]⟩, ⟨6, 2047, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 2047, 9, 9, #[0, 0, 1, 0, 0, 0]⟩,
    ⟨6, 2047, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2047, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2047, 9,
    10, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 2047, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 2047, 9, 10, #[0, 0, 1,
    0, 0, 0]⟩, ⟨6, 2047, 9, 10, #[0, 1, 0, 0, 0, 0]⟩]
theorem group6_2047_valid : ∀ k ∈ group6Mask2047, ∃ K, serialize K = k :=
  sharedTargetsWithActionsOK_sound (2047 : ActiveMask 4) (ReplayMin.Minimum6.minimum _ (by
    decide +kernel)) ReplayCompact.Counts6.actions113 ReplayCompact.Counts6.actionsOK113 _ (by
    decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 11606. -/
noncomputable def v11606 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 0 ⟨6, 2047, 0, 0, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11607. -/
noncomputable def v11607 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 1 ⟨6, 2047, 0, 0, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11608. -/
noncomputable def v11608 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 2 ⟨6, 2047, 0, 0, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11609. -/
noncomputable def v11609 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 3 ⟨6, 2047, 0, 0, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11610. -/
noncomputable def v11610 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 4 ⟨6, 2047, 0, 0, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11611. -/
noncomputable def v11611 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 5 ⟨6, 2047, 0, 1, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11612. -/
noncomputable def v11612 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 6 ⟨6, 2047, 0, 1, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11613. -/
noncomputable def v11613 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 7 ⟨6, 2047, 0, 1, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11614. -/
noncomputable def v11614 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 8 ⟨6, 2047, 0, 1, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11615. -/
noncomputable def v11615 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 9 ⟨6, 2047, 0, 1, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11616. -/
noncomputable def v11616 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 10 ⟨6, 2047, 0, 1, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11617. -/
noncomputable def v11617 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 11 ⟨6, 2047, 0, 2, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11618. -/
noncomputable def v11618 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 12 ⟨6, 2047, 0, 2, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11619. -/
noncomputable def v11619 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 13 ⟨6, 2047, 0, 2, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11620. -/
noncomputable def v11620 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 14 ⟨6, 2047, 0, 2, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11621. -/
noncomputable def v11621 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 15 ⟨6, 2047, 0, 2, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11622. -/
noncomputable def v11622 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 16 ⟨6, 2047, 0, 2, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11623. -/
noncomputable def v11623 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 17 ⟨6, 2047, 0, 2, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11624. -/
noncomputable def v11624 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 18 ⟨6, 2047, 0, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11625. -/
noncomputable def v11625 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 19 ⟨6, 2047, 0, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11626. -/
noncomputable def v11626 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 20 ⟨6, 2047, 0, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11627. -/
noncomputable def v11627 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 21 ⟨6, 2047, 0, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11628. -/
noncomputable def v11628 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 22 ⟨6, 2047, 0, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11629. -/
noncomputable def v11629 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 23 ⟨6, 2047, 0, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11630. -/
noncomputable def v11630 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 24 ⟨6, 2047, 0, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11631. -/
noncomputable def v11631 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 25 ⟨6, 2047, 0, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11632. -/
noncomputable def v11632 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 26 ⟨6, 2047, 0, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11633. -/
noncomputable def v11633 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 27 ⟨6, 2047, 0, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11634. -/
noncomputable def v11634 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 28 ⟨6, 2047, 0, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11635. -/
noncomputable def v11635 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 29 ⟨6, 2047, 0, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11636. -/
noncomputable def v11636 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 30 ⟨6, 2047, 1, 1, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11637. -/
noncomputable def v11637 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 31 ⟨6, 2047, 1, 1, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11638. -/
noncomputable def v11638 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 32 ⟨6, 2047, 1, 1, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11639. -/
noncomputable def v11639 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 33 ⟨6, 2047, 1, 1, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11640. -/
noncomputable def v11640 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 34 ⟨6, 2047, 1, 1, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11641. -/
noncomputable def v11641 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 35 ⟨6, 2047, 1, 1, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11642. -/
noncomputable def v11642 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 36 ⟨6, 2047, 1, 2, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11643. -/
noncomputable def v11643 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 37 ⟨6, 2047, 1, 2, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11644. -/
noncomputable def v11644 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 38 ⟨6, 2047, 1, 2, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11645. -/
noncomputable def v11645 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 39 ⟨6, 2047, 1, 2, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11646. -/
noncomputable def v11646 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 40 ⟨6, 2047, 1, 2, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11647. -/
noncomputable def v11647 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 41 ⟨6, 2047, 1, 2, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11648. -/
noncomputable def v11648 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 42 ⟨6, 2047, 1, 2, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11649. -/
noncomputable def v11649 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 43 ⟨6, 2047, 1, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11650. -/
noncomputable def v11650 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 44 ⟨6, 2047, 1, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11651. -/
noncomputable def v11651 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 45 ⟨6, 2047, 1, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11652. -/
noncomputable def v11652 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 46 ⟨6, 2047, 1, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11653. -/
noncomputable def v11653 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 47 ⟨6, 2047, 1, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11654. -/
noncomputable def v11654 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 48 ⟨6, 2047, 1, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11655. -/
noncomputable def v11655 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 49 ⟨6, 2047, 1, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11656. -/
noncomputable def v11656 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 50 ⟨6, 2047, 1, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11657. -/
noncomputable def v11657 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 51 ⟨6, 2047, 1, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11658. -/
noncomputable def v11658 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 52 ⟨6, 2047, 1, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11659. -/
noncomputable def v11659 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 53 ⟨6, 2047, 1, 5, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11660. -/
noncomputable def v11660 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 54 ⟨6, 2047, 1, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11661. -/
noncomputable def v11661 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 55 ⟨6, 2047, 1, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11662. -/
noncomputable def v11662 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 56 ⟨6, 2047, 1, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11663. -/
noncomputable def v11663 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 57 ⟨6, 2047, 1, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11664. -/
noncomputable def v11664 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 58 ⟨6, 2047, 1, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11665. -/
noncomputable def v11665 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 59 ⟨6, 2047, 1, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11666. -/
noncomputable def v11666 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 60 ⟨6, 2047, 1, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11667. -/
noncomputable def v11667 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 61 ⟨6, 2047, 1, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11668. -/
noncomputable def v11668 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 62 ⟨6, 2047, 1, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11669. -/
noncomputable def v11669 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 63 ⟨6, 2047, 1, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11670. -/
noncomputable def v11670 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 64 ⟨6, 2047, 1, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11671. -/
noncomputable def v11671 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 65 ⟨6, 2047, 1, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11672. -/
noncomputable def v11672 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 66 ⟨6, 2047, 1, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11673. -/
noncomputable def v11673 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 67 ⟨6, 2047, 1, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11674. -/
noncomputable def v11674 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 68 ⟨6, 2047, 1, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11675. -/
noncomputable def v11675 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 69 ⟨6, 2047, 1, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11676. -/
noncomputable def v11676 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 70 ⟨6, 2047, 1, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11677. -/
noncomputable def v11677 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 71 ⟨6, 2047, 1, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11678. -/
noncomputable def v11678 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 72 ⟨6, 2047, 1, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11679. -/
noncomputable def v11679 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 73 ⟨6, 2047, 1, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11680. -/
noncomputable def v11680 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 74 ⟨6, 2047, 2, 2, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11681. -/
noncomputable def v11681 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 75 ⟨6, 2047, 2, 2, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11682. -/
noncomputable def v11682 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 76 ⟨6, 2047, 2, 2, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11683. -/
noncomputable def v11683 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 77 ⟨6, 2047, 2, 2, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11684. -/
noncomputable def v11684 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 78 ⟨6, 2047, 2, 2, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11685. -/
noncomputable def v11685 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 79 ⟨6, 2047, 2, 2, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11686. -/
noncomputable def v11686 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 80 ⟨6, 2047, 2, 2, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11687. -/
noncomputable def v11687 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 81 ⟨6, 2047, 2, 3, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11688. -/
noncomputable def v11688 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 82 ⟨6, 2047, 2, 3, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11689. -/
noncomputable def v11689 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 83 ⟨6, 2047, 2, 3, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11690. -/
noncomputable def v11690 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 84 ⟨6, 2047, 2, 3, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11691. -/
noncomputable def v11691 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 85 ⟨6, 2047, 2, 3, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11692. -/
noncomputable def v11692 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 86 ⟨6, 2047, 2, 3, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11693. -/
noncomputable def v11693 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 87 ⟨6, 2047, 2, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11694. -/
noncomputable def v11694 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 88 ⟨6, 2047, 2, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11695. -/
noncomputable def v11695 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 89 ⟨6, 2047, 2, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11696. -/
noncomputable def v11696 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 90 ⟨6, 2047, 2, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11697. -/
noncomputable def v11697 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 91 ⟨6, 2047, 2, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11698. -/
noncomputable def v11698 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 92 ⟨6, 2047, 2, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11699. -/
noncomputable def v11699 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 93 ⟨6, 2047, 2, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11700. -/
noncomputable def v11700 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 94 ⟨6, 2047, 2, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11701. -/
noncomputable def v11701 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 95 ⟨6, 2047, 2, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11702. -/
noncomputable def v11702 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 96 ⟨6, 2047, 2, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11703. -/
noncomputable def v11703 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 97 ⟨6, 2047, 2, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11704. -/
noncomputable def v11704 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 98 ⟨6, 2047, 2, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11705. -/
noncomputable def v11705 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 99 ⟨6, 2047, 2, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11706. -/
noncomputable def v11706 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 100 ⟨6, 2047, 2, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11707. -/
noncomputable def v11707 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 101 ⟨6, 2047, 2, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11708. -/
noncomputable def v11708 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 102 ⟨6, 2047, 2, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11709. -/
noncomputable def v11709 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 103 ⟨6, 2047, 2, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11710. -/
noncomputable def v11710 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 104 ⟨6, 2047, 2, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11711. -/
noncomputable def v11711 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 105 ⟨6, 2047, 2, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11712. -/
noncomputable def v11712 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 106 ⟨6, 2047, 2, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11713. -/
noncomputable def v11713 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 107 ⟨6, 2047, 2, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11714. -/
noncomputable def v11714 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 108 ⟨6, 2047, 2, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11715. -/
noncomputable def v11715 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 109 ⟨6, 2047, 2, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11716. -/
noncomputable def v11716 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 110 ⟨6, 2047, 2, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11717. -/
noncomputable def v11717 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 111 ⟨6, 2047, 2, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11718. -/
noncomputable def v11718 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 112 ⟨6, 2047, 2, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11719. -/
noncomputable def v11719 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 113 ⟨6, 2047, 2, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11720. -/
noncomputable def v11720 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 114 ⟨6, 2047, 2, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11721. -/
noncomputable def v11721 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 115 ⟨6, 2047, 2, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11722. -/
noncomputable def v11722 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 116 ⟨6, 2047, 2, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11723. -/
noncomputable def v11723 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 117 ⟨6, 2047, 2, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11724. -/
noncomputable def v11724 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 118 ⟨6, 2047, 2, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11725. -/
noncomputable def v11725 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 119 ⟨6, 2047, 2, 10, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11726. -/
noncomputable def v11726 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 120 ⟨6, 2047, 2, 10, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11727. -/
noncomputable def v11727 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 121 ⟨6, 2047, 2, 10, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11728. -/
noncomputable def v11728 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 122 ⟨6, 2047, 2, 10, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11729. -/
noncomputable def v11729 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 123 ⟨6, 2047, 2, 10, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11730. -/
noncomputable def v11730 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 124 ⟨6, 2047, 2, 10, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11731. -/
noncomputable def v11731 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 125 ⟨6, 2047, 2, 10, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11732. -/
noncomputable def v11732 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 126 ⟨6, 2047, 4, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11733. -/
noncomputable def v11733 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 127 ⟨6, 2047, 4, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11734. -/
noncomputable def v11734 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 128 ⟨6, 2047, 4, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11735. -/
noncomputable def v11735 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 129 ⟨6, 2047, 4, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11736. -/
noncomputable def v11736 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 130 ⟨6, 2047, 4, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11737. -/
noncomputable def v11737 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 131 ⟨6, 2047, 4, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11738. -/
noncomputable def v11738 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 132 ⟨6, 2047, 4, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11739. -/
noncomputable def v11739 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 133 ⟨6, 2047, 4, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11740. -/
noncomputable def v11740 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 134 ⟨6, 2047, 4, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11741. -/
noncomputable def v11741 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 135 ⟨6, 2047, 4, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11742. -/
noncomputable def v11742 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 136 ⟨6, 2047, 4, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11743. -/
noncomputable def v11743 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 137 ⟨6, 2047, 4, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11744. -/
noncomputable def v11744 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 138 ⟨6, 2047, 4, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11745. -/
noncomputable def v11745 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 139 ⟨6, 2047, 4, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11746. -/
noncomputable def v11746 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 140 ⟨6, 2047, 4, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11747. -/
noncomputable def v11747 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 141 ⟨6, 2047, 4, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11748. -/
noncomputable def v11748 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 142 ⟨6, 2047, 4, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11749. -/
noncomputable def v11749 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 143 ⟨6, 2047, 4, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11750. -/
noncomputable def v11750 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 144 ⟨6, 2047, 9, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11751. -/
noncomputable def v11751 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 145 ⟨6, 2047, 9, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11752. -/
noncomputable def v11752 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 146 ⟨6, 2047, 9, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11753. -/
noncomputable def v11753 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 147 ⟨6, 2047, 9, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11754. -/
noncomputable def v11754 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 148 ⟨6, 2047, 9, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11755. -/
noncomputable def v11755 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 149 ⟨6, 2047, 9, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11756. -/
noncomputable def v11756 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 150 ⟨6, 2047, 9, 10, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11757. -/
noncomputable def v11757 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 151 ⟨6, 2047, 9, 10, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11758. -/
noncomputable def v11758 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 152 ⟨6, 2047, 9, 10, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11759. -/
noncomputable def v11759 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 153 ⟨6, 2047, 9, 10, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11760. -/
noncomputable def v11760 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2047 group6_2047_valid 154 ⟨6, 2047, 9, 10, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The canonical keys on 6 active vertices and adjacency mask 4060. -/
noncomputable def group6Mask4060 : List PatternKey := [⟨6, 4060, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    4060, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 4060, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 4060, 2, 3, #[0,
    0, 0, 0, 0, 0]⟩, ⟨6, 4060, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 4060, 2, 3, #[0, 0, 0, 0, 1, 0]⟩,
    ⟨6, 4060, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 4060, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 4060, 2, 7,
    #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 4060, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 4060, 2, 7, #[0, 0, 0, 0, 1,
    0]⟩]
theorem group6_4060_valid : ∀ k ∈ group6Mask4060, ∃ K, serialize K = k :=
  sharedTargetsWithActionsOK_sound (4060 : ActiveMask 4) (ReplayMin.Minimum6.minimum _ (by
    decide +kernel)) ReplayCompact.Counts6.actions114 ReplayCompact.Counts6.actionsOK114 _ (by
    decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 11761. -/
noncomputable def v11761 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4060 group6_4060_valid 0 ⟨6, 4060, 2, 2, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11762. -/
noncomputable def v11762 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4060 group6_4060_valid 1 ⟨6, 4060, 2, 2, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11763. -/
noncomputable def v11763 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4060 group6_4060_valid 2 ⟨6, 4060, 2, 2, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11764. -/
noncomputable def v11764 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4060 group6_4060_valid 3 ⟨6, 4060, 2, 3, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11765. -/
noncomputable def v11765 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4060 group6_4060_valid 4 ⟨6, 4060, 2, 3, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11766. -/
noncomputable def v11766 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4060 group6_4060_valid 5 ⟨6, 4060, 2, 3, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11767. -/
noncomputable def v11767 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4060 group6_4060_valid 6 ⟨6, 4060, 2, 3, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11768. -/
noncomputable def v11768 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4060 group6_4060_valid 7 ⟨6, 4060, 2, 3, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11769. -/
noncomputable def v11769 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4060 group6_4060_valid 8 ⟨6, 4060, 2, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11770. -/
noncomputable def v11770 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4060 group6_4060_valid 9 ⟨6, 4060, 2, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11771. -/
noncomputable def v11771 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4060 group6_4060_valid 10 ⟨6, 4060, 2, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The canonical keys on 6 active vertices and adjacency mask 4061. -/
noncomputable def group6Mask4061 : List PatternKey := [⟨6, 4061, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    4061, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 4061, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 4061, 0, 0, #[0,
    1, 0, 0, 0, 0]⟩, ⟨6, 4061, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 4061, 0, 2, #[0, 0, 0, 0, 0, 1]⟩,
    ⟨6, 4061, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 4061, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 4061, 0, 2,
    #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 4061, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 4061, 0, 9, #[0, 0, 0, 0, 0,
    0]⟩, ⟨6, 4061, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 4061, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 4061,
    0, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 4061, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 4061, 2, 2, #[0, 0, 0,
    0, 0, 0]⟩, ⟨6, 4061, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 4061, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6,
    4061, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 4061, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 4061, 2, 2, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 4061, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 4061, 2, 3, #[0, 0, 0, 0, 0, 1]⟩,
    ⟨6, 4061, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 4061, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 4061, 2, 3,
    #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 4061, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 4061, 2, 6, #[0, 0, 0, 0, 0,
    0]⟩, ⟨6, 4061, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 4061, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 4061,
    2, 6, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 4061, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 4061, 2, 7, #[0, 0, 0,
    0, 0, 0]⟩, ⟨6, 4061, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 4061, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, ⟨6,
    4061, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 4061, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 4061, 2, 9, #[0,
    0, 0, 0, 0, 0]⟩, ⟨6, 4061, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 4061, 2, 9, #[0, 0, 0, 1, 0, 0]⟩,
    ⟨6, 4061, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 4061, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 4061, 2, 9,
    #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 4061, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 4061, 2, 10, #[0, 0, 0, 0,
    0, 1]⟩, ⟨6, 4061, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 4061, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, ⟨6,
    4061, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 4061, 2, 10, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 4061, 2, 10,
    #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 4061, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 4061, 9, 9, #[0, 0, 0, 0, 0,
    1]⟩, ⟨6, 4061, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 4061, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 4061,
    9, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 4061, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 4061, 9, 10, #[0, 0,
    0, 0, 0, 1]⟩, ⟨6, 4061, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 4061, 9, 10, #[0, 0, 1, 0, 0, 0]⟩,
    ⟨6, 4061, 9, 10, #[0, 1, 0, 0, 0, 0]⟩]
theorem group6_4061_valid : ∀ k ∈ group6Mask4061, ∃ K, serialize K = k :=
  sharedTargetsWithActionsOK_sound (4061 : ActiveMask 4) (ReplayMin.Minimum6.minimum _ (by
    decide +kernel)) ReplayCompact.Counts6.actions115 ReplayCompact.Counts6.actionsOK115 _ (by
    decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 11772. -/
noncomputable def v11772 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 0 ⟨6, 4061, 0, 0, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11773. -/
noncomputable def v11773 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 1 ⟨6, 4061, 0, 0, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11774. -/
noncomputable def v11774 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 2 ⟨6, 4061, 0, 0, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11775. -/
noncomputable def v11775 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 3 ⟨6, 4061, 0, 0, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11776. -/
noncomputable def v11776 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 4 ⟨6, 4061, 0, 2, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11777. -/
noncomputable def v11777 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 5 ⟨6, 4061, 0, 2, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11778. -/
noncomputable def v11778 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 6 ⟨6, 4061, 0, 2, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11779. -/
noncomputable def v11779 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 7 ⟨6, 4061, 0, 2, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11780. -/
noncomputable def v11780 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 8 ⟨6, 4061, 0, 2, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11781. -/
noncomputable def v11781 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 9 ⟨6, 4061, 0, 2, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11782. -/
noncomputable def v11782 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 10 ⟨6, 4061, 0, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11783. -/
noncomputable def v11783 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 11 ⟨6, 4061, 0, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11784. -/
noncomputable def v11784 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 12 ⟨6, 4061, 0, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11785. -/
noncomputable def v11785 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 13 ⟨6, 4061, 0, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11786. -/
noncomputable def v11786 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 14 ⟨6, 4061, 0, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11787. -/
noncomputable def v11787 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 15 ⟨6, 4061, 2, 2, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11788. -/
noncomputable def v11788 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 16 ⟨6, 4061, 2, 2, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11789. -/
noncomputable def v11789 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 17 ⟨6, 4061, 2, 2, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11790. -/
noncomputable def v11790 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 18 ⟨6, 4061, 2, 2, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11791. -/
noncomputable def v11791 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 19 ⟨6, 4061, 2, 2, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11792. -/
noncomputable def v11792 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 20 ⟨6, 4061, 2, 2, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11793. -/
noncomputable def v11793 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 21 ⟨6, 4061, 2, 3, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11794. -/
noncomputable def v11794 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 22 ⟨6, 4061, 2, 3, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11795. -/
noncomputable def v11795 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 23 ⟨6, 4061, 2, 3, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11796. -/
noncomputable def v11796 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 24 ⟨6, 4061, 2, 3, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11797. -/
noncomputable def v11797 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 25 ⟨6, 4061, 2, 3, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11798. -/
noncomputable def v11798 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 26 ⟨6, 4061, 2, 3, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11799. -/
noncomputable def v11799 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 27 ⟨6, 4061, 2, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11800. -/
noncomputable def v11800 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 28 ⟨6, 4061, 2, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11801. -/
noncomputable def v11801 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 29 ⟨6, 4061, 2, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11802. -/
noncomputable def v11802 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 30 ⟨6, 4061, 2, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11803. -/
noncomputable def v11803 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 31 ⟨6, 4061, 2, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11804. -/
noncomputable def v11804 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 32 ⟨6, 4061, 2, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11805. -/
noncomputable def v11805 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 33 ⟨6, 4061, 2, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11806. -/
noncomputable def v11806 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 34 ⟨6, 4061, 2, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11807. -/
noncomputable def v11807 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 35 ⟨6, 4061, 2, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11808. -/
noncomputable def v11808 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 36 ⟨6, 4061, 2, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11809. -/
noncomputable def v11809 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 37 ⟨6, 4061, 2, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11810. -/
noncomputable def v11810 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 38 ⟨6, 4061, 2, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11811. -/
noncomputable def v11811 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 39 ⟨6, 4061, 2, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11812. -/
noncomputable def v11812 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 40 ⟨6, 4061, 2, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11813. -/
noncomputable def v11813 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 41 ⟨6, 4061, 2, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11814. -/
noncomputable def v11814 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 42 ⟨6, 4061, 2, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11815. -/
noncomputable def v11815 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 43 ⟨6, 4061, 2, 10, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11816. -/
noncomputable def v11816 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 44 ⟨6, 4061, 2, 10, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11817. -/
noncomputable def v11817 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 45 ⟨6, 4061, 2, 10, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11818. -/
noncomputable def v11818 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 46 ⟨6, 4061, 2, 10, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11819. -/
noncomputable def v11819 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 47 ⟨6, 4061, 2, 10, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11820. -/
noncomputable def v11820 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 48 ⟨6, 4061, 2, 10, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11821. -/
noncomputable def v11821 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 49 ⟨6, 4061, 2, 10, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11822. -/
noncomputable def v11822 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 50 ⟨6, 4061, 9, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11823. -/
noncomputable def v11823 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 51 ⟨6, 4061, 9, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11824. -/
noncomputable def v11824 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 52 ⟨6, 4061, 9, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11825. -/
noncomputable def v11825 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 53 ⟨6, 4061, 9, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11826. -/
noncomputable def v11826 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 54 ⟨6, 4061, 9, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11827. -/
noncomputable def v11827 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 55 ⟨6, 4061, 9, 10, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11828. -/
noncomputable def v11828 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 56 ⟨6, 4061, 9, 10, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11829. -/
noncomputable def v11829 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 57 ⟨6, 4061, 9, 10, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11830. -/
noncomputable def v11830 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 58 ⟨6, 4061, 9, 10, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11831. -/
noncomputable def v11831 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4061 group6_4061_valid 59 ⟨6, 4061, 9, 10, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 6 active vertices and adjacency mask 4063. -/
noncomputable def group6Mask4063 : List PatternKey := [⟨6, 4063, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    4063, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 4063, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 4063, 0, 0, #[0,
    1, 0, 0, 0, 0]⟩, ⟨6, 4063, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 4063, 0, 1, #[0, 0, 0, 0, 0, 0]⟩,
    ⟨6, 4063, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 4063, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 4063, 0, 1,
    #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 4063, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 4063, 0, 2, #[0, 0, 0, 0, 0,
    1]⟩, ⟨6, 4063, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 4063, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 4063,
    0, 2, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 4063, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 4063, 0, 6, #[0, 0, 0,
    0, 0, 0]⟩, ⟨6, 4063, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 4063, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, ⟨6,
    4063, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 4063, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 4063, 0, 6, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 4063, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 4063, 0, 9, #[0, 0, 0, 0, 0, 1]⟩,
    ⟨6, 4063, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 4063, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 4063, 0, 9,
    #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 4063, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 4063, 2, 2, #[0, 0, 0, 0, 0,
    0]⟩, ⟨6, 4063, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 4063, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 4063,
    2, 2, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 4063, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 4063, 2, 3, #[0, 0, 0,
    0, 0, 0]⟩, ⟨6, 4063, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 4063, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6,
    4063, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 4063, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 4063, 2, 6, #[0,
    0, 0, 0, 0, 0]⟩, ⟨6, 4063, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 4063, 2, 6, #[0, 0, 0, 1, 0, 0]⟩,
    ⟨6, 4063, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 4063, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 4063, 2, 6,
    #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 4063, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 4063, 2, 7, #[0, 0, 0, 0, 0,
    1]⟩, ⟨6, 4063, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 4063, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 4063,
    2, 7, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 4063, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 4063, 2, 7, #[1, 0, 0,
    0, 0, 0]⟩, ⟨6, 4063, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 4063, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, ⟨6,
    4063, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 4063, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 4063, 6, 6, #[0,
    1, 0, 0, 0, 0]⟩, ⟨6, 4063, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 4063, 6, 7, #[0, 0, 0, 0, 0, 0]⟩,
    ⟨6, 4063, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 4063, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 4063, 6, 7,
    #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 4063, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 4063, 6, 7, #[1, 0, 0, 0, 0,
    0]⟩, ⟨6, 4063, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 4063, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 4063,
    6, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 4063, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 4063, 6, 9, #[1, 0, 0,
    0, 0, 0]⟩, ⟨6, 4063, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 4063, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, ⟨6,
    4063, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 4063, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 4063, 6, 10,
    #[1, 0, 0, 0, 0, 0]⟩]
theorem group6_4063_valid : ∀ k ∈ group6Mask4063, ∃ K, serialize K = k :=
  sharedTargetsWithActionsOK_sound (4063 : ActiveMask 4) (ReplayMin.Minimum6.minimum _ (by
    decide +kernel)) ReplayCompact.Counts6.actions116 ReplayCompact.Counts6.actionsOK116 _ (by
    decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 11832. -/
noncomputable def v11832 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 0 ⟨6, 4063, 0, 0, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11833. -/
noncomputable def v11833 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 1 ⟨6, 4063, 0, 0, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11834. -/
noncomputable def v11834 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 2 ⟨6, 4063, 0, 0, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11835. -/
noncomputable def v11835 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 3 ⟨6, 4063, 0, 0, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11836. -/
noncomputable def v11836 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 4 ⟨6, 4063, 0, 0, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11837. -/
noncomputable def v11837 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 5 ⟨6, 4063, 0, 1, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11838. -/
noncomputable def v11838 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 6 ⟨6, 4063, 0, 1, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11839. -/
noncomputable def v11839 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 7 ⟨6, 4063, 0, 1, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11840. -/
noncomputable def v11840 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 8 ⟨6, 4063, 0, 1, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11841. -/
noncomputable def v11841 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 9 ⟨6, 4063, 0, 2, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11842. -/
noncomputable def v11842 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 10 ⟨6, 4063, 0, 2, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11843. -/
noncomputable def v11843 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 11 ⟨6, 4063, 0, 2, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11844. -/
noncomputable def v11844 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 12 ⟨6, 4063, 0, 2, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11845. -/
noncomputable def v11845 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 13 ⟨6, 4063, 0, 2, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11846. -/
noncomputable def v11846 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 14 ⟨6, 4063, 0, 2, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11847. -/
noncomputable def v11847 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 15 ⟨6, 4063, 0, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11848. -/
noncomputable def v11848 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 16 ⟨6, 4063, 0, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11849. -/
noncomputable def v11849 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 17 ⟨6, 4063, 0, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11850. -/
noncomputable def v11850 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 18 ⟨6, 4063, 0, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11851. -/
noncomputable def v11851 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 19 ⟨6, 4063, 0, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11852. -/
noncomputable def v11852 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 20 ⟨6, 4063, 0, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11853. -/
noncomputable def v11853 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 21 ⟨6, 4063, 0, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11854. -/
noncomputable def v11854 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 22 ⟨6, 4063, 0, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11855. -/
noncomputable def v11855 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 23 ⟨6, 4063, 0, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11856. -/
noncomputable def v11856 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 24 ⟨6, 4063, 0, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11857. -/
noncomputable def v11857 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 25 ⟨6, 4063, 0, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11858. -/
noncomputable def v11858 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 26 ⟨6, 4063, 0, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11859. -/
noncomputable def v11859 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 27 ⟨6, 4063, 2, 2, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11860. -/
noncomputable def v11860 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 28 ⟨6, 4063, 2, 2, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11861. -/
noncomputable def v11861 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 29 ⟨6, 4063, 2, 2, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11862. -/
noncomputable def v11862 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 30 ⟨6, 4063, 2, 2, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11863. -/
noncomputable def v11863 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 31 ⟨6, 4063, 2, 2, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11864. -/
noncomputable def v11864 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 32 ⟨6, 4063, 2, 3, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11865. -/
noncomputable def v11865 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 33 ⟨6, 4063, 2, 3, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11866. -/
noncomputable def v11866 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 34 ⟨6, 4063, 2, 3, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11867. -/
noncomputable def v11867 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 35 ⟨6, 4063, 2, 3, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11868. -/
noncomputable def v11868 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 36 ⟨6, 4063, 2, 3, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11869. -/
noncomputable def v11869 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 37 ⟨6, 4063, 2, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11870. -/
noncomputable def v11870 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 38 ⟨6, 4063, 2, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11871. -/
noncomputable def v11871 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 39 ⟨6, 4063, 2, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11872. -/
noncomputable def v11872 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 40 ⟨6, 4063, 2, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11873. -/
noncomputable def v11873 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 41 ⟨6, 4063, 2, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11874. -/
noncomputable def v11874 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 42 ⟨6, 4063, 2, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11875. -/
noncomputable def v11875 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 43 ⟨6, 4063, 2, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11876. -/
noncomputable def v11876 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 44 ⟨6, 4063, 2, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11877. -/
noncomputable def v11877 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 45 ⟨6, 4063, 2, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11878. -/
noncomputable def v11878 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 46 ⟨6, 4063, 2, 7, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11879. -/
noncomputable def v11879 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 47 ⟨6, 4063, 2, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11880. -/
noncomputable def v11880 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 48 ⟨6, 4063, 2, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11881. -/
noncomputable def v11881 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 49 ⟨6, 4063, 2, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11882. -/
noncomputable def v11882 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 50 ⟨6, 4063, 6, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11883. -/
noncomputable def v11883 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 51 ⟨6, 4063, 6, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11884. -/
noncomputable def v11884 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 52 ⟨6, 4063, 6, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11885. -/
noncomputable def v11885 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 53 ⟨6, 4063, 6, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11886. -/
noncomputable def v11886 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 54 ⟨6, 4063, 6, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11887. -/
noncomputable def v11887 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 55 ⟨6, 4063, 6, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11888. -/
noncomputable def v11888 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 56 ⟨6, 4063, 6, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11889. -/
noncomputable def v11889 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 57 ⟨6, 4063, 6, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11890. -/
noncomputable def v11890 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 58 ⟨6, 4063, 6, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11891. -/
noncomputable def v11891 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 59 ⟨6, 4063, 6, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11892. -/
noncomputable def v11892 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 60 ⟨6, 4063, 6, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11893. -/
noncomputable def v11893 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 61 ⟨6, 4063, 6, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11894. -/
noncomputable def v11894 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 62 ⟨6, 4063, 6, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11895. -/
noncomputable def v11895 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 63 ⟨6, 4063, 6, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11896. -/
noncomputable def v11896 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 64 ⟨6, 4063, 6, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11897. -/
noncomputable def v11897 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 65 ⟨6, 4063, 6, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11898. -/
noncomputable def v11898 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 66 ⟨6, 4063, 6, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11899. -/
noncomputable def v11899 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 67 ⟨6, 4063, 6, 10, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11900. -/
noncomputable def v11900 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 68 ⟨6, 4063, 6, 10, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11901. -/
noncomputable def v11901 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 69 ⟨6, 4063, 6, 10, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11902. -/
noncomputable def v11902 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 70 ⟨6, 4063, 6, 10, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11903. -/
noncomputable def v11903 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4063 group6_4063_valid 71 ⟨6, 4063, 6, 10, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 6 active vertices and adjacency mask 4095. -/
noncomputable def group6Mask4095 : List PatternKey := [⟨6, 4095, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    4095, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 4095, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 4095, 0, 0, #[0,
    1, 0, 0, 0, 0]⟩, ⟨6, 4095, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 4095, 0, 1, #[0, 0, 0, 0, 0, 1]⟩,
    ⟨6, 4095, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 4095, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 4095, 0, 2,
    #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 4095, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 4095, 0, 2, #[0, 0, 0, 1, 0,
    0]⟩, ⟨6, 4095, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 4095, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 4095,
    0, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 4095, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 4095, 0, 9, #[0, 0, 0,
    0, 0, 1]⟩, ⟨6, 4095, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 4095, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6,
    4095, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 4095, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 4095, 2, 2, #[0,
    0, 0, 0, 0, 1]⟩, ⟨6, 4095, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 4095, 2, 2, #[0, 0, 1, 0, 0, 0]⟩,
    ⟨6, 4095, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 4095, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 4095, 2, 3,
    #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 4095, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 4095, 2, 3, #[0, 0, 1, 0, 0,
    0]⟩, ⟨6, 4095, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 4095, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 4095,
    2, 6, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 4095, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 4095, 2, 6, #[0, 0, 1,
    0, 0, 0]⟩, ⟨6, 4095, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 4095, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    4095, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 4095, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 4095, 2, 7, #[0,
    0, 1, 0, 0, 0]⟩, ⟨6, 4095, 2, 7, #[0, 1, 0, 0, 0, 0]⟩]
theorem group6_4095_valid : ∀ k ∈ group6Mask4095, ∃ K, serialize K = k :=
  sharedTargetsWithActionsOK_sound (4095 : ActiveMask 4) (ReplayMin.Minimum6.minimum _ (by
    decide +kernel)) ReplayCompact.Counts6.actions117 ReplayCompact.Counts6.actionsOK117 _ (by
    decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 11904. -/
noncomputable def v11904 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4095 group6_4095_valid 0 ⟨6, 4095, 0, 0, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11905. -/
noncomputable def v11905 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4095 group6_4095_valid 1 ⟨6, 4095, 0, 0, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11906. -/
noncomputable def v11906 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4095 group6_4095_valid 2 ⟨6, 4095, 0, 0, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11907. -/
noncomputable def v11907 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4095 group6_4095_valid 3 ⟨6, 4095, 0, 0, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11908. -/
noncomputable def v11908 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4095 group6_4095_valid 4 ⟨6, 4095, 0, 1, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11909. -/
noncomputable def v11909 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4095 group6_4095_valid 5 ⟨6, 4095, 0, 1, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11910. -/
noncomputable def v11910 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4095 group6_4095_valid 6 ⟨6, 4095, 0, 1, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11911. -/
noncomputable def v11911 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4095 group6_4095_valid 7 ⟨6, 4095, 0, 1, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11912. -/
noncomputable def v11912 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4095 group6_4095_valid 8 ⟨6, 4095, 0, 2, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11913. -/
noncomputable def v11913 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4095 group6_4095_valid 9 ⟨6, 4095, 0, 2, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11914. -/
noncomputable def v11914 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4095 group6_4095_valid 10 ⟨6, 4095, 0, 2, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11915. -/
noncomputable def v11915 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4095 group6_4095_valid 11 ⟨6, 4095, 0, 2, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11916. -/
noncomputable def v11916 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4095 group6_4095_valid 12 ⟨6, 4095, 0, 2, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11917. -/
noncomputable def v11917 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4095 group6_4095_valid 13 ⟨6, 4095, 0, 2, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11918. -/
noncomputable def v11918 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4095 group6_4095_valid 14 ⟨6, 4095, 0, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11919. -/
noncomputable def v11919 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4095 group6_4095_valid 15 ⟨6, 4095, 0, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11920. -/
noncomputable def v11920 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4095 group6_4095_valid 16 ⟨6, 4095, 0, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11921. -/
noncomputable def v11921 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4095 group6_4095_valid 17 ⟨6, 4095, 0, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11922. -/
noncomputable def v11922 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4095 group6_4095_valid 18 ⟨6, 4095, 0, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11923. -/
noncomputable def v11923 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4095 group6_4095_valid 19 ⟨6, 4095, 2, 2, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11924. -/
noncomputable def v11924 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4095 group6_4095_valid 20 ⟨6, 4095, 2, 2, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11925. -/
noncomputable def v11925 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4095 group6_4095_valid 21 ⟨6, 4095, 2, 2, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11926. -/
noncomputable def v11926 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4095 group6_4095_valid 22 ⟨6, 4095, 2, 2, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11927. -/
noncomputable def v11927 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4095 group6_4095_valid 23 ⟨6, 4095, 2, 2, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11928. -/
noncomputable def v11928 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4095 group6_4095_valid 24 ⟨6, 4095, 2, 3, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11929. -/
noncomputable def v11929 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4095 group6_4095_valid 25 ⟨6, 4095, 2, 3, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11930. -/
noncomputable def v11930 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4095 group6_4095_valid 26 ⟨6, 4095, 2, 3, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11931. -/
noncomputable def v11931 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4095 group6_4095_valid 27 ⟨6, 4095, 2, 3, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11932. -/
noncomputable def v11932 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4095 group6_4095_valid 28 ⟨6, 4095, 2, 3, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11933. -/
noncomputable def v11933 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4095 group6_4095_valid 29 ⟨6, 4095, 2, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11934. -/
noncomputable def v11934 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4095 group6_4095_valid 30 ⟨6, 4095, 2, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11935. -/
noncomputable def v11935 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4095 group6_4095_valid 31 ⟨6, 4095, 2, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11936. -/
noncomputable def v11936 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4095 group6_4095_valid 32 ⟨6, 4095, 2, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11937. -/
noncomputable def v11937 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4095 group6_4095_valid 33 ⟨6, 4095, 2, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11938. -/
noncomputable def v11938 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4095 group6_4095_valid 34 ⟨6, 4095, 2, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11939. -/
noncomputable def v11939 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4095 group6_4095_valid 35 ⟨6, 4095, 2, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11940. -/
noncomputable def v11940 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4095 group6_4095_valid 36 ⟨6, 4095, 2, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11941. -/
noncomputable def v11941 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4095 group6_4095_valid 37 ⟨6, 4095, 2, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11942. -/
noncomputable def v11942 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask4095 group6_4095_valid 38 ⟨6, 4095, 2, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 6 active vertices and adjacency mask 5873. -/
noncomputable def group6Mask5873 : List PatternKey := [⟨6, 5873, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    5873, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5873, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5873, 0, 0, #[0,
    1, 0, 0, 0, 0]⟩, ⟨6, 5873, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5873, 0, 4, #[0, 0, 0, 0, 0, 0]⟩,
    ⟨6, 5873, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5873, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5873, 0, 4,
    #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5873, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5873, 0, 5, #[0, 0, 0, 0, 0,
    0]⟩, ⟨6, 5873, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5873, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5873,
    0, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5873, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5873, 0, 5, #[1, 0, 0,
    0, 0, 0]⟩, ⟨6, 5873, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5873, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6,
    5873, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5873, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5873, 0, 9, #[0,
    1, 0, 0, 0, 0]⟩, ⟨6, 5873, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5873, 4, 4, #[0, 0, 0, 0, 0, 0]⟩,
    ⟨6, 5873, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5873, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5873, 4, 4,
    #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5873, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5873, 4, 5, #[0, 0, 0, 0, 0,
    0]⟩, ⟨6, 5873, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5873, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5873,
    4, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5873, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5873, 4, 5, #[1, 0, 0,
    0, 0, 0]⟩, ⟨6, 5873, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5873, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6,
    5873, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5873, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5873, 4, 9, #[0,
    1, 0, 0, 0, 0]⟩, ⟨6, 5873, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5873, 5, 5, #[0, 0, 0, 0, 0, 0]⟩,
    ⟨6, 5873, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5873, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5873, 5, 5,
    #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5873, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5873, 5, 5, #[1, 0, 0, 0, 0,
    0]⟩, ⟨6, 5873, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5873, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5873,
    5, 6, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5873, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5873, 5, 6, #[0, 1, 0,
    0, 0, 0]⟩, ⟨6, 5873, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5873, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    5873, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5873, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5873, 5, 9, #[0,
    0, 0, 1, 0, 0]⟩, ⟨6, 5873, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5873, 5, 9, #[0, 1, 0, 0, 0, 0]⟩,
    ⟨6, 5873, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5873, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5873, 5,
    12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5873, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5873, 5, 12, #[0, 0, 1,
    0, 0, 0]⟩, ⟨6, 5873, 5, 12, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5873, 5, 12, #[1, 0, 0, 0, 0, 0]⟩, ⟨6,
    5873, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5873, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5873, 9, 9, #[0,
    0, 0, 0, 1, 0]⟩, ⟨6, 5873, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5873, 9, 9, #[0, 1, 0, 0, 0, 0]⟩,
    ⟨6, 5873, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5873, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5873, 9,
    10, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5873, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5873, 9, 10, #[0, 0, 1,
    0, 0, 0]⟩, ⟨6, 5873, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5873, 9, 10, #[1, 0, 0, 0, 0, 0]⟩]
theorem group6_5873_valid : ∀ k ∈ group6Mask5873, ∃ K, serialize K = k :=
  sharedTargetsWithActionsOK_sound (5873 : ActiveMask 4) (ReplayMin.Minimum6.minimum _ (by
    decide +kernel)) ReplayCompact.Counts6.actions120 ReplayCompact.Counts6.actionsOK120 _ (by
    decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 11943. -/
noncomputable def v11943 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 0 ⟨6, 5873, 0, 0, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11944. -/
noncomputable def v11944 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 1 ⟨6, 5873, 0, 0, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11945. -/
noncomputable def v11945 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 2 ⟨6, 5873, 0, 0, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11946. -/
noncomputable def v11946 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 3 ⟨6, 5873, 0, 0, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11947. -/
noncomputable def v11947 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 4 ⟨6, 5873, 0, 0, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11948. -/
noncomputable def v11948 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 5 ⟨6, 5873, 0, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11949. -/
noncomputable def v11949 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 6 ⟨6, 5873, 0, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11950. -/
noncomputable def v11950 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 7 ⟨6, 5873, 0, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11951. -/
noncomputable def v11951 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 8 ⟨6, 5873, 0, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11952. -/
noncomputable def v11952 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 9 ⟨6, 5873, 0, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11953. -/
noncomputable def v11953 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 10 ⟨6, 5873, 0, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11954. -/
noncomputable def v11954 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 11 ⟨6, 5873, 0, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11955. -/
noncomputable def v11955 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 12 ⟨6, 5873, 0, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11956. -/
noncomputable def v11956 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 13 ⟨6, 5873, 0, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11957. -/
noncomputable def v11957 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 14 ⟨6, 5873, 0, 5, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11958. -/
noncomputable def v11958 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 15 ⟨6, 5873, 0, 5, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11959. -/
noncomputable def v11959 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 16 ⟨6, 5873, 0, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11960. -/
noncomputable def v11960 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 17 ⟨6, 5873, 0, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11961. -/
noncomputable def v11961 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 18 ⟨6, 5873, 0, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11962. -/
noncomputable def v11962 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 19 ⟨6, 5873, 0, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11963. -/
noncomputable def v11963 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 20 ⟨6, 5873, 0, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11964. -/
noncomputable def v11964 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 21 ⟨6, 5873, 0, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11965. -/
noncomputable def v11965 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 22 ⟨6, 5873, 4, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11966. -/
noncomputable def v11966 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 23 ⟨6, 5873, 4, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11967. -/
noncomputable def v11967 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 24 ⟨6, 5873, 4, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11968. -/
noncomputable def v11968 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 25 ⟨6, 5873, 4, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11969. -/
noncomputable def v11969 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 26 ⟨6, 5873, 4, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11970. -/
noncomputable def v11970 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 27 ⟨6, 5873, 4, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11971. -/
noncomputable def v11971 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 28 ⟨6, 5873, 4, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11972. -/
noncomputable def v11972 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 29 ⟨6, 5873, 4, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11973. -/
noncomputable def v11973 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 30 ⟨6, 5873, 4, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11974. -/
noncomputable def v11974 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 31 ⟨6, 5873, 4, 5, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11975. -/
noncomputable def v11975 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 32 ⟨6, 5873, 4, 5, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11976. -/
noncomputable def v11976 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 33 ⟨6, 5873, 4, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11977. -/
noncomputable def v11977 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 34 ⟨6, 5873, 4, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11978. -/
noncomputable def v11978 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 35 ⟨6, 5873, 4, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11979. -/
noncomputable def v11979 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 36 ⟨6, 5873, 4, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11980. -/
noncomputable def v11980 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 37 ⟨6, 5873, 4, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11981. -/
noncomputable def v11981 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 38 ⟨6, 5873, 4, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11982. -/
noncomputable def v11982 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 39 ⟨6, 5873, 5, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11983. -/
noncomputable def v11983 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 40 ⟨6, 5873, 5, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11984. -/
noncomputable def v11984 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 41 ⟨6, 5873, 5, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11985. -/
noncomputable def v11985 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 42 ⟨6, 5873, 5, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11986. -/
noncomputable def v11986 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 43 ⟨6, 5873, 5, 5, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11987. -/
noncomputable def v11987 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 44 ⟨6, 5873, 5, 5, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11988. -/
noncomputable def v11988 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 45 ⟨6, 5873, 5, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11989. -/
noncomputable def v11989 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 46 ⟨6, 5873, 5, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11990. -/
noncomputable def v11990 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 47 ⟨6, 5873, 5, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11991. -/
noncomputable def v11991 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 48 ⟨6, 5873, 5, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11992. -/
noncomputable def v11992 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 49 ⟨6, 5873, 5, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11993. -/
noncomputable def v11993 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 50 ⟨6, 5873, 5, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11994. -/
noncomputable def v11994 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 51 ⟨6, 5873, 5, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11995. -/
noncomputable def v11995 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 52 ⟨6, 5873, 5, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11996. -/
noncomputable def v11996 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 53 ⟨6, 5873, 5, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11997. -/
noncomputable def v11997 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 54 ⟨6, 5873, 5, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11998. -/
noncomputable def v11998 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 55 ⟨6, 5873, 5, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11999. -/
noncomputable def v11999 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 56 ⟨6, 5873, 5, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12000. -/
noncomputable def v12000 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 57 ⟨6, 5873, 5, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12001. -/
noncomputable def v12001 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 58 ⟨6, 5873, 5, 12, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12002. -/
noncomputable def v12002 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 59 ⟨6, 5873, 5, 12, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12003. -/
noncomputable def v12003 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 60 ⟨6, 5873, 5, 12, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12004. -/
noncomputable def v12004 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 61 ⟨6, 5873, 5, 12, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12005. -/
noncomputable def v12005 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 62 ⟨6, 5873, 5, 12, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12006. -/
noncomputable def v12006 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 63 ⟨6, 5873, 5, 12, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12007. -/
noncomputable def v12007 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 64 ⟨6, 5873, 9, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12008. -/
noncomputable def v12008 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 65 ⟨6, 5873, 9, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12009. -/
noncomputable def v12009 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 66 ⟨6, 5873, 9, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12010. -/
noncomputable def v12010 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 67 ⟨6, 5873, 9, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12011. -/
noncomputable def v12011 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 68 ⟨6, 5873, 9, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12012. -/
noncomputable def v12012 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 69 ⟨6, 5873, 9, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12013. -/
noncomputable def v12013 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 70 ⟨6, 5873, 9, 10, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12014. -/
noncomputable def v12014 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 71 ⟨6, 5873, 9, 10, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12015. -/
noncomputable def v12015 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 72 ⟨6, 5873, 9, 10, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12016. -/
noncomputable def v12016 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 73 ⟨6, 5873, 9, 10, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12017. -/
noncomputable def v12017 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 74 ⟨6, 5873, 9, 10, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12018. -/
noncomputable def v12018 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5873 group6_5873_valid 75 ⟨6, 5873, 9, 10, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 6 active vertices and adjacency mask 5875. -/
noncomputable def group6Mask5875 : List PatternKey := [⟨6, 5875, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    5875, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5875, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5875, 0, 0, #[0,
    0, 1, 0, 0, 0]⟩, ⟨6, 5875, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5875, 0, 0, #[1, 0, 0, 0, 0, 0]⟩,
    ⟨6, 5875, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5875, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5875, 0, 1,
    #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5875, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5875, 0, 1, #[1, 0, 0, 0, 0,
    0]⟩, ⟨6, 5875, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5875, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5875,
    0, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5875, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5875, 0, 4, #[0, 1, 0,
    0, 0, 0]⟩, ⟨6, 5875, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5875, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    5875, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5875, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5875, 0, 5, #[0,
    0, 1, 0, 0, 0]⟩, ⟨6, 5875, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5875, 0, 5, #[1, 0, 0, 0, 0, 0]⟩,
    ⟨6, 5875, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5875, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5875, 0, 6,
    #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5875, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5875, 0, 6, #[0, 0, 1, 0, 0,
    0]⟩, ⟨6, 5875, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5875, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5875,
    0, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5875, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5875, 0, 9, #[0, 0, 0,
    0, 1, 0]⟩, ⟨6, 5875, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5875, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6,
    5875, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5875, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5875, 0, 12, #[
    0, 0, 0, 0, 0, 0]⟩, ⟨6, 5875, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5875, 0, 12, #[0, 0, 0, 0, 1,
    0]⟩, ⟨6, 5875, 0, 12, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5875, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5875,
    0, 12, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5875, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5875, 4, 4, #[0, 0,
    0, 0, 0, 1]⟩, ⟨6, 5875, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5875, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, ⟨
    6, 5875, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5875, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5875, 4, 5,
    #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5875, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5875, 4, 5, #[0, 0, 1, 0, 0,
    0]⟩, ⟨6, 5875, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5875, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5875,
    4, 6, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5875, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5875, 4, 6, #[0, 0, 0,
    1, 0, 0]⟩, ⟨6, 5875, 4, 6, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5875, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, ⟨6,
    5875, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5875, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5875, 4, 12, #[
    0, 0, 0, 0, 0, 1]⟩, ⟨6, 5875, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5875, 4, 12, #[0, 0, 1, 0, 0,
    0]⟩, ⟨6, 5875, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5875, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5875,
    5, 5, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5875, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5875, 5, 5, #[0, 0, 1,
    0, 0, 0]⟩, ⟨6, 5875, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5875, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    5875, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5875, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5875, 5, 6, #[0,
    0, 0, 1, 0, 0]⟩, ⟨6, 5875, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5875, 5, 6, #[0, 1, 0, 0, 0, 0]⟩,
    ⟨6, 5875, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5875, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5875, 5,
    12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5875, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5875, 5, 12, #[0, 0, 1,
    0, 0, 0]⟩, ⟨6, 5875, 5, 12, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5875, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    5875, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5875, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5875, 6, 6, #[0,
    0, 0, 1, 0, 0]⟩, ⟨6, 5875, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5875, 6, 6, #[0, 1, 0, 0, 0, 0]⟩,
    ⟨6, 5875, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5875, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5875, 6, 7,
    #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5875, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5875, 6, 7, #[0, 0, 1, 0, 0,
    0]⟩, ⟨6, 5875, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5875, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5875,
    6, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5875, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5875, 6, 9, #[0, 0, 0,
    0, 1, 0]⟩, ⟨6, 5875, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5875, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6,
    5875, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5875, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5875, 6, 10, #[
    0, 0, 0, 0, 0, 1]⟩, ⟨6, 5875, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5875, 6, 10, #[0, 0, 1, 0, 0,
    0]⟩, ⟨6, 5875, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5875, 6, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5875,
    6, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5875, 6, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5875, 6, 12, #[0, 0,
    0, 1, 0, 0]⟩, ⟨6, 5875, 6, 12, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5875, 6, 12, #[0, 1, 0, 0, 0, 0]⟩,
    ⟨6, 5875, 6, 12, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5875, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5875, 12,
    12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5875, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5875, 12, 12, #[0, 0,
    1, 0, 0, 0]⟩, ⟨6, 5875, 12, 12, #[1, 0, 0, 0, 0, 0]⟩]
theorem group6_5875_valid : ∀ k ∈ group6Mask5875, ∃ K, serialize K = k :=
  sharedTargetsWithActionsOK_sound (5875 : ActiveMask 4) (ReplayMin.Minimum6.minimum _ (by
    decide +kernel)) ReplayCompact.Counts6.actions121 ReplayCompact.Counts6.actionsOK121 _ (by
    decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 12019. -/
noncomputable def v12019 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 0 ⟨6, 5875, 0, 0, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12020. -/
noncomputable def v12020 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 1 ⟨6, 5875, 0, 0, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12021. -/
noncomputable def v12021 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 2 ⟨6, 5875, 0, 0, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12022. -/
noncomputable def v12022 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 3 ⟨6, 5875, 0, 0, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12023. -/
noncomputable def v12023 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 4 ⟨6, 5875, 0, 0, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12024. -/
noncomputable def v12024 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 5 ⟨6, 5875, 0, 0, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12025. -/
noncomputable def v12025 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 6 ⟨6, 5875, 0, 1, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12026. -/
noncomputable def v12026 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 7 ⟨6, 5875, 0, 1, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12027. -/
noncomputable def v12027 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 8 ⟨6, 5875, 0, 1, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12028. -/
noncomputable def v12028 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 9 ⟨6, 5875, 0, 1, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12029. -/
noncomputable def v12029 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 10 ⟨6, 5875, 0, 1, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12030. -/
noncomputable def v12030 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 11 ⟨6, 5875, 0, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12031. -/
noncomputable def v12031 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 12 ⟨6, 5875, 0, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12032. -/
noncomputable def v12032 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 13 ⟨6, 5875, 0, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12033. -/
noncomputable def v12033 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 14 ⟨6, 5875, 0, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12034. -/
noncomputable def v12034 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 15 ⟨6, 5875, 0, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12035. -/
noncomputable def v12035 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 16 ⟨6, 5875, 0, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12036. -/
noncomputable def v12036 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 17 ⟨6, 5875, 0, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12037. -/
noncomputable def v12037 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 18 ⟨6, 5875, 0, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12038. -/
noncomputable def v12038 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 19 ⟨6, 5875, 0, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12039. -/
noncomputable def v12039 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 20 ⟨6, 5875, 0, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12040. -/
noncomputable def v12040 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 21 ⟨6, 5875, 0, 5, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12041. -/
noncomputable def v12041 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 22 ⟨6, 5875, 0, 5, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12042. -/
noncomputable def v12042 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 23 ⟨6, 5875, 0, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12043. -/
noncomputable def v12043 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 24 ⟨6, 5875, 0, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12044. -/
noncomputable def v12044 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 25 ⟨6, 5875, 0, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12045. -/
noncomputable def v12045 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 26 ⟨6, 5875, 0, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12046. -/
noncomputable def v12046 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 27 ⟨6, 5875, 0, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12047. -/
noncomputable def v12047 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 28 ⟨6, 5875, 0, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12048. -/
noncomputable def v12048 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 29 ⟨6, 5875, 0, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12049. -/
noncomputable def v12049 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 30 ⟨6, 5875, 0, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12050. -/
noncomputable def v12050 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 31 ⟨6, 5875, 0, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12051. -/
noncomputable def v12051 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 32 ⟨6, 5875, 0, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12052. -/
noncomputable def v12052 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 33 ⟨6, 5875, 0, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12053. -/
noncomputable def v12053 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 34 ⟨6, 5875, 0, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12054. -/
noncomputable def v12054 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 35 ⟨6, 5875, 0, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12055. -/
noncomputable def v12055 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 36 ⟨6, 5875, 0, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12056. -/
noncomputable def v12056 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 37 ⟨6, 5875, 0, 12, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12057. -/
noncomputable def v12057 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 38 ⟨6, 5875, 0, 12, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12058. -/
noncomputable def v12058 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 39 ⟨6, 5875, 0, 12, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12059. -/
noncomputable def v12059 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 40 ⟨6, 5875, 0, 12, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12060. -/
noncomputable def v12060 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 41 ⟨6, 5875, 0, 12, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12061. -/
noncomputable def v12061 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 42 ⟨6, 5875, 0, 12, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12062. -/
noncomputable def v12062 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 43 ⟨6, 5875, 4, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12063. -/
noncomputable def v12063 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 44 ⟨6, 5875, 4, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12064. -/
noncomputable def v12064 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 45 ⟨6, 5875, 4, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12065. -/
noncomputable def v12065 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 46 ⟨6, 5875, 4, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12066. -/
noncomputable def v12066 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 47 ⟨6, 5875, 4, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12067. -/
noncomputable def v12067 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 48 ⟨6, 5875, 4, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12068. -/
noncomputable def v12068 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 49 ⟨6, 5875, 4, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12069. -/
noncomputable def v12069 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 50 ⟨6, 5875, 4, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12070. -/
noncomputable def v12070 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 51 ⟨6, 5875, 4, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12071. -/
noncomputable def v12071 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 52 ⟨6, 5875, 4, 5, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12072. -/
noncomputable def v12072 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 53 ⟨6, 5875, 4, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12073. -/
noncomputable def v12073 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 54 ⟨6, 5875, 4, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12074. -/
noncomputable def v12074 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 55 ⟨6, 5875, 4, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12075. -/
noncomputable def v12075 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 56 ⟨6, 5875, 4, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12076. -/
noncomputable def v12076 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 57 ⟨6, 5875, 4, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12077. -/
noncomputable def v12077 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 58 ⟨6, 5875, 4, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12078. -/
noncomputable def v12078 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 59 ⟨6, 5875, 4, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12079. -/
noncomputable def v12079 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 60 ⟨6, 5875, 4, 12, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12080. -/
noncomputable def v12080 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 61 ⟨6, 5875, 4, 12, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12081. -/
noncomputable def v12081 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 62 ⟨6, 5875, 4, 12, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12082. -/
noncomputable def v12082 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 63 ⟨6, 5875, 4, 12, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12083. -/
noncomputable def v12083 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 64 ⟨6, 5875, 4, 12, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12084. -/
noncomputable def v12084 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 65 ⟨6, 5875, 5, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12085. -/
noncomputable def v12085 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 66 ⟨6, 5875, 5, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12086. -/
noncomputable def v12086 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 67 ⟨6, 5875, 5, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12087. -/
noncomputable def v12087 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 68 ⟨6, 5875, 5, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12088. -/
noncomputable def v12088 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 69 ⟨6, 5875, 5, 5, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12089. -/
noncomputable def v12089 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 70 ⟨6, 5875, 5, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12090. -/
noncomputable def v12090 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 71 ⟨6, 5875, 5, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12091. -/
noncomputable def v12091 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 72 ⟨6, 5875, 5, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12092. -/
noncomputable def v12092 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 73 ⟨6, 5875, 5, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12093. -/
noncomputable def v12093 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 74 ⟨6, 5875, 5, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12094. -/
noncomputable def v12094 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 75 ⟨6, 5875, 5, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12095. -/
noncomputable def v12095 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 76 ⟨6, 5875, 5, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12096. -/
noncomputable def v12096 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 77 ⟨6, 5875, 5, 12, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12097. -/
noncomputable def v12097 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 78 ⟨6, 5875, 5, 12, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12098. -/
noncomputable def v12098 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 79 ⟨6, 5875, 5, 12, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12099. -/
noncomputable def v12099 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 80 ⟨6, 5875, 5, 12, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12100. -/
noncomputable def v12100 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 81 ⟨6, 5875, 5, 12, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12101. -/
noncomputable def v12101 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 82 ⟨6, 5875, 6, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12102. -/
noncomputable def v12102 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 83 ⟨6, 5875, 6, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12103. -/
noncomputable def v12103 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 84 ⟨6, 5875, 6, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12104. -/
noncomputable def v12104 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 85 ⟨6, 5875, 6, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12105. -/
noncomputable def v12105 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 86 ⟨6, 5875, 6, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12106. -/
noncomputable def v12106 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 87 ⟨6, 5875, 6, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12107. -/
noncomputable def v12107 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 88 ⟨6, 5875, 6, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12108. -/
noncomputable def v12108 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 89 ⟨6, 5875, 6, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12109. -/
noncomputable def v12109 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 90 ⟨6, 5875, 6, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12110. -/
noncomputable def v12110 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 91 ⟨6, 5875, 6, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12111. -/
noncomputable def v12111 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 92 ⟨6, 5875, 6, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12112. -/
noncomputable def v12112 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 93 ⟨6, 5875, 6, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12113. -/
noncomputable def v12113 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 94 ⟨6, 5875, 6, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12114. -/
noncomputable def v12114 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 95 ⟨6, 5875, 6, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12115. -/
noncomputable def v12115 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 96 ⟨6, 5875, 6, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12116. -/
noncomputable def v12116 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 97 ⟨6, 5875, 6, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12117. -/
noncomputable def v12117 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 98 ⟨6, 5875, 6, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12118. -/
noncomputable def v12118 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 99 ⟨6, 5875, 6, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12119. -/
noncomputable def v12119 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 100 ⟨6, 5875, 6, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12120. -/
noncomputable def v12120 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 101 ⟨6, 5875, 6, 10, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12121. -/
noncomputable def v12121 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 102 ⟨6, 5875, 6, 10, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12122. -/
noncomputable def v12122 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 103 ⟨6, 5875, 6, 10, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12123. -/
noncomputable def v12123 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 104 ⟨6, 5875, 6, 10, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12124. -/
noncomputable def v12124 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 105 ⟨6, 5875, 6, 10, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12125. -/
noncomputable def v12125 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 106 ⟨6, 5875, 6, 12, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12126. -/
noncomputable def v12126 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 107 ⟨6, 5875, 6, 12, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12127. -/
noncomputable def v12127 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 108 ⟨6, 5875, 6, 12, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12128. -/
noncomputable def v12128 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 109 ⟨6, 5875, 6, 12, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12129. -/
noncomputable def v12129 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 110 ⟨6, 5875, 6, 12, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12130. -/
noncomputable def v12130 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 111 ⟨6, 5875, 6, 12, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12131. -/
noncomputable def v12131 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 112 ⟨6, 5875, 6, 12, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12132. -/
noncomputable def v12132 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 113 ⟨6, 5875, 12, 12, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12133. -/
noncomputable def v12133 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 114 ⟨6, 5875, 12, 12, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12134. -/
noncomputable def v12134 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 115 ⟨6, 5875, 12, 12, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12135. -/
noncomputable def v12135 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 116 ⟨6, 5875, 12, 12, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12136. -/
noncomputable def v12136 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5875 group6_5875_valid 117 ⟨6, 5875, 12, 12, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The canonical keys on 6 active vertices and adjacency mask 5879. -/
noncomputable def group6Mask5879 : List PatternKey := [⟨6, 5879, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    5879, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5879, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5879, 0, 0, #[0,
    0, 0, 1, 0, 0]⟩, ⟨6, 5879, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5879, 0, 0, #[1, 0, 0, 0, 0, 0]⟩,
    ⟨6, 5879, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5879, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5879, 0, 1,
    #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5879, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5879, 0, 1, #[0, 0, 1, 0, 0,
    0]⟩, ⟨6, 5879, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5879, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5879,
    0, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5879, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5879, 0, 4, #[0, 0, 0,
    1, 0, 0]⟩, ⟨6, 5879, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5879, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6,
    5879, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5879, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5879, 0, 5, #[0,
    0, 0, 0, 1, 0]⟩, ⟨6, 5879, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5879, 0, 5, #[0, 0, 1, 0, 0, 0]⟩,
    ⟨6, 5879, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5879, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5879, 0, 7,
    #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5879, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5879, 0, 7, #[0, 0, 0, 0, 1,
    0]⟩, ⟨6, 5879, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5879, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5879,
    0, 7, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5879, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5879, 0, 9, #[0, 0, 0,
    0, 0, 1]⟩, ⟨6, 5879, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5879, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6,
    5879, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5879, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5879, 0, 10, #[
    0, 0, 0, 0, 0, 0]⟩, ⟨6, 5879, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5879, 0, 10, #[0, 0, 0, 0, 1,
    0]⟩, ⟨6, 5879, 0, 10, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5879, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5879,
    0, 10, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5879, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5879, 4, 4, #[0, 0,
    0, 0, 0, 0]⟩, ⟨6, 5879, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5879, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨
    6, 5879, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5879, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5879, 4, 5,
    #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5879, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5879, 4, 5, #[0, 0, 0, 0, 1,
    0]⟩, ⟨6, 5879, 4, 5, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5879, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5879,
    4, 5, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5879, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5879, 4, 7, #[0, 0, 0,
    0, 0, 1]⟩, ⟨6, 5879, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5879, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, ⟨6,
    5879, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5879, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5879, 5, 5, #[0,
    0, 0, 0, 0, 0]⟩, ⟨6, 5879, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5879, 5, 5, #[0, 0, 0, 0, 1, 0]⟩,
    ⟨6, 5879, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5879, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5879, 5, 5,
    #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5879, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5879, 5, 6, #[0, 0, 0, 0, 0,
    1]⟩, ⟨6, 5879, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5879, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5879,
    5, 6, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5879, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5879, 5, 7, #[0, 0, 0,
    0, 0, 0]⟩, ⟨6, 5879, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5879, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, ⟨6,
    5879, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5879, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5879, 5, 7, #[0,
    1, 0, 0, 0, 0]⟩, ⟨6, 5879, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5879, 5, 12, #[0, 0, 0, 0, 0, 0]
    ⟩, ⟨6, 5879, 5, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5879, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5879,
    5, 12, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5879, 5, 12, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5879, 5, 12, #[1, 0,
    0, 0, 0, 0]⟩, ⟨6, 5879, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5879, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, ⟨
    6, 5879, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5879, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5879, 7, 7,
    #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5879, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5879, 7, 10, #[0, 0, 0, 0,
    0, 0]⟩, ⟨6, 5879, 7, 10, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5879, 7, 10, #[0, 0, 0, 0, 1, 0]⟩, ⟨6,
    5879, 7, 10, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5879, 7, 10, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5879, 7, 10,
    #[1, 0, 0, 0, 0, 0]⟩]
theorem group6_5879_valid : ∀ k ∈ group6Mask5879, ∃ K, serialize K = k :=
  sharedTargetsWithActionsOK_sound (5879 : ActiveMask 4) (ReplayMin.Minimum6.minimum _ (by
    decide +kernel)) ReplayCompact.Counts6.actions122 ReplayCompact.Counts6.actionsOK122 _ (by
    decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 12137. -/
noncomputable def v12137 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 0 ⟨6, 5879, 0, 0, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12138. -/
noncomputable def v12138 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 1 ⟨6, 5879, 0, 0, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12139. -/
noncomputable def v12139 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 2 ⟨6, 5879, 0, 0, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12140. -/
noncomputable def v12140 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 3 ⟨6, 5879, 0, 0, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12141. -/
noncomputable def v12141 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 4 ⟨6, 5879, 0, 0, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12142. -/
noncomputable def v12142 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 5 ⟨6, 5879, 0, 0, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12143. -/
noncomputable def v12143 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 6 ⟨6, 5879, 0, 1, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12144. -/
noncomputable def v12144 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 7 ⟨6, 5879, 0, 1, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12145. -/
noncomputable def v12145 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 8 ⟨6, 5879, 0, 1, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12146. -/
noncomputable def v12146 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 9 ⟨6, 5879, 0, 1, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12147. -/
noncomputable def v12147 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 10 ⟨6, 5879, 0, 1, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12148. -/
noncomputable def v12148 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 11 ⟨6, 5879, 0, 1, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12149. -/
noncomputable def v12149 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 12 ⟨6, 5879, 0, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12150. -/
noncomputable def v12150 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 13 ⟨6, 5879, 0, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12151. -/
noncomputable def v12151 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 14 ⟨6, 5879, 0, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12152. -/
noncomputable def v12152 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 15 ⟨6, 5879, 0, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12153. -/
noncomputable def v12153 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 16 ⟨6, 5879, 0, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12154. -/
noncomputable def v12154 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 17 ⟨6, 5879, 0, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12155. -/
noncomputable def v12155 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 18 ⟨6, 5879, 0, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12156. -/
noncomputable def v12156 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 19 ⟨6, 5879, 0, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12157. -/
noncomputable def v12157 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 20 ⟨6, 5879, 0, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12158. -/
noncomputable def v12158 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 21 ⟨6, 5879, 0, 5, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12159. -/
noncomputable def v12159 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 22 ⟨6, 5879, 0, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12160. -/
noncomputable def v12160 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 23 ⟨6, 5879, 0, 5, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12161. -/
noncomputable def v12161 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 24 ⟨6, 5879, 0, 5, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12162. -/
noncomputable def v12162 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 25 ⟨6, 5879, 0, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12163. -/
noncomputable def v12163 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 26 ⟨6, 5879, 0, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12164. -/
noncomputable def v12164 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 27 ⟨6, 5879, 0, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12165. -/
noncomputable def v12165 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 28 ⟨6, 5879, 0, 7, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12166. -/
noncomputable def v12166 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 29 ⟨6, 5879, 0, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12167. -/
noncomputable def v12167 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 30 ⟨6, 5879, 0, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12168. -/
noncomputable def v12168 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 31 ⟨6, 5879, 0, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12169. -/
noncomputable def v12169 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 32 ⟨6, 5879, 0, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12170. -/
noncomputable def v12170 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 33 ⟨6, 5879, 0, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12171. -/
noncomputable def v12171 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 34 ⟨6, 5879, 0, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12172. -/
noncomputable def v12172 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 35 ⟨6, 5879, 0, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12173. -/
noncomputable def v12173 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 36 ⟨6, 5879, 0, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12174. -/
noncomputable def v12174 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 37 ⟨6, 5879, 0, 10, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12175. -/
noncomputable def v12175 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 38 ⟨6, 5879, 0, 10, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12176. -/
noncomputable def v12176 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 39 ⟨6, 5879, 0, 10, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12177. -/
noncomputable def v12177 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 40 ⟨6, 5879, 0, 10, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12178. -/
noncomputable def v12178 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 41 ⟨6, 5879, 0, 10, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12179. -/
noncomputable def v12179 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 42 ⟨6, 5879, 0, 10, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12180. -/
noncomputable def v12180 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 43 ⟨6, 5879, 0, 10, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12181. -/
noncomputable def v12181 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 44 ⟨6, 5879, 4, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12182. -/
noncomputable def v12182 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 45 ⟨6, 5879, 4, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12183. -/
noncomputable def v12183 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 46 ⟨6, 5879, 4, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12184. -/
noncomputable def v12184 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 47 ⟨6, 5879, 4, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12185. -/
noncomputable def v12185 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 48 ⟨6, 5879, 4, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12186. -/
noncomputable def v12186 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 49 ⟨6, 5879, 4, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12187. -/
noncomputable def v12187 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 50 ⟨6, 5879, 4, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12188. -/
noncomputable def v12188 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 51 ⟨6, 5879, 4, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12189. -/
noncomputable def v12189 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 52 ⟨6, 5879, 4, 5, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12190. -/
noncomputable def v12190 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 53 ⟨6, 5879, 4, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12191. -/
noncomputable def v12191 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 54 ⟨6, 5879, 4, 5, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12192. -/
noncomputable def v12192 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 55 ⟨6, 5879, 4, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12193. -/
noncomputable def v12193 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 56 ⟨6, 5879, 4, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12194. -/
noncomputable def v12194 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 57 ⟨6, 5879, 4, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12195. -/
noncomputable def v12195 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 58 ⟨6, 5879, 4, 7, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12196. -/
noncomputable def v12196 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 59 ⟨6, 5879, 4, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12197. -/
noncomputable def v12197 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 60 ⟨6, 5879, 4, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12198. -/
noncomputable def v12198 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 61 ⟨6, 5879, 5, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12199. -/
noncomputable def v12199 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 62 ⟨6, 5879, 5, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12200. -/
noncomputable def v12200 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 63 ⟨6, 5879, 5, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12201. -/
noncomputable def v12201 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 64 ⟨6, 5879, 5, 5, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12202. -/
noncomputable def v12202 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 65 ⟨6, 5879, 5, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12203. -/
noncomputable def v12203 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 66 ⟨6, 5879, 5, 5, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12204. -/
noncomputable def v12204 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 67 ⟨6, 5879, 5, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12205. -/
noncomputable def v12205 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 68 ⟨6, 5879, 5, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12206. -/
noncomputable def v12206 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 69 ⟨6, 5879, 5, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12207. -/
noncomputable def v12207 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 70 ⟨6, 5879, 5, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12208. -/
noncomputable def v12208 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 71 ⟨6, 5879, 5, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12209. -/
noncomputable def v12209 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 72 ⟨6, 5879, 5, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12210. -/
noncomputable def v12210 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 73 ⟨6, 5879, 5, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12211. -/
noncomputable def v12211 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 74 ⟨6, 5879, 5, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12212. -/
noncomputable def v12212 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 75 ⟨6, 5879, 5, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12213. -/
noncomputable def v12213 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 76 ⟨6, 5879, 5, 7, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12214. -/
noncomputable def v12214 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 77 ⟨6, 5879, 5, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12215. -/
noncomputable def v12215 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 78 ⟨6, 5879, 5, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12216. -/
noncomputable def v12216 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 79 ⟨6, 5879, 5, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12217. -/
noncomputable def v12217 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 80 ⟨6, 5879, 5, 12, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12218. -/
noncomputable def v12218 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 81 ⟨6, 5879, 5, 12, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12219. -/
noncomputable def v12219 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 82 ⟨6, 5879, 5, 12, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12220. -/
noncomputable def v12220 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 83 ⟨6, 5879, 5, 12, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12221. -/
noncomputable def v12221 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 84 ⟨6, 5879, 5, 12, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12222. -/
noncomputable def v12222 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 85 ⟨6, 5879, 5, 12, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12223. -/
noncomputable def v12223 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 86 ⟨6, 5879, 7, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12224. -/
noncomputable def v12224 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 87 ⟨6, 5879, 7, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12225. -/
noncomputable def v12225 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 88 ⟨6, 5879, 7, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12226. -/
noncomputable def v12226 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 89 ⟨6, 5879, 7, 7, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12227. -/
noncomputable def v12227 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 90 ⟨6, 5879, 7, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12228. -/
noncomputable def v12228 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 91 ⟨6, 5879, 7, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12229. -/
noncomputable def v12229 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 92 ⟨6, 5879, 7, 10, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12230. -/
noncomputable def v12230 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 93 ⟨6, 5879, 7, 10, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12231. -/
noncomputable def v12231 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 94 ⟨6, 5879, 7, 10, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12232. -/
noncomputable def v12232 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 95 ⟨6, 5879, 7, 10, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12233. -/
noncomputable def v12233 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 96 ⟨6, 5879, 7, 10, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12234. -/
noncomputable def v12234 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5879 group6_5879_valid 97 ⟨6, 5879, 7, 10, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 6 active vertices and adjacency mask 5887. -/
noncomputable def group6Mask5887 : List PatternKey := [⟨6, 5887, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    5887, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5887, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5887, 0, 0, #[0,
    1, 0, 0, 0, 0]⟩, ⟨6, 5887, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5887, 0, 1, #[0, 0, 0, 0, 0, 0]⟩,
    ⟨6, 5887, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5887, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5887, 0, 1,
    #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5887, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5887, 0, 4, #[0, 0, 0, 0, 0,
    0]⟩, ⟨6, 5887, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5887, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5887,
    0, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5887, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5887, 0, 5, #[0, 0, 0,
    0, 0, 0]⟩, ⟨6, 5887, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5887, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, ⟨6,
    5887, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5887, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5887, 0, 5, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 5887, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5887, 0, 9, #[0, 0, 0, 0, 0, 1]⟩,
    ⟨6, 5887, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5887, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5887, 0, 9,
    #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5887, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5887, 4, 4, #[0, 0, 0, 0, 0,
    0]⟩, ⟨6, 5887, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5887, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5887,
    4, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5887, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5887, 4, 5, #[0, 0, 0,
    0, 0, 1]⟩, ⟨6, 5887, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5887, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6,
    5887, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5887, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5887, 5, 5, #[0,
    0, 0, 0, 0, 1]⟩, ⟨6, 5887, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5887, 5, 5, #[0, 0, 1, 0, 0, 0]⟩,
    ⟨6, 5887, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5887, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5887, 5, 6,
    #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5887, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5887, 5, 6, #[0, 0, 0, 1, 0,
    0]⟩, ⟨6, 5887, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5887, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5887,
    5, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5887, 5, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5887, 5, 12, #[0, 0,
    0, 0, 1, 0]⟩, ⟨6, 5887, 5, 12, #[1, 0, 0, 0, 0, 0]⟩]
theorem group6_5887_valid : ∀ k ∈ group6Mask5887, ∃ K, serialize K = k :=
  sharedTargetsWithActionsOK_sound (5887 : ActiveMask 4) (ReplayMin.Minimum6.minimum _ (by
    decide +kernel)) ReplayCompact.Counts6.actions123 ReplayCompact.Counts6.actionsOK123 _ (by
    decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 12235. -/
noncomputable def v12235 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5887 group6_5887_valid 0 ⟨6, 5887, 0, 0, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12236. -/
noncomputable def v12236 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5887 group6_5887_valid 1 ⟨6, 5887, 0, 0, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12237. -/
noncomputable def v12237 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5887 group6_5887_valid 2 ⟨6, 5887, 0, 0, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12238. -/
noncomputable def v12238 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5887 group6_5887_valid 3 ⟨6, 5887, 0, 0, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12239. -/
noncomputable def v12239 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5887 group6_5887_valid 4 ⟨6, 5887, 0, 0, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12240. -/
noncomputable def v12240 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5887 group6_5887_valid 5 ⟨6, 5887, 0, 1, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12241. -/
noncomputable def v12241 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5887 group6_5887_valid 6 ⟨6, 5887, 0, 1, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12242. -/
noncomputable def v12242 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5887 group6_5887_valid 7 ⟨6, 5887, 0, 1, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12243. -/
noncomputable def v12243 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5887 group6_5887_valid 8 ⟨6, 5887, 0, 1, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12244. -/
noncomputable def v12244 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5887 group6_5887_valid 9 ⟨6, 5887, 0, 1, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12245. -/
noncomputable def v12245 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5887 group6_5887_valid 10 ⟨6, 5887, 0, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12246. -/
noncomputable def v12246 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5887 group6_5887_valid 11 ⟨6, 5887, 0, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12247. -/
noncomputable def v12247 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5887 group6_5887_valid 12 ⟨6, 5887, 0, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12248. -/
noncomputable def v12248 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5887 group6_5887_valid 13 ⟨6, 5887, 0, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12249. -/
noncomputable def v12249 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5887 group6_5887_valid 14 ⟨6, 5887, 0, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12250. -/
noncomputable def v12250 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5887 group6_5887_valid 15 ⟨6, 5887, 0, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12251. -/
noncomputable def v12251 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5887 group6_5887_valid 16 ⟨6, 5887, 0, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12252. -/
noncomputable def v12252 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5887 group6_5887_valid 17 ⟨6, 5887, 0, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12253. -/
noncomputable def v12253 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5887 group6_5887_valid 18 ⟨6, 5887, 0, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12254. -/
noncomputable def v12254 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5887 group6_5887_valid 19 ⟨6, 5887, 0, 5, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12255. -/
noncomputable def v12255 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5887 group6_5887_valid 20 ⟨6, 5887, 0, 5, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12256. -/
noncomputable def v12256 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5887 group6_5887_valid 21 ⟨6, 5887, 0, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12257. -/
noncomputable def v12257 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5887 group6_5887_valid 22 ⟨6, 5887, 0, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12258. -/
noncomputable def v12258 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5887 group6_5887_valid 23 ⟨6, 5887, 0, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12259. -/
noncomputable def v12259 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5887 group6_5887_valid 24 ⟨6, 5887, 0, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12260. -/
noncomputable def v12260 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5887 group6_5887_valid 25 ⟨6, 5887, 0, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12261. -/
noncomputable def v12261 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5887 group6_5887_valid 26 ⟨6, 5887, 0, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12262. -/
noncomputable def v12262 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5887 group6_5887_valid 27 ⟨6, 5887, 4, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12263. -/
noncomputable def v12263 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5887 group6_5887_valid 28 ⟨6, 5887, 4, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12264. -/
noncomputable def v12264 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5887 group6_5887_valid 29 ⟨6, 5887, 4, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12265. -/
noncomputable def v12265 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5887 group6_5887_valid 30 ⟨6, 5887, 4, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12266. -/
noncomputable def v12266 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5887 group6_5887_valid 31 ⟨6, 5887, 4, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12267. -/
noncomputable def v12267 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5887 group6_5887_valid 32 ⟨6, 5887, 4, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12268. -/
noncomputable def v12268 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5887 group6_5887_valid 33 ⟨6, 5887, 4, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12269. -/
noncomputable def v12269 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5887 group6_5887_valid 34 ⟨6, 5887, 4, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12270. -/
noncomputable def v12270 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5887 group6_5887_valid 35 ⟨6, 5887, 4, 5, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12271. -/
noncomputable def v12271 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5887 group6_5887_valid 36 ⟨6, 5887, 5, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12272. -/
noncomputable def v12272 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5887 group6_5887_valid 37 ⟨6, 5887, 5, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12273. -/
noncomputable def v12273 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5887 group6_5887_valid 38 ⟨6, 5887, 5, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12274. -/
noncomputable def v12274 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5887 group6_5887_valid 39 ⟨6, 5887, 5, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12275. -/
noncomputable def v12275 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5887 group6_5887_valid 40 ⟨6, 5887, 5, 5, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12276. -/
noncomputable def v12276 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5887 group6_5887_valid 41 ⟨6, 5887, 5, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12277. -/
noncomputable def v12277 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5887 group6_5887_valid 42 ⟨6, 5887, 5, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12278. -/
noncomputable def v12278 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5887 group6_5887_valid 43 ⟨6, 5887, 5, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12279. -/
noncomputable def v12279 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5887 group6_5887_valid 44 ⟨6, 5887, 5, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12280. -/
noncomputable def v12280 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5887 group6_5887_valid 45 ⟨6, 5887, 5, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12281. -/
noncomputable def v12281 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5887 group6_5887_valid 46 ⟨6, 5887, 5, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12282. -/
noncomputable def v12282 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5887 group6_5887_valid 47 ⟨6, 5887, 5, 12, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12283. -/
noncomputable def v12283 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5887 group6_5887_valid 48 ⟨6, 5887, 5, 12, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12284. -/
noncomputable def v12284 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5887 group6_5887_valid 49 ⟨6, 5887, 5, 12, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 12285. -/
noncomputable def v12285 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask5887 group6_5887_valid 50 ⟨6, 5887, 5, 12, #[1, 0, 0, 0, 0,
    0]⟩ rfl
end EN.Certificate.SharedKeys
