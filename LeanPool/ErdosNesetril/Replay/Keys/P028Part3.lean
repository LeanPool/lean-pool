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
/-- The canonical keys on 6 active vertices and adjacency mask 8191. -/
noncomputable def group6Mask8191 : List PatternKey := [⟨6, 8191, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    8191, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8191, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8191, 0, 0, #[0,
    0, 1, 0, 0, 0]⟩, ⟨6, 8191, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 8191, 0, 1, #[0, 0, 0, 0, 0, 0]⟩,
    ⟨6, 8191, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8191, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8191, 0, 1,
    #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 8191, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 8191, 0, 2, #[0, 0, 0, 0, 0,
    0]⟩, ⟨6, 8191, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8191, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8191,
    0, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 8191, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 8191, 0, 2, #[0, 1, 0,
    0, 0, 0]⟩, ⟨6, 8191, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 8191, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    8191, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8191, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8191, 0, 4, #[0,
    0, 1, 0, 0, 0]⟩, ⟨6, 8191, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 8191, 0, 4, #[1, 0, 0, 0, 0, 0]⟩,
    ⟨6, 8191, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8191, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8191, 0, 9,
    #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8191, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 8191, 0, 9, #[0, 0, 1, 0, 0,
    0]⟩, ⟨6, 8191, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 8191, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8191,
    0, 11, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8191, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8191, 0, 11, #[0, 0,
    1, 0, 0, 0]⟩, ⟨6, 8191, 0, 11, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 8191, 0, 12, #[0, 0, 0, 0, 0, 0]⟩,
    ⟨6, 8191, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8191, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8191, 0,
    12, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 8191, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 8191, 2, 2, #[0, 0, 0,
    0, 0, 0]⟩, ⟨6, 8191, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8191, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, ⟨6,
    8191, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 8191, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 8191, 2, 2, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 8191, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8191, 2, 3, #[0, 0, 0, 0, 0, 1]⟩,
    ⟨6, 8191, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8191, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 8191, 2, 3,
    #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 8191, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8191, 2, 4, #[0, 0, 0, 0, 0,
    1]⟩, ⟨6, 8191, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8191, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 8191,
    2, 4, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 8191, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 8191, 2, 6, #[0, 0, 0,
    0, 0, 0]⟩, ⟨6, 8191, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8191, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, ⟨6,
    8191, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 8191, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 8191, 2, 6, #[0,
    1, 0, 0, 0, 0]⟩, ⟨6, 8191, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8191, 2, 7, #[0, 0, 0, 0, 0, 1]⟩,
    ⟨6, 8191, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8191, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 8191, 2, 7,
    #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 8191, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8191, 2, 8, #[0, 0, 0, 0, 0,
    1]⟩, ⟨6, 8191, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8191, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 8191,
    2, 8, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 8191, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 8191, 2, 8, #[1, 0, 0,
    0, 0, 0]⟩, ⟨6, 8191, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8191, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6,
    8191, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8191, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 8191, 2, 12,
    #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 8191, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 8191, 4, 4, #[0, 0, 0, 0,
    0, 0]⟩, ⟨6, 8191, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8191, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6,
    8191, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 8191, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 8191, 4, 8, #[0,
    0, 0, 0, 0, 0]⟩, ⟨6, 8191, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8191, 4, 8, #[0, 0, 0, 0, 1, 0]⟩,
    ⟨6, 8191, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 8191, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 8191, 4, 12,
    #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8191, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8191, 4, 12, #[0, 0, 0, 0,
    1, 0]⟩, ⟨6, 8191, 4, 12, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 8191, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, ⟨6,
    8191, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8191, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8191, 12,
    12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8191, 12, 12, #[0, 0, 1, 0, 0, 0]⟩]
theorem group6_8191_valid : ∀ k ∈ group6Mask8191, ∃ K, serialize K = k :=
  sharedTargetsWithActionsOK_sound (8191 : ActiveMask 4) (ReplayMin.Minimum6.minimum _ (by
    decide +kernel)) ReplayCompact.Counts6.actions151 ReplayCompact.Counts6.actionsOK151 _ (by
    decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 15699. -/
noncomputable def v15699 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 0 ⟨6, 8191, 0, 0, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15700. -/
noncomputable def v15700 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 1 ⟨6, 8191, 0, 0, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15701. -/
noncomputable def v15701 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 2 ⟨6, 8191, 0, 0, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15702. -/
noncomputable def v15702 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 3 ⟨6, 8191, 0, 0, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15703. -/
noncomputable def v15703 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 4 ⟨6, 8191, 0, 0, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15704. -/
noncomputable def v15704 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 5 ⟨6, 8191, 0, 1, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15705. -/
noncomputable def v15705 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 6 ⟨6, 8191, 0, 1, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15706. -/
noncomputable def v15706 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 7 ⟨6, 8191, 0, 1, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15707. -/
noncomputable def v15707 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 8 ⟨6, 8191, 0, 1, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15708. -/
noncomputable def v15708 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 9 ⟨6, 8191, 0, 1, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15709. -/
noncomputable def v15709 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 10 ⟨6, 8191, 0, 2, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15710. -/
noncomputable def v15710 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 11 ⟨6, 8191, 0, 2, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15711. -/
noncomputable def v15711 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 12 ⟨6, 8191, 0, 2, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15712. -/
noncomputable def v15712 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 13 ⟨6, 8191, 0, 2, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15713. -/
noncomputable def v15713 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 14 ⟨6, 8191, 0, 2, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15714. -/
noncomputable def v15714 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 15 ⟨6, 8191, 0, 2, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15715. -/
noncomputable def v15715 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 16 ⟨6, 8191, 0, 2, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15716. -/
noncomputable def v15716 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 17 ⟨6, 8191, 0, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15717. -/
noncomputable def v15717 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 18 ⟨6, 8191, 0, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15718. -/
noncomputable def v15718 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 19 ⟨6, 8191, 0, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15719. -/
noncomputable def v15719 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 20 ⟨6, 8191, 0, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15720. -/
noncomputable def v15720 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 21 ⟨6, 8191, 0, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15721. -/
noncomputable def v15721 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 22 ⟨6, 8191, 0, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15722. -/
noncomputable def v15722 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 23 ⟨6, 8191, 0, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15723. -/
noncomputable def v15723 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 24 ⟨6, 8191, 0, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15724. -/
noncomputable def v15724 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 25 ⟨6, 8191, 0, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15725. -/
noncomputable def v15725 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 26 ⟨6, 8191, 0, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15726. -/
noncomputable def v15726 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 27 ⟨6, 8191, 0, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15727. -/
noncomputable def v15727 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 28 ⟨6, 8191, 0, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15728. -/
noncomputable def v15728 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 29 ⟨6, 8191, 0, 11, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15729. -/
noncomputable def v15729 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 30 ⟨6, 8191, 0, 11, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15730. -/
noncomputable def v15730 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 31 ⟨6, 8191, 0, 11, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15731. -/
noncomputable def v15731 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 32 ⟨6, 8191, 0, 11, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15732. -/
noncomputable def v15732 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 33 ⟨6, 8191, 0, 11, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15733. -/
noncomputable def v15733 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 34 ⟨6, 8191, 0, 12, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15734. -/
noncomputable def v15734 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 35 ⟨6, 8191, 0, 12, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15735. -/
noncomputable def v15735 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 36 ⟨6, 8191, 0, 12, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15736. -/
noncomputable def v15736 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 37 ⟨6, 8191, 0, 12, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15737. -/
noncomputable def v15737 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 38 ⟨6, 8191, 0, 12, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15738. -/
noncomputable def v15738 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 39 ⟨6, 8191, 2, 2, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15739. -/
noncomputable def v15739 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 40 ⟨6, 8191, 2, 2, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15740. -/
noncomputable def v15740 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 41 ⟨6, 8191, 2, 2, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15741. -/
noncomputable def v15741 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 42 ⟨6, 8191, 2, 2, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15742. -/
noncomputable def v15742 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 43 ⟨6, 8191, 2, 2, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15743. -/
noncomputable def v15743 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 44 ⟨6, 8191, 2, 2, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15744. -/
noncomputable def v15744 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 45 ⟨6, 8191, 2, 3, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15745. -/
noncomputable def v15745 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 46 ⟨6, 8191, 2, 3, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15746. -/
noncomputable def v15746 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 47 ⟨6, 8191, 2, 3, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15747. -/
noncomputable def v15747 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 48 ⟨6, 8191, 2, 3, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15748. -/
noncomputable def v15748 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 49 ⟨6, 8191, 2, 3, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15749. -/
noncomputable def v15749 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 50 ⟨6, 8191, 2, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15750. -/
noncomputable def v15750 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 51 ⟨6, 8191, 2, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15751. -/
noncomputable def v15751 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 52 ⟨6, 8191, 2, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15752. -/
noncomputable def v15752 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 53 ⟨6, 8191, 2, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15753. -/
noncomputable def v15753 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 54 ⟨6, 8191, 2, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15754. -/
noncomputable def v15754 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 55 ⟨6, 8191, 2, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15755. -/
noncomputable def v15755 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 56 ⟨6, 8191, 2, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15756. -/
noncomputable def v15756 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 57 ⟨6, 8191, 2, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15757. -/
noncomputable def v15757 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 58 ⟨6, 8191, 2, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15758. -/
noncomputable def v15758 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 59 ⟨6, 8191, 2, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15759. -/
noncomputable def v15759 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 60 ⟨6, 8191, 2, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15760. -/
noncomputable def v15760 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 61 ⟨6, 8191, 2, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15761. -/
noncomputable def v15761 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 62 ⟨6, 8191, 2, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15762. -/
noncomputable def v15762 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 63 ⟨6, 8191, 2, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15763. -/
noncomputable def v15763 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 64 ⟨6, 8191, 2, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15764. -/
noncomputable def v15764 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 65 ⟨6, 8191, 2, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15765. -/
noncomputable def v15765 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 66 ⟨6, 8191, 2, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15766. -/
noncomputable def v15766 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 67 ⟨6, 8191, 2, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15767. -/
noncomputable def v15767 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 68 ⟨6, 8191, 2, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15768. -/
noncomputable def v15768 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 69 ⟨6, 8191, 2, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15769. -/
noncomputable def v15769 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 70 ⟨6, 8191, 2, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15770. -/
noncomputable def v15770 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 71 ⟨6, 8191, 2, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15771. -/
noncomputable def v15771 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 72 ⟨6, 8191, 2, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15772. -/
noncomputable def v15772 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 73 ⟨6, 8191, 2, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15773. -/
noncomputable def v15773 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 74 ⟨6, 8191, 2, 12, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15774. -/
noncomputable def v15774 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 75 ⟨6, 8191, 2, 12, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15775. -/
noncomputable def v15775 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 76 ⟨6, 8191, 2, 12, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15776. -/
noncomputable def v15776 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 77 ⟨6, 8191, 2, 12, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15777. -/
noncomputable def v15777 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 78 ⟨6, 8191, 2, 12, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15778. -/
noncomputable def v15778 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 79 ⟨6, 8191, 2, 12, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15779. -/
noncomputable def v15779 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 80 ⟨6, 8191, 4, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15780. -/
noncomputable def v15780 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 81 ⟨6, 8191, 4, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15781. -/
noncomputable def v15781 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 82 ⟨6, 8191, 4, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15782. -/
noncomputable def v15782 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 83 ⟨6, 8191, 4, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15783. -/
noncomputable def v15783 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 84 ⟨6, 8191, 4, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15784. -/
noncomputable def v15784 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 85 ⟨6, 8191, 4, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15785. -/
noncomputable def v15785 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 86 ⟨6, 8191, 4, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15786. -/
noncomputable def v15786 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 87 ⟨6, 8191, 4, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15787. -/
noncomputable def v15787 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 88 ⟨6, 8191, 4, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15788. -/
noncomputable def v15788 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 89 ⟨6, 8191, 4, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15789. -/
noncomputable def v15789 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 90 ⟨6, 8191, 4, 12, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15790. -/
noncomputable def v15790 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 91 ⟨6, 8191, 4, 12, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15791. -/
noncomputable def v15791 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 92 ⟨6, 8191, 4, 12, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15792. -/
noncomputable def v15792 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 93 ⟨6, 8191, 4, 12, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15793. -/
noncomputable def v15793 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 94 ⟨6, 8191, 4, 12, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15794. -/
noncomputable def v15794 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 95 ⟨6, 8191, 12, 12, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15795. -/
noncomputable def v15795 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 96 ⟨6, 8191, 12, 12, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15796. -/
noncomputable def v15796 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 97 ⟨6, 8191, 12, 12, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15797. -/
noncomputable def v15797 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8191 group6_8191_valid 98 ⟨6, 8191, 12, 12, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The canonical keys on 6 active vertices and adjacency mask 15870. -/
noncomputable def group6Mask15870 : List PatternKey := [⟨6, 15870, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    15870, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 15870, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 15870, 1, 1,
    #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 15870, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 15870, 1, 2, #[0, 0, 0, 0,
    0, 1]⟩, ⟨6, 15870, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 15870, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, ⟨6,
    15870, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 15870, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 15870, 1, 3,
    #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 15870, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 15870, 1, 3, #[0, 1, 0, 0,
    0, 0]⟩, ⟨6, 15870, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 15870, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    15870, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 15870, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 15870, 1, 7,
    #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 15870, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 15870, 1, 7, #[0, 0, 0, 0,
    1, 0]⟩, ⟨6, 15870, 1, 7, #[0, 1, 0, 0, 0, 0]⟩]
theorem group6_15870_valid : ∀ k ∈ group6Mask15870, ∃ K, serialize K = k :=
  sharedTargetsWithActionsOK_sound (15870 : ActiveMask 4) (ReplayMin.Minimum6.minimum _ (by
    decide +kernel)) ReplayCompact.Counts6.actions152 ReplayCompact.Counts6.actionsOK152 _ (by
    decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 15798. -/
noncomputable def v15798 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15870 group6_15870_valid 0 ⟨6, 15870, 1, 1, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15799. -/
noncomputable def v15799 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15870 group6_15870_valid 1 ⟨6, 15870, 1, 1, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15800. -/
noncomputable def v15800 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15870 group6_15870_valid 2 ⟨6, 15870, 1, 1, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15801. -/
noncomputable def v15801 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15870 group6_15870_valid 3 ⟨6, 15870, 1, 1, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15802. -/
noncomputable def v15802 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15870 group6_15870_valid 4 ⟨6, 15870, 1, 2, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15803. -/
noncomputable def v15803 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15870 group6_15870_valid 5 ⟨6, 15870, 1, 2, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15804. -/
noncomputable def v15804 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15870 group6_15870_valid 6 ⟨6, 15870, 1, 2, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15805. -/
noncomputable def v15805 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15870 group6_15870_valid 7 ⟨6, 15870, 1, 2, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15806. -/
noncomputable def v15806 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15870 group6_15870_valid 8 ⟨6, 15870, 1, 2, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15807. -/
noncomputable def v15807 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15870 group6_15870_valid 9 ⟨6, 15870, 1, 3, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15808. -/
noncomputable def v15808 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15870 group6_15870_valid 10 ⟨6, 15870, 1, 3, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15809. -/
noncomputable def v15809 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15870 group6_15870_valid 11 ⟨6, 15870, 1, 3, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15810. -/
noncomputable def v15810 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15870 group6_15870_valid 12 ⟨6, 15870, 1, 3, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15811. -/
noncomputable def v15811 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15870 group6_15870_valid 13 ⟨6, 15870, 1, 3, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15812. -/
noncomputable def v15812 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15870 group6_15870_valid 14 ⟨6, 15870, 1, 6, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15813. -/
noncomputable def v15813 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15870 group6_15870_valid 15 ⟨6, 15870, 1, 6, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15814. -/
noncomputable def v15814 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15870 group6_15870_valid 16 ⟨6, 15870, 1, 6, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15815. -/
noncomputable def v15815 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15870 group6_15870_valid 17 ⟨6, 15870, 1, 7, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15816. -/
noncomputable def v15816 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15870 group6_15870_valid 18 ⟨6, 15870, 1, 7, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15817. -/
noncomputable def v15817 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15870 group6_15870_valid 19 ⟨6, 15870, 1, 7, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15818. -/
noncomputable def v15818 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15870 group6_15870_valid 20 ⟨6, 15870, 1, 7, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
end EN.Certificate.SharedKeys
