/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplaySevenTargets

/-! Certify the serialized canonical keys of the patterns used in the replay. -/

@[expose] public section

namespace EN.Certificate.SharedKeys
/-- The canonical keys on 7 active vertices and adjacency mask 114047. -/
noncomputable def group7Mask114047 : List PatternKey := [⟨7, 114047, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 114047, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114047, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114047, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114047, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114047, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114047, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114047, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114047, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114047, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114047, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114047, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114047, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114047, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114047, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114047, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114047, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114047, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114047, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114047, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114047, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114047, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114047, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114047, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114047, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114047, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114047, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114047, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114047, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114047, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114047, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114047, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114047, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114047, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114047, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114047, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114047, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114047, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114047, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114047, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114047, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114047, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114047, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114047, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114047, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114047, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114047, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114047, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114047, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114047, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114047, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114047, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114047, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_114047_valid : ∀ k ∈ group7Mask114047, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (114047 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 39696. -/
noncomputable def v39696 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 0 ⟨7, 114047, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39697. -/
noncomputable def v39697 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 1 ⟨7, 114047, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39698. -/
noncomputable def v39698 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 2 ⟨7, 114047, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39699. -/
noncomputable def v39699 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 3 ⟨7, 114047, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39700. -/
noncomputable def v39700 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 4 ⟨7, 114047, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39701. -/
noncomputable def v39701 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 5 ⟨7, 114047, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39702. -/
noncomputable def v39702 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 6 ⟨7, 114047, 0, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39703. -/
noncomputable def v39703 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 7 ⟨7, 114047, 0, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39704. -/
noncomputable def v39704 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 8 ⟨7, 114047, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39705. -/
noncomputable def v39705 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 9 ⟨7, 114047, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39706. -/
noncomputable def v39706 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 10 ⟨7, 114047, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39707. -/
noncomputable def v39707 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 11 ⟨7, 114047, 0, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39708. -/
noncomputable def v39708 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 12 ⟨7, 114047, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39709. -/
noncomputable def v39709 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 13 ⟨7, 114047, 0, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39710. -/
noncomputable def v39710 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 14 ⟨7, 114047, 1, 1, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39711. -/
noncomputable def v39711 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 15 ⟨7, 114047, 1, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39712. -/
noncomputable def v39712 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 16 ⟨7, 114047, 1, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39713. -/
noncomputable def v39713 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 17 ⟨7, 114047, 1, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39714. -/
noncomputable def v39714 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 18 ⟨7, 114047, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39715. -/
noncomputable def v39715 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 19 ⟨7, 114047, 1, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39716. -/
noncomputable def v39716 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 20 ⟨7, 114047, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39717. -/
noncomputable def v39717 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 21 ⟨7, 114047, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39718. -/
noncomputable def v39718 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 22 ⟨7, 114047, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39719. -/
noncomputable def v39719 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 23 ⟨7, 114047, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39720. -/
noncomputable def v39720 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 24 ⟨7, 114047, 1, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39721. -/
noncomputable def v39721 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 25 ⟨7, 114047, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39722. -/
noncomputable def v39722 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 26 ⟨7, 114047, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39723. -/
noncomputable def v39723 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 27 ⟨7, 114047, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39724. -/
noncomputable def v39724 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 28 ⟨7, 114047, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39725. -/
noncomputable def v39725 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 29 ⟨7, 114047, 2, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39726. -/
noncomputable def v39726 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 30 ⟨7, 114047, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39727. -/
noncomputable def v39727 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 31 ⟨7, 114047, 2, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39728. -/
noncomputable def v39728 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 32 ⟨7, 114047, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39729. -/
noncomputable def v39729 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 33 ⟨7, 114047, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39730. -/
noncomputable def v39730 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 34 ⟨7, 114047, 2, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39731. -/
noncomputable def v39731 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 35 ⟨7, 114047, 2, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39732. -/
noncomputable def v39732 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 36 ⟨7, 114047, 2, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39733. -/
noncomputable def v39733 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 37 ⟨7, 114047, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39734. -/
noncomputable def v39734 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 38 ⟨7, 114047, 2, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39735. -/
noncomputable def v39735 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 39 ⟨7, 114047, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39736. -/
noncomputable def v39736 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 40 ⟨7, 114047, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39737. -/
noncomputable def v39737 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 41 ⟨7, 114047, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39738. -/
noncomputable def v39738 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 42 ⟨7, 114047, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39739. -/
noncomputable def v39739 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 43 ⟨7, 114047, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39740. -/
noncomputable def v39740 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 44 ⟨7, 114047, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39741. -/
noncomputable def v39741 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 45 ⟨7, 114047, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39742. -/
noncomputable def v39742 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 46 ⟨7, 114047, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39743. -/
noncomputable def v39743 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 47 ⟨7, 114047, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39744. -/
noncomputable def v39744 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 48 ⟨7, 114047, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39745. -/
noncomputable def v39745 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 49 ⟨7, 114047, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39746. -/
noncomputable def v39746 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 50 ⟨7, 114047, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39747. -/
noncomputable def v39747 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 51 ⟨7, 114047, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39748. -/
noncomputable def v39748 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 52 ⟨7, 114047, 4, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39749. -/
noncomputable def v39749 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 53 ⟨7, 114047, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39750. -/
noncomputable def v39750 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 54 ⟨7, 114047, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39751. -/
noncomputable def v39751 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 55 ⟨7, 114047, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39752. -/
noncomputable def v39752 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 56 ⟨7, 114047, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39753. -/
noncomputable def v39753 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 57 ⟨7, 114047, 4, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39754. -/
noncomputable def v39754 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 58 ⟨7, 114047, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39755. -/
noncomputable def v39755 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 59 ⟨7, 114047, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39756. -/
noncomputable def v39756 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 60 ⟨7, 114047, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39757. -/
noncomputable def v39757 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 61 ⟨7, 114047, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39758. -/
noncomputable def v39758 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 62 ⟨7, 114047, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39759. -/
noncomputable def v39759 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 63 ⟨7, 114047, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39760. -/
noncomputable def v39760 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 64 ⟨7, 114047, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39761. -/
noncomputable def v39761 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 65 ⟨7, 114047, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39762. -/
noncomputable def v39762 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 66 ⟨7, 114047, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39763. -/
noncomputable def v39763 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 67 ⟨7, 114047, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39764. -/
noncomputable def v39764 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 68 ⟨7, 114047, 5, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39765. -/
noncomputable def v39765 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 69 ⟨7, 114047, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39766. -/
noncomputable def v39766 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 70 ⟨7, 114047, 6, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39767. -/
noncomputable def v39767 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 71 ⟨7, 114047, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39768. -/
noncomputable def v39768 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 72 ⟨7, 114047, 6, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39769. -/
noncomputable def v39769 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 73 ⟨7, 114047, 6, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39770. -/
noncomputable def v39770 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 74 ⟨7, 114047, 6, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39771. -/
noncomputable def v39771 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 75 ⟨7, 114047, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39772. -/
noncomputable def v39772 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 76 ⟨7, 114047, 6, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39773. -/
noncomputable def v39773 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 77 ⟨7, 114047, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39774. -/
noncomputable def v39774 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 78 ⟨7, 114047, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39775. -/
noncomputable def v39775 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 79 ⟨7, 114047, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39776. -/
noncomputable def v39776 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 80 ⟨7, 114047, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39777. -/
noncomputable def v39777 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 81 ⟨7, 114047, 8, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39778. -/
noncomputable def v39778 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 82 ⟨7, 114047, 8, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39779. -/
noncomputable def v39779 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 83 ⟨7, 114047, 8, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39780. -/
noncomputable def v39780 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 84 ⟨7, 114047, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39781. -/
noncomputable def v39781 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 85 ⟨7, 114047, 10, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39782. -/
noncomputable def v39782 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 86 ⟨7, 114047, 10, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39783. -/
noncomputable def v39783 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 87 ⟨7, 114047, 10, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39784. -/
noncomputable def v39784 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 88 ⟨7, 114047, 10, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39785. -/
noncomputable def v39785 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 89 ⟨7, 114047, 10, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39786. -/
noncomputable def v39786 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 90 ⟨7, 114047, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39787. -/
noncomputable def v39787 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 91 ⟨7, 114047, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39788. -/
noncomputable def v39788 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 92 ⟨7, 114047, 11, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39789. -/
noncomputable def v39789 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 93 ⟨7, 114047, 11, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39790. -/
noncomputable def v39790 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 94 ⟨7, 114047, 11, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39791. -/
noncomputable def v39791 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 95 ⟨7, 114047, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39792. -/
noncomputable def v39792 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 96 ⟨7, 114047, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39793. -/
noncomputable def v39793 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 97 ⟨7, 114047, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39794. -/
noncomputable def v39794 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 98 ⟨7, 114047, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39795. -/
noncomputable def v39795 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 99 ⟨7, 114047, 13, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39796. -/
noncomputable def v39796 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 100 ⟨7, 114047, 13, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39797. -/
noncomputable def v39797 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 101 ⟨7, 114047, 13, 16, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39798. -/
noncomputable def v39798 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 102 ⟨7, 114047, 15, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39799. -/
noncomputable def v39799 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 103 ⟨7, 114047, 15, 16, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39800. -/
noncomputable def v39800 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114047 group7_114047_valid 104 ⟨7, 114047, 16, 16, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 114159. -/
noncomputable def group7Mask114159 : List PatternKey := [⟨7, 114159, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 114159, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114159, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114159, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114159, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114159, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114159, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114159, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114159, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114159, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114159, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114159, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114159, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114159, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114159, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114159, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114159, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114159, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114159, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114159, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114159, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114159, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114159, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_114159_valid : ∀ k ∈ group7Mask114159, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (114159 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 39801. -/
noncomputable def v39801 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114159 group7_114159_valid 0 ⟨7, 114159, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39802. -/
noncomputable def v39802 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114159 group7_114159_valid 1 ⟨7, 114159, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39803. -/
noncomputable def v39803 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114159 group7_114159_valid 2 ⟨7, 114159, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39804. -/
noncomputable def v39804 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114159 group7_114159_valid 3 ⟨7, 114159, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39805. -/
noncomputable def v39805 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114159 group7_114159_valid 4 ⟨7, 114159, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39806. -/
noncomputable def v39806 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114159 group7_114159_valid 5 ⟨7, 114159, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39807. -/
noncomputable def v39807 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114159 group7_114159_valid 6 ⟨7, 114159, 0, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39808. -/
noncomputable def v39808 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114159 group7_114159_valid 7 ⟨7, 114159, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39809. -/
noncomputable def v39809 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114159 group7_114159_valid 8 ⟨7, 114159, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39810. -/
noncomputable def v39810 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114159 group7_114159_valid 9 ⟨7, 114159, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39811. -/
noncomputable def v39811 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114159 group7_114159_valid 10 ⟨7, 114159, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39812. -/
noncomputable def v39812 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114159 group7_114159_valid 11 ⟨7, 114159, 1, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39813. -/
noncomputable def v39813 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114159 group7_114159_valid 12 ⟨7, 114159, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39814. -/
noncomputable def v39814 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114159 group7_114159_valid 13 ⟨7, 114159, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39815. -/
noncomputable def v39815 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114159 group7_114159_valid 14 ⟨7, 114159, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39816. -/
noncomputable def v39816 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114159 group7_114159_valid 15 ⟨7, 114159, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39817. -/
noncomputable def v39817 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114159 group7_114159_valid 16 ⟨7, 114159, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39818. -/
noncomputable def v39818 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114159 group7_114159_valid 17 ⟨7, 114159, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39819. -/
noncomputable def v39819 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114159 group7_114159_valid 18 ⟨7, 114159, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39820. -/
noncomputable def v39820 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114159 group7_114159_valid 19 ⟨7, 114159, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39821. -/
noncomputable def v39821 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114159 group7_114159_valid 20 ⟨7, 114159, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39822. -/
noncomputable def v39822 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114159 group7_114159_valid 21 ⟨7, 114159, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39823. -/
noncomputable def v39823 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114159 group7_114159_valid 22 ⟨7, 114159, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 114166. -/
noncomputable def group7Mask114166 : List PatternKey := [⟨7, 114166, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 114166, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114166, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114166, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114166, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114166, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114166, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114166, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114166, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114166, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114166, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114166, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114166, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114166, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114166, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114166, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114166, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114166, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114166, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114166, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114166, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114166, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114166, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114166, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114166, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114166, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114166, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114166, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114166, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114166, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114166, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_114166_valid : ∀ k ∈ group7Mask114166, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (114166 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 39824. -/
noncomputable def v39824 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114166 group7_114166_valid 0 ⟨7, 114166, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39825. -/
noncomputable def v39825 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114166 group7_114166_valid 1 ⟨7, 114166, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39826. -/
noncomputable def v39826 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114166 group7_114166_valid 2 ⟨7, 114166, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39827. -/
noncomputable def v39827 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114166 group7_114166_valid 3 ⟨7, 114166, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39828. -/
noncomputable def v39828 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114166 group7_114166_valid 4 ⟨7, 114166, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39829. -/
noncomputable def v39829 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114166 group7_114166_valid 5 ⟨7, 114166, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39830. -/
noncomputable def v39830 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114166 group7_114166_valid 6 ⟨7, 114166, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39831. -/
noncomputable def v39831 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114166 group7_114166_valid 7 ⟨7, 114166, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39832. -/
noncomputable def v39832 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114166 group7_114166_valid 8 ⟨7, 114166, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39833. -/
noncomputable def v39833 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114166 group7_114166_valid 9 ⟨7, 114166, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39834. -/
noncomputable def v39834 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114166 group7_114166_valid 10 ⟨7, 114166, 1, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39835. -/
noncomputable def v39835 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114166 group7_114166_valid 11 ⟨7, 114166, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39836. -/
noncomputable def v39836 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114166 group7_114166_valid 12 ⟨7, 114166, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39837. -/
noncomputable def v39837 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114166 group7_114166_valid 13 ⟨7, 114166, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39838. -/
noncomputable def v39838 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114166 group7_114166_valid 14 ⟨7, 114166, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39839. -/
noncomputable def v39839 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114166 group7_114166_valid 15 ⟨7, 114166, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39840. -/
noncomputable def v39840 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114166 group7_114166_valid 16 ⟨7, 114166, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39841. -/
noncomputable def v39841 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114166 group7_114166_valid 17 ⟨7, 114166, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39842. -/
noncomputable def v39842 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114166 group7_114166_valid 18 ⟨7, 114166, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39843. -/
noncomputable def v39843 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114166 group7_114166_valid 19 ⟨7, 114166, 4, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39844. -/
noncomputable def v39844 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114166 group7_114166_valid 20 ⟨7, 114166, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39845. -/
noncomputable def v39845 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114166 group7_114166_valid 21 ⟨7, 114166, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39846. -/
noncomputable def v39846 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114166 group7_114166_valid 22 ⟨7, 114166, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39847. -/
noncomputable def v39847 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114166 group7_114166_valid 23 ⟨7, 114166, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39848. -/
noncomputable def v39848 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114166 group7_114166_valid 24 ⟨7, 114166, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39849. -/
noncomputable def v39849 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114166 group7_114166_valid 25 ⟨7, 114166, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39850. -/
noncomputable def v39850 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114166 group7_114166_valid 26 ⟨7, 114166, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39851. -/
noncomputable def v39851 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114166 group7_114166_valid 27 ⟨7, 114166, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39852. -/
noncomputable def v39852 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114166 group7_114166_valid 28 ⟨7, 114166, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39853. -/
noncomputable def v39853 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114166 group7_114166_valid 29 ⟨7, 114166, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39854. -/
noncomputable def v39854 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114166 group7_114166_valid 30 ⟨7, 114166, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 114167. -/
noncomputable def group7Mask114167 : List PatternKey := [⟨7, 114167, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 114167, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114167, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114167, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114167, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114167, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114167, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114167, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114167, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114167, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114167, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114167, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114167, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114167, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114167, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114167, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114167, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114167, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114167, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114167, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114167, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114167, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114167, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114167, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114167, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114167, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114167, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114167, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114167, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114167, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114167, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114167, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114167, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114167, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114167, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114167, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114167, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_114167_valid : ∀ k ∈ group7Mask114167, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (114167 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 39855. -/
noncomputable def v39855 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114167 group7_114167_valid 0 ⟨7, 114167, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39856. -/
noncomputable def v39856 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114167 group7_114167_valid 1 ⟨7, 114167, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39857. -/
noncomputable def v39857 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114167 group7_114167_valid 2 ⟨7, 114167, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39858. -/
noncomputable def v39858 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114167 group7_114167_valid 3 ⟨7, 114167, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39859. -/
noncomputable def v39859 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114167 group7_114167_valid 4 ⟨7, 114167, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39860. -/
noncomputable def v39860 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114167 group7_114167_valid 5 ⟨7, 114167, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39861. -/
noncomputable def v39861 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114167 group7_114167_valid 6 ⟨7, 114167, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39862. -/
noncomputable def v39862 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114167 group7_114167_valid 7 ⟨7, 114167, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39863. -/
noncomputable def v39863 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114167 group7_114167_valid 8 ⟨7, 114167, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39864. -/
noncomputable def v39864 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114167 group7_114167_valid 9 ⟨7, 114167, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39865. -/
noncomputable def v39865 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114167 group7_114167_valid 10 ⟨7, 114167, 1, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39866. -/
noncomputable def v39866 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114167 group7_114167_valid 11 ⟨7, 114167, 1, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39867. -/
noncomputable def v39867 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114167 group7_114167_valid 12 ⟨7, 114167, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39868. -/
noncomputable def v39868 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114167 group7_114167_valid 13 ⟨7, 114167, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39869. -/
noncomputable def v39869 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114167 group7_114167_valid 14 ⟨7, 114167, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39870. -/
noncomputable def v39870 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114167 group7_114167_valid 15 ⟨7, 114167, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39871. -/
noncomputable def v39871 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114167 group7_114167_valid 16 ⟨7, 114167, 1, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39872. -/
noncomputable def v39872 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114167 group7_114167_valid 17 ⟨7, 114167, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39873. -/
noncomputable def v39873 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114167 group7_114167_valid 18 ⟨7, 114167, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39874. -/
noncomputable def v39874 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114167 group7_114167_valid 19 ⟨7, 114167, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39875. -/
noncomputable def v39875 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114167 group7_114167_valid 20 ⟨7, 114167, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39876. -/
noncomputable def v39876 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114167 group7_114167_valid 21 ⟨7, 114167, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39877. -/
noncomputable def v39877 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114167 group7_114167_valid 22 ⟨7, 114167, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39878. -/
noncomputable def v39878 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114167 group7_114167_valid 23 ⟨7, 114167, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39879. -/
noncomputable def v39879 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114167 group7_114167_valid 24 ⟨7, 114167, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39880. -/
noncomputable def v39880 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114167 group7_114167_valid 25 ⟨7, 114167, 4, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39881. -/
noncomputable def v39881 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114167 group7_114167_valid 26 ⟨7, 114167, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39882. -/
noncomputable def v39882 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114167 group7_114167_valid 27 ⟨7, 114167, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39883. -/
noncomputable def v39883 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114167 group7_114167_valid 28 ⟨7, 114167, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39884. -/
noncomputable def v39884 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114167 group7_114167_valid 29 ⟨7, 114167, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39885. -/
noncomputable def v39885 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114167 group7_114167_valid 30 ⟨7, 114167, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39886. -/
noncomputable def v39886 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114167 group7_114167_valid 31 ⟨7, 114167, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39887. -/
noncomputable def v39887 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114167 group7_114167_valid 32 ⟨7, 114167, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39888. -/
noncomputable def v39888 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114167 group7_114167_valid 33 ⟨7, 114167, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39889. -/
noncomputable def v39889 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114167 group7_114167_valid 34 ⟨7, 114167, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39890. -/
noncomputable def v39890 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114167 group7_114167_valid 35 ⟨7, 114167, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39891. -/
noncomputable def v39891 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114167 group7_114167_valid 36 ⟨7, 114167, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 114168. -/
noncomputable def group7Mask114168 : List PatternKey := [⟨7, 114168, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 114168, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114168, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114168, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114168, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114168, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114168, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114168, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114168, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114168, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114168, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114168, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114168, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114168, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114168, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114168, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114168, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114168, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114168, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114168, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114168, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114168, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114168, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114168, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114168, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114168, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114168, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114168, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114168, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114168, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114168, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114168, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114168, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114168, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114168, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114168, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114168, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114168, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114168, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114168, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114168, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114168, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114168, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114168, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114168, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114168, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114168, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114168, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114168, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114168, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114168, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_114168_valid : ∀ k ∈ group7Mask114168, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (114168 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 39892. -/
noncomputable def v39892 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114168 group7_114168_valid 0 ⟨7, 114168, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39893. -/
noncomputable def v39893 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114168 group7_114168_valid 1 ⟨7, 114168, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39894. -/
noncomputable def v39894 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114168 group7_114168_valid 2 ⟨7, 114168, 3, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39895. -/
noncomputable def v39895 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114168 group7_114168_valid 3 ⟨7, 114168, 3, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39896. -/
noncomputable def v39896 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114168 group7_114168_valid 4 ⟨7, 114168, 3, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39897. -/
noncomputable def v39897 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114168 group7_114168_valid 5 ⟨7, 114168, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39898. -/
noncomputable def v39898 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114168 group7_114168_valid 6 ⟨7, 114168, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39899. -/
noncomputable def v39899 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114168 group7_114168_valid 7 ⟨7, 114168, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39900. -/
noncomputable def v39900 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114168 group7_114168_valid 8 ⟨7, 114168, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39901. -/
noncomputable def v39901 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114168 group7_114168_valid 9 ⟨7, 114168, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39902. -/
noncomputable def v39902 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114168 group7_114168_valid 10 ⟨7, 114168, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39903. -/
noncomputable def v39903 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114168 group7_114168_valid 11 ⟨7, 114168, 4, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39904. -/
noncomputable def v39904 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114168 group7_114168_valid 12 ⟨7, 114168, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39905. -/
noncomputable def v39905 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114168 group7_114168_valid 13 ⟨7, 114168, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39906. -/
noncomputable def v39906 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114168 group7_114168_valid 14 ⟨7, 114168, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39907. -/
noncomputable def v39907 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114168 group7_114168_valid 15 ⟨7, 114168, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39908. -/
noncomputable def v39908 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114168 group7_114168_valid 16 ⟨7, 114168, 4, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39909. -/
noncomputable def v39909 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114168 group7_114168_valid 17 ⟨7, 114168, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39910. -/
noncomputable def v39910 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114168 group7_114168_valid 18 ⟨7, 114168, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39911. -/
noncomputable def v39911 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114168 group7_114168_valid 19 ⟨7, 114168, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39912. -/
noncomputable def v39912 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114168 group7_114168_valid 20 ⟨7, 114168, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39913. -/
noncomputable def v39913 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114168 group7_114168_valid 21 ⟨7, 114168, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39914. -/
noncomputable def v39914 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114168 group7_114168_valid 22 ⟨7, 114168, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39915. -/
noncomputable def v39915 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114168 group7_114168_valid 23 ⟨7, 114168, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39916. -/
noncomputable def v39916 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114168 group7_114168_valid 24 ⟨7, 114168, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39917. -/
noncomputable def v39917 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114168 group7_114168_valid 25 ⟨7, 114168, 6, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39918. -/
noncomputable def v39918 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114168 group7_114168_valid 26 ⟨7, 114168, 6, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39919. -/
noncomputable def v39919 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114168 group7_114168_valid 27 ⟨7, 114168, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39920. -/
noncomputable def v39920 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114168 group7_114168_valid 28 ⟨7, 114168, 6, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39921. -/
noncomputable def v39921 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114168 group7_114168_valid 29 ⟨7, 114168, 6, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39922. -/
noncomputable def v39922 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114168 group7_114168_valid 30 ⟨7, 114168, 6, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39923. -/
noncomputable def v39923 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114168 group7_114168_valid 31 ⟨7, 114168, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39924. -/
noncomputable def v39924 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114168 group7_114168_valid 32 ⟨7, 114168, 6, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39925. -/
noncomputable def v39925 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114168 group7_114168_valid 33 ⟨7, 114168, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39926. -/
noncomputable def v39926 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114168 group7_114168_valid 34 ⟨7, 114168, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39927. -/
noncomputable def v39927 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114168 group7_114168_valid 35 ⟨7, 114168, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39928. -/
noncomputable def v39928 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114168 group7_114168_valid 36 ⟨7, 114168, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39929. -/
noncomputable def v39929 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114168 group7_114168_valid 37 ⟨7, 114168, 8, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39930. -/
noncomputable def v39930 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114168 group7_114168_valid 38 ⟨7, 114168, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39931. -/
noncomputable def v39931 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114168 group7_114168_valid 39 ⟨7, 114168, 10, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39932. -/
noncomputable def v39932 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114168 group7_114168_valid 40 ⟨7, 114168, 10, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39933. -/
noncomputable def v39933 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114168 group7_114168_valid 41 ⟨7, 114168, 10, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39934. -/
noncomputable def v39934 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114168 group7_114168_valid 42 ⟨7, 114168, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39935. -/
noncomputable def v39935 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114168 group7_114168_valid 43 ⟨7, 114168, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39936. -/
noncomputable def v39936 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114168 group7_114168_valid 44 ⟨7, 114168, 11, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39937. -/
noncomputable def v39937 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114168 group7_114168_valid 45 ⟨7, 114168, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39938. -/
noncomputable def v39938 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114168 group7_114168_valid 46 ⟨7, 114168, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39939. -/
noncomputable def v39939 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114168 group7_114168_valid 47 ⟨7, 114168, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39940. -/
noncomputable def v39940 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114168 group7_114168_valid 48 ⟨7, 114168, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39941. -/
noncomputable def v39941 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114168 group7_114168_valid 49 ⟨7, 114168, 13, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39942. -/
noncomputable def v39942 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114168 group7_114168_valid 50 ⟨7, 114168, 13, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 114169. -/
noncomputable def group7Mask114169 : List PatternKey := [⟨7, 114169, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 114169, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114169, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114169, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114169, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114169, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114169, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114169, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114169, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114169, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114169, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114169, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114169, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114169, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114169, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114169, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114169, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114169, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114169, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114169, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114169, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114169, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114169, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114169, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114169, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114169, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114169, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114169, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114169, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114169, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114169, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114169, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114169, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114169, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114169, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114169, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114169, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114169, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114169, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114169, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114169, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114169, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114169, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114169, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114169, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114169, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114169, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114169, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114169, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114169, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114169, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114169, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114169, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114169, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114169, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114169, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114169, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114169, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114169, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114169, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114169, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_114169_valid : ∀ k ∈ group7Mask114169, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (114169 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 39943. -/
noncomputable def v39943 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 0 ⟨7, 114169, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39944. -/
noncomputable def v39944 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 1 ⟨7, 114169, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39945. -/
noncomputable def v39945 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 2 ⟨7, 114169, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39946. -/
noncomputable def v39946 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 3 ⟨7, 114169, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39947. -/
noncomputable def v39947 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 4 ⟨7, 114169, 0, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39948. -/
noncomputable def v39948 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 5 ⟨7, 114169, 0, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39949. -/
noncomputable def v39949 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 6 ⟨7, 114169, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39950. -/
noncomputable def v39950 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 7 ⟨7, 114169, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39951. -/
noncomputable def v39951 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 8 ⟨7, 114169, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39952. -/
noncomputable def v39952 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 9 ⟨7, 114169, 0, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39953. -/
noncomputable def v39953 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 10 ⟨7, 114169, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39954. -/
noncomputable def v39954 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 11 ⟨7, 114169, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39955. -/
noncomputable def v39955 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 12 ⟨7, 114169, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39956. -/
noncomputable def v39956 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 13 ⟨7, 114169, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39957. -/
noncomputable def v39957 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 14 ⟨7, 114169, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39958. -/
noncomputable def v39958 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 15 ⟨7, 114169, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39959. -/
noncomputable def v39959 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 16 ⟨7, 114169, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39960. -/
noncomputable def v39960 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 17 ⟨7, 114169, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39961. -/
noncomputable def v39961 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 18 ⟨7, 114169, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39962. -/
noncomputable def v39962 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 19 ⟨7, 114169, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39963. -/
noncomputable def v39963 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 20 ⟨7, 114169, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39964. -/
noncomputable def v39964 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 21 ⟨7, 114169, 4, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39965. -/
noncomputable def v39965 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 22 ⟨7, 114169, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39966. -/
noncomputable def v39966 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 23 ⟨7, 114169, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39967. -/
noncomputable def v39967 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 24 ⟨7, 114169, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39968. -/
noncomputable def v39968 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 25 ⟨7, 114169, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39969. -/
noncomputable def v39969 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 26 ⟨7, 114169, 4, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39970. -/
noncomputable def v39970 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 27 ⟨7, 114169, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39971. -/
noncomputable def v39971 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 28 ⟨7, 114169, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39972. -/
noncomputable def v39972 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 29 ⟨7, 114169, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39973. -/
noncomputable def v39973 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 30 ⟨7, 114169, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39974. -/
noncomputable def v39974 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 31 ⟨7, 114169, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39975. -/
noncomputable def v39975 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 32 ⟨7, 114169, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39976. -/
noncomputable def v39976 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 33 ⟨7, 114169, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39977. -/
noncomputable def v39977 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 34 ⟨7, 114169, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39978. -/
noncomputable def v39978 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 35 ⟨7, 114169, 6, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39979. -/
noncomputable def v39979 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 36 ⟨7, 114169, 6, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39980. -/
noncomputable def v39980 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 37 ⟨7, 114169, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39981. -/
noncomputable def v39981 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 38 ⟨7, 114169, 6, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39982. -/
noncomputable def v39982 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 39 ⟨7, 114169, 6, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39983. -/
noncomputable def v39983 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 40 ⟨7, 114169, 6, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39984. -/
noncomputable def v39984 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 41 ⟨7, 114169, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39985. -/
noncomputable def v39985 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 42 ⟨7, 114169, 6, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39986. -/
noncomputable def v39986 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 43 ⟨7, 114169, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39987. -/
noncomputable def v39987 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 44 ⟨7, 114169, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39988. -/
noncomputable def v39988 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 45 ⟨7, 114169, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39989. -/
noncomputable def v39989 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 46 ⟨7, 114169, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39990. -/
noncomputable def v39990 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 47 ⟨7, 114169, 8, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39991. -/
noncomputable def v39991 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 48 ⟨7, 114169, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39992. -/
noncomputable def v39992 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 49 ⟨7, 114169, 10, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39993. -/
noncomputable def v39993 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 50 ⟨7, 114169, 10, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39994. -/
noncomputable def v39994 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 51 ⟨7, 114169, 10, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39995. -/
noncomputable def v39995 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 52 ⟨7, 114169, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39996. -/
noncomputable def v39996 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 53 ⟨7, 114169, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39997. -/
noncomputable def v39997 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 54 ⟨7, 114169, 11, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39998. -/
noncomputable def v39998 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 55 ⟨7, 114169, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39999. -/
noncomputable def v39999 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 56 ⟨7, 114169, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40000. -/
noncomputable def v40000 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 57 ⟨7, 114169, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40001. -/
noncomputable def v40001 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 58 ⟨7, 114169, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40002. -/
noncomputable def v40002 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 59 ⟨7, 114169, 13, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40003. -/
noncomputable def v40003 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114169 group7_114169_valid 60 ⟨7, 114169, 13, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 114170. -/
noncomputable def group7Mask114170 : List PatternKey := [⟨7, 114170, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 114170, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114170, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114170, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114170, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114170, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114170, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114170, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114170, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114170, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114170, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114170, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114170, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114170, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114170, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114170, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114170, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114170, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114170, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114170, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114170, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114170, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114170, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114170, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114170, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114170, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114170, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114170, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114170, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114170, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114170, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114170, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114170, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114170, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114170, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114170, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114170, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114170, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114170, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114170, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114170, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114170, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114170, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114170, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114170, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114170, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_114170_valid : ∀ k ∈ group7Mask114170, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (114170 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 40004. -/
noncomputable def v40004 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 0 ⟨7, 114170, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40005. -/
noncomputable def v40005 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 1 ⟨7, 114170, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40006. -/
noncomputable def v40006 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 2 ⟨7, 114170, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40007. -/
noncomputable def v40007 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 3 ⟨7, 114170, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40008. -/
noncomputable def v40008 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 4 ⟨7, 114170, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40009. -/
noncomputable def v40009 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 5 ⟨7, 114170, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40010. -/
noncomputable def v40010 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 6 ⟨7, 114170, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40011. -/
noncomputable def v40011 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 7 ⟨7, 114170, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40012. -/
noncomputable def v40012 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 8 ⟨7, 114170, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40013. -/
noncomputable def v40013 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 9 ⟨7, 114170, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40014. -/
noncomputable def v40014 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 10 ⟨7, 114170, 1, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40015. -/
noncomputable def v40015 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 11 ⟨7, 114170, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40016. -/
noncomputable def v40016 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 12 ⟨7, 114170, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40017. -/
noncomputable def v40017 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 13 ⟨7, 114170, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40018. -/
noncomputable def v40018 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 14 ⟨7, 114170, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40019. -/
noncomputable def v40019 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 15 ⟨7, 114170, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40020. -/
noncomputable def v40020 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 16 ⟨7, 114170, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40021. -/
noncomputable def v40021 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 17 ⟨7, 114170, 3, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40022. -/
noncomputable def v40022 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 18 ⟨7, 114170, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40023. -/
noncomputable def v40023 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 19 ⟨7, 114170, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40024. -/
noncomputable def v40024 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 20 ⟨7, 114170, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40025. -/
noncomputable def v40025 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 21 ⟨7, 114170, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40026. -/
noncomputable def v40026 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 22 ⟨7, 114170, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40027. -/
noncomputable def v40027 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 23 ⟨7, 114170, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40028. -/
noncomputable def v40028 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 24 ⟨7, 114170, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40029. -/
noncomputable def v40029 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 25 ⟨7, 114170, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40030. -/
noncomputable def v40030 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 26 ⟨7, 114170, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40031. -/
noncomputable def v40031 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 27 ⟨7, 114170, 4, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40032. -/
noncomputable def v40032 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 28 ⟨7, 114170, 4, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40033. -/
noncomputable def v40033 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 29 ⟨7, 114170, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40034. -/
noncomputable def v40034 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 30 ⟨7, 114170, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40035. -/
noncomputable def v40035 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 31 ⟨7, 114170, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40036. -/
noncomputable def v40036 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 32 ⟨7, 114170, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40037. -/
noncomputable def v40037 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 33 ⟨7, 114170, 4, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40038. -/
noncomputable def v40038 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 34 ⟨7, 114170, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40039. -/
noncomputable def v40039 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 35 ⟨7, 114170, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40040. -/
noncomputable def v40040 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 36 ⟨7, 114170, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40041. -/
noncomputable def v40041 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 37 ⟨7, 114170, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40042. -/
noncomputable def v40042 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 38 ⟨7, 114170, 5, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40043. -/
noncomputable def v40043 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 39 ⟨7, 114170, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40044. -/
noncomputable def v40044 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 40 ⟨7, 114170, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40045. -/
noncomputable def v40045 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 41 ⟨7, 114170, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40046. -/
noncomputable def v40046 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 42 ⟨7, 114170, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40047. -/
noncomputable def v40047 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 43 ⟨7, 114170, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40048. -/
noncomputable def v40048 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 44 ⟨7, 114170, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40049. -/
noncomputable def v40049 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 45 ⟨7, 114170, 5, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40050. -/
noncomputable def v40050 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 46 ⟨7, 114170, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40051. -/
noncomputable def v40051 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 47 ⟨7, 114170, 6, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40052. -/
noncomputable def v40052 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 48 ⟨7, 114170, 6, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40053. -/
noncomputable def v40053 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 49 ⟨7, 114170, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40054. -/
noncomputable def v40054 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 50 ⟨7, 114170, 6, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40055. -/
noncomputable def v40055 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 51 ⟨7, 114170, 6, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40056. -/
noncomputable def v40056 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 52 ⟨7, 114170, 6, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40057. -/
noncomputable def v40057 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 53 ⟨7, 114170, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40058. -/
noncomputable def v40058 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 54 ⟨7, 114170, 6, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40059. -/
noncomputable def v40059 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 55 ⟨7, 114170, 7, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40060. -/
noncomputable def v40060 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 56 ⟨7, 114170, 7, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40061. -/
noncomputable def v40061 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 57 ⟨7, 114170, 7, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40062. -/
noncomputable def v40062 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 58 ⟨7, 114170, 7, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40063. -/
noncomputable def v40063 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 59 ⟨7, 114170, 7, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40064. -/
noncomputable def v40064 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 60 ⟨7, 114170, 7, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40065. -/
noncomputable def v40065 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 61 ⟨7, 114170, 7, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40066. -/
noncomputable def v40066 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 62 ⟨7, 114170, 7, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40067. -/
noncomputable def v40067 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 63 ⟨7, 114170, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40068. -/
noncomputable def v40068 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 64 ⟨7, 114170, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40069. -/
noncomputable def v40069 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 65 ⟨7, 114170, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40070. -/
noncomputable def v40070 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 66 ⟨7, 114170, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40071. -/
noncomputable def v40071 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 67 ⟨7, 114170, 8, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40072. -/
noncomputable def v40072 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 68 ⟨7, 114170, 8, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40073. -/
noncomputable def v40073 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 69 ⟨7, 114170, 8, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40074. -/
noncomputable def v40074 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 70 ⟨7, 114170, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40075. -/
noncomputable def v40075 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 71 ⟨7, 114170, 10, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40076. -/
noncomputable def v40076 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 72 ⟨7, 114170, 10, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40077. -/
noncomputable def v40077 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 73 ⟨7, 114170, 10, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40078. -/
noncomputable def v40078 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 74 ⟨7, 114170, 10, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40079. -/
noncomputable def v40079 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 75 ⟨7, 114170, 10, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40080. -/
noncomputable def v40080 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 76 ⟨7, 114170, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40081. -/
noncomputable def v40081 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 77 ⟨7, 114170, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40082. -/
noncomputable def v40082 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 78 ⟨7, 114170, 11, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40083. -/
noncomputable def v40083 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 79 ⟨7, 114170, 11, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40084. -/
noncomputable def v40084 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 80 ⟨7, 114170, 11, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40085. -/
noncomputable def v40085 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 81 ⟨7, 114170, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40086. -/
noncomputable def v40086 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 82 ⟨7, 114170, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40087. -/
noncomputable def v40087 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 83 ⟨7, 114170, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40088. -/
noncomputable def v40088 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 84 ⟨7, 114170, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40089. -/
noncomputable def v40089 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 85 ⟨7, 114170, 13, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40090. -/
noncomputable def v40090 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 86 ⟨7, 114170, 13, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40091. -/
noncomputable def v40091 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 87 ⟨7, 114170, 13, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40092. -/
noncomputable def v40092 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 88 ⟨7, 114170, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40093. -/
noncomputable def v40093 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 89 ⟨7, 114170, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40094. -/
noncomputable def v40094 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114170 group7_114170_valid 90 ⟨7, 114170, 16, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 114171. -/
noncomputable def group7Mask114171 : List PatternKey := [⟨7, 114171, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 114171, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114171, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114171, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114171, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114171, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114171, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114171, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114171, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114171, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114171, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114171, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114171, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114171, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114171, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114171, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114171, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114171, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114171, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114171, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114171, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114171, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114171, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114171, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114171, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114171, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114171, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114171, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114171, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114171, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114171, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114171, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114171, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114171, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114171, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114171, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114171, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114171, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114171, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114171, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114171, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114171, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114171, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114171, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114171, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114171, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114171, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114171, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114171, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114171, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114171, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114171, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114171, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_114171_valid : ∀ k ∈ group7Mask114171, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (114171 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 40095. -/
noncomputable def v40095 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 0 ⟨7, 114171, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40096. -/
noncomputable def v40096 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 1 ⟨7, 114171, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40097. -/
noncomputable def v40097 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 2 ⟨7, 114171, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40098. -/
noncomputable def v40098 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 3 ⟨7, 114171, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40099. -/
noncomputable def v40099 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 4 ⟨7, 114171, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40100. -/
noncomputable def v40100 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 5 ⟨7, 114171, 0, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40101. -/
noncomputable def v40101 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 6 ⟨7, 114171, 0, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40102. -/
noncomputable def v40102 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 7 ⟨7, 114171, 0, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40103. -/
noncomputable def v40103 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 8 ⟨7, 114171, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40104. -/
noncomputable def v40104 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 9 ⟨7, 114171, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40105. -/
noncomputable def v40105 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 10 ⟨7, 114171, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40106. -/
noncomputable def v40106 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 11 ⟨7, 114171, 0, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40107. -/
noncomputable def v40107 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 12 ⟨7, 114171, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40108. -/
noncomputable def v40108 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 13 ⟨7, 114171, 0, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40109. -/
noncomputable def v40109 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 14 ⟨7, 114171, 1, 1, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40110. -/
noncomputable def v40110 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 15 ⟨7, 114171, 1, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40111. -/
noncomputable def v40111 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 16 ⟨7, 114171, 1, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40112. -/
noncomputable def v40112 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 17 ⟨7, 114171, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40113. -/
noncomputable def v40113 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 18 ⟨7, 114171, 1, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40114. -/
noncomputable def v40114 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 19 ⟨7, 114171, 1, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40115. -/
noncomputable def v40115 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 20 ⟨7, 114171, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40116. -/
noncomputable def v40116 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 21 ⟨7, 114171, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40117. -/
noncomputable def v40117 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 22 ⟨7, 114171, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40118. -/
noncomputable def v40118 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 23 ⟨7, 114171, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40119. -/
noncomputable def v40119 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 24 ⟨7, 114171, 1, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40120. -/
noncomputable def v40120 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 25 ⟨7, 114171, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40121. -/
noncomputable def v40121 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 26 ⟨7, 114171, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40122. -/
noncomputable def v40122 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 27 ⟨7, 114171, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40123. -/
noncomputable def v40123 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 28 ⟨7, 114171, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40124. -/
noncomputable def v40124 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 29 ⟨7, 114171, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40125. -/
noncomputable def v40125 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 30 ⟨7, 114171, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40126. -/
noncomputable def v40126 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 31 ⟨7, 114171, 3, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40127. -/
noncomputable def v40127 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 32 ⟨7, 114171, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40128. -/
noncomputable def v40128 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 33 ⟨7, 114171, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40129. -/
noncomputable def v40129 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 34 ⟨7, 114171, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40130. -/
noncomputable def v40130 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 35 ⟨7, 114171, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40131. -/
noncomputable def v40131 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 36 ⟨7, 114171, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40132. -/
noncomputable def v40132 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 37 ⟨7, 114171, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40133. -/
noncomputable def v40133 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 38 ⟨7, 114171, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40134. -/
noncomputable def v40134 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 39 ⟨7, 114171, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40135. -/
noncomputable def v40135 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 40 ⟨7, 114171, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40136. -/
noncomputable def v40136 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 41 ⟨7, 114171, 4, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40137. -/
noncomputable def v40137 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 42 ⟨7, 114171, 4, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40138. -/
noncomputable def v40138 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 43 ⟨7, 114171, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40139. -/
noncomputable def v40139 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 44 ⟨7, 114171, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40140. -/
noncomputable def v40140 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 45 ⟨7, 114171, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40141. -/
noncomputable def v40141 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 46 ⟨7, 114171, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40142. -/
noncomputable def v40142 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 47 ⟨7, 114171, 4, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40143. -/
noncomputable def v40143 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 48 ⟨7, 114171, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40144. -/
noncomputable def v40144 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 49 ⟨7, 114171, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40145. -/
noncomputable def v40145 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 50 ⟨7, 114171, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40146. -/
noncomputable def v40146 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 51 ⟨7, 114171, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40147. -/
noncomputable def v40147 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 52 ⟨7, 114171, 5, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40148. -/
noncomputable def v40148 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 53 ⟨7, 114171, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40149. -/
noncomputable def v40149 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 54 ⟨7, 114171, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40150. -/
noncomputable def v40150 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 55 ⟨7, 114171, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40151. -/
noncomputable def v40151 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 56 ⟨7, 114171, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40152. -/
noncomputable def v40152 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 57 ⟨7, 114171, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40153. -/
noncomputable def v40153 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 58 ⟨7, 114171, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40154. -/
noncomputable def v40154 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 59 ⟨7, 114171, 5, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40155. -/
noncomputable def v40155 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 60 ⟨7, 114171, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40156. -/
noncomputable def v40156 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 61 ⟨7, 114171, 6, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40157. -/
noncomputable def v40157 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 62 ⟨7, 114171, 6, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40158. -/
noncomputable def v40158 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 63 ⟨7, 114171, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40159. -/
noncomputable def v40159 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 64 ⟨7, 114171, 6, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40160. -/
noncomputable def v40160 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 65 ⟨7, 114171, 6, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40161. -/
noncomputable def v40161 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 66 ⟨7, 114171, 6, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40162. -/
noncomputable def v40162 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 67 ⟨7, 114171, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40163. -/
noncomputable def v40163 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 68 ⟨7, 114171, 6, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40164. -/
noncomputable def v40164 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 69 ⟨7, 114171, 7, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40165. -/
noncomputable def v40165 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 70 ⟨7, 114171, 7, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40166. -/
noncomputable def v40166 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 71 ⟨7, 114171, 7, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40167. -/
noncomputable def v40167 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 72 ⟨7, 114171, 7, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40168. -/
noncomputable def v40168 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 73 ⟨7, 114171, 7, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40169. -/
noncomputable def v40169 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 74 ⟨7, 114171, 7, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40170. -/
noncomputable def v40170 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 75 ⟨7, 114171, 7, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40171. -/
noncomputable def v40171 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 76 ⟨7, 114171, 7, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40172. -/
noncomputable def v40172 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 77 ⟨7, 114171, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40173. -/
noncomputable def v40173 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 78 ⟨7, 114171, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40174. -/
noncomputable def v40174 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 79 ⟨7, 114171, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40175. -/
noncomputable def v40175 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 80 ⟨7, 114171, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40176. -/
noncomputable def v40176 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 81 ⟨7, 114171, 8, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40177. -/
noncomputable def v40177 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 82 ⟨7, 114171, 8, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40178. -/
noncomputable def v40178 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 83 ⟨7, 114171, 8, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40179. -/
noncomputable def v40179 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 84 ⟨7, 114171, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40180. -/
noncomputable def v40180 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 85 ⟨7, 114171, 10, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40181. -/
noncomputable def v40181 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 86 ⟨7, 114171, 10, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40182. -/
noncomputable def v40182 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 87 ⟨7, 114171, 10, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40183. -/
noncomputable def v40183 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 88 ⟨7, 114171, 10, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40184. -/
noncomputable def v40184 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 89 ⟨7, 114171, 10, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40185. -/
noncomputable def v40185 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 90 ⟨7, 114171, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40186. -/
noncomputable def v40186 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 91 ⟨7, 114171, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40187. -/
noncomputable def v40187 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 92 ⟨7, 114171, 11, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40188. -/
noncomputable def v40188 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 93 ⟨7, 114171, 11, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40189. -/
noncomputable def v40189 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 94 ⟨7, 114171, 11, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40190. -/
noncomputable def v40190 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 95 ⟨7, 114171, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40191. -/
noncomputable def v40191 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 96 ⟨7, 114171, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40192. -/
noncomputable def v40192 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 97 ⟨7, 114171, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40193. -/
noncomputable def v40193 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 98 ⟨7, 114171, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40194. -/
noncomputable def v40194 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 99 ⟨7, 114171, 13, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40195. -/
noncomputable def v40195 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 100 ⟨7, 114171, 13, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40196. -/
noncomputable def v40196 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 101 ⟨7, 114171, 13, 16, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40197. -/
noncomputable def v40197 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 102 ⟨7, 114171, 15, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40198. -/
noncomputable def v40198 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 103 ⟨7, 114171, 15, 16, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40199. -/
noncomputable def v40199 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114171 group7_114171_valid 104 ⟨7, 114171, 16, 16, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 114174. -/
noncomputable def group7Mask114174 : List PatternKey := [⟨7, 114174, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 114174, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114174, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114174, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114174, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114174, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114174, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114174, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114174, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114174, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114174, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114174, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114174, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114174, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114174, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114174, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114174, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114174, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114174, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114174, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114174, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114174, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114174, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114174, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114174, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114174, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114174, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114174, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114174, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114174, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114174, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114174, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114174, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114174, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114174, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114174, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114174, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114174, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114174, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114174, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114174, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114174, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114174, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114174, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114174, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114174, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114174, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114174, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114174, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114174, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114174, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114174, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114174, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114174, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114174, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114174, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114174, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114174, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114174, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114174, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114174, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114174, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114174, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114174, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114174, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_114174_valid : ∀ k ∈ group7Mask114174, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (114174 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 40200. -/
noncomputable def v40200 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 0 ⟨7, 114174, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40201. -/
noncomputable def v40201 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 1 ⟨7, 114174, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40202. -/
noncomputable def v40202 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 2 ⟨7, 114174, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40203. -/
noncomputable def v40203 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 3 ⟨7, 114174, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40204. -/
noncomputable def v40204 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 4 ⟨7, 114174, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40205. -/
noncomputable def v40205 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 5 ⟨7, 114174, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40206. -/
noncomputable def v40206 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 6 ⟨7, 114174, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40207. -/
noncomputable def v40207 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 7 ⟨7, 114174, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40208. -/
noncomputable def v40208 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 8 ⟨7, 114174, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40209. -/
noncomputable def v40209 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 9 ⟨7, 114174, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40210. -/
noncomputable def v40210 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 10 ⟨7, 114174, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40211. -/
noncomputable def v40211 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 11 ⟨7, 114174, 1, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40212. -/
noncomputable def v40212 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 12 ⟨7, 114174, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40213. -/
noncomputable def v40213 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 13 ⟨7, 114174, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40214. -/
noncomputable def v40214 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 14 ⟨7, 114174, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40215. -/
noncomputable def v40215 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 15 ⟨7, 114174, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40216. -/
noncomputable def v40216 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 16 ⟨7, 114174, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40217. -/
noncomputable def v40217 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 17 ⟨7, 114174, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40218. -/
noncomputable def v40218 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 18 ⟨7, 114174, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40219. -/
noncomputable def v40219 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 19 ⟨7, 114174, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40220. -/
noncomputable def v40220 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 20 ⟨7, 114174, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40221. -/
noncomputable def v40221 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 21 ⟨7, 114174, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40222. -/
noncomputable def v40222 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 22 ⟨7, 114174, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40223. -/
noncomputable def v40223 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 23 ⟨7, 114174, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40224. -/
noncomputable def v40224 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 24 ⟨7, 114174, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40225. -/
noncomputable def v40225 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 25 ⟨7, 114174, 4, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40226. -/
noncomputable def v40226 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 26 ⟨7, 114174, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40227. -/
noncomputable def v40227 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 27 ⟨7, 114174, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40228. -/
noncomputable def v40228 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 28 ⟨7, 114174, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40229. -/
noncomputable def v40229 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 29 ⟨7, 114174, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40230. -/
noncomputable def v40230 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 30 ⟨7, 114174, 4, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40231. -/
noncomputable def v40231 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 31 ⟨7, 114174, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40232. -/
noncomputable def v40232 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 32 ⟨7, 114174, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40233. -/
noncomputable def v40233 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 33 ⟨7, 114174, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40234. -/
noncomputable def v40234 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 34 ⟨7, 114174, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40235. -/
noncomputable def v40235 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 35 ⟨7, 114174, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40236. -/
noncomputable def v40236 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 36 ⟨7, 114174, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40237. -/
noncomputable def v40237 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 37 ⟨7, 114174, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40238. -/
noncomputable def v40238 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 38 ⟨7, 114174, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40239. -/
noncomputable def v40239 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 39 ⟨7, 114174, 6, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40240. -/
noncomputable def v40240 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 40 ⟨7, 114174, 6, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40241. -/
noncomputable def v40241 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 41 ⟨7, 114174, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40242. -/
noncomputable def v40242 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 42 ⟨7, 114174, 6, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40243. -/
noncomputable def v40243 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 43 ⟨7, 114174, 6, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40244. -/
noncomputable def v40244 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 44 ⟨7, 114174, 6, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40245. -/
noncomputable def v40245 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 45 ⟨7, 114174, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40246. -/
noncomputable def v40246 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 46 ⟨7, 114174, 6, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40247. -/
noncomputable def v40247 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 47 ⟨7, 114174, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40248. -/
noncomputable def v40248 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 48 ⟨7, 114174, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40249. -/
noncomputable def v40249 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 49 ⟨7, 114174, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40250. -/
noncomputable def v40250 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 50 ⟨7, 114174, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40251. -/
noncomputable def v40251 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 51 ⟨7, 114174, 8, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40252. -/
noncomputable def v40252 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 52 ⟨7, 114174, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40253. -/
noncomputable def v40253 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 53 ⟨7, 114174, 10, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40254. -/
noncomputable def v40254 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 54 ⟨7, 114174, 10, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40255. -/
noncomputable def v40255 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 55 ⟨7, 114174, 10, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40256. -/
noncomputable def v40256 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 56 ⟨7, 114174, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40257. -/
noncomputable def v40257 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 57 ⟨7, 114174, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40258. -/
noncomputable def v40258 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 58 ⟨7, 114174, 11, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40259. -/
noncomputable def v40259 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 59 ⟨7, 114174, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40260. -/
noncomputable def v40260 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 60 ⟨7, 114174, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40261. -/
noncomputable def v40261 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 61 ⟨7, 114174, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40262. -/
noncomputable def v40262 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 62 ⟨7, 114174, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40263. -/
noncomputable def v40263 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 63 ⟨7, 114174, 13, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40264. -/
noncomputable def v40264 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114174 group7_114174_valid 64 ⟨7, 114174, 13, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 114175. -/
noncomputable def group7Mask114175 : List PatternKey := [⟨7, 114175, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 114175, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114175, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114175, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114175, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114175, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114175, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114175, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114175, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114175, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114175, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114175, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114175, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114175, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114175, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114175, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114175, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114175, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114175, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114175, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114175, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114175, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114175, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114175, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114175, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114175, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114175, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114175, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114175, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114175, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114175, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114175, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114175, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114175, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114175, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114175, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114175, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114175, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114175, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_114175_valid : ∀ k ∈ group7Mask114175, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (114175 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 40265. -/
noncomputable def v40265 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 0 ⟨7, 114175, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40266. -/
noncomputable def v40266 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 1 ⟨7, 114175, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40267. -/
noncomputable def v40267 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 2 ⟨7, 114175, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40268. -/
noncomputable def v40268 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 3 ⟨7, 114175, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40269. -/
noncomputable def v40269 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 4 ⟨7, 114175, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40270. -/
noncomputable def v40270 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 5 ⟨7, 114175, 0, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40271. -/
noncomputable def v40271 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 6 ⟨7, 114175, 0, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40272. -/
noncomputable def v40272 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 7 ⟨7, 114175, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40273. -/
noncomputable def v40273 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 8 ⟨7, 114175, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40274. -/
noncomputable def v40274 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 9 ⟨7, 114175, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40275. -/
noncomputable def v40275 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 10 ⟨7, 114175, 0, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40276. -/
noncomputable def v40276 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 11 ⟨7, 114175, 1, 1, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40277. -/
noncomputable def v40277 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 12 ⟨7, 114175, 1, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40278. -/
noncomputable def v40278 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 13 ⟨7, 114175, 1, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40279. -/
noncomputable def v40279 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 14 ⟨7, 114175, 1, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40280. -/
noncomputable def v40280 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 15 ⟨7, 114175, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40281. -/
noncomputable def v40281 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 16 ⟨7, 114175, 1, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40282. -/
noncomputable def v40282 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 17 ⟨7, 114175, 1, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40283. -/
noncomputable def v40283 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 18 ⟨7, 114175, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40284. -/
noncomputable def v40284 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 19 ⟨7, 114175, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40285. -/
noncomputable def v40285 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 20 ⟨7, 114175, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40286. -/
noncomputable def v40286 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 21 ⟨7, 114175, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40287. -/
noncomputable def v40287 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 22 ⟨7, 114175, 1, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40288. -/
noncomputable def v40288 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 23 ⟨7, 114175, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40289. -/
noncomputable def v40289 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 24 ⟨7, 114175, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40290. -/
noncomputable def v40290 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 25 ⟨7, 114175, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40291. -/
noncomputable def v40291 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 26 ⟨7, 114175, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40292. -/
noncomputable def v40292 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 27 ⟨7, 114175, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40293. -/
noncomputable def v40293 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 28 ⟨7, 114175, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40294. -/
noncomputable def v40294 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 29 ⟨7, 114175, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40295. -/
noncomputable def v40295 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 30 ⟨7, 114175, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40296. -/
noncomputable def v40296 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 31 ⟨7, 114175, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40297. -/
noncomputable def v40297 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 32 ⟨7, 114175, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40298. -/
noncomputable def v40298 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 33 ⟨7, 114175, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40299. -/
noncomputable def v40299 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 34 ⟨7, 114175, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40300. -/
noncomputable def v40300 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 35 ⟨7, 114175, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40301. -/
noncomputable def v40301 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 36 ⟨7, 114175, 4, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40302. -/
noncomputable def v40302 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 37 ⟨7, 114175, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40303. -/
noncomputable def v40303 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 38 ⟨7, 114175, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40304. -/
noncomputable def v40304 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 39 ⟨7, 114175, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40305. -/
noncomputable def v40305 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 40 ⟨7, 114175, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40306. -/
noncomputable def v40306 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 41 ⟨7, 114175, 4, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40307. -/
noncomputable def v40307 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 42 ⟨7, 114175, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40308. -/
noncomputable def v40308 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 43 ⟨7, 114175, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40309. -/
noncomputable def v40309 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 44 ⟨7, 114175, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40310. -/
noncomputable def v40310 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 45 ⟨7, 114175, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40311. -/
noncomputable def v40311 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 46 ⟨7, 114175, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40312. -/
noncomputable def v40312 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 47 ⟨7, 114175, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40313. -/
noncomputable def v40313 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 48 ⟨7, 114175, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40314. -/
noncomputable def v40314 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 49 ⟨7, 114175, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40315. -/
noncomputable def v40315 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 50 ⟨7, 114175, 6, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40316. -/
noncomputable def v40316 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 51 ⟨7, 114175, 6, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40317. -/
noncomputable def v40317 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 52 ⟨7, 114175, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40318. -/
noncomputable def v40318 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 53 ⟨7, 114175, 6, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40319. -/
noncomputable def v40319 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 54 ⟨7, 114175, 6, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40320. -/
noncomputable def v40320 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 55 ⟨7, 114175, 6, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40321. -/
noncomputable def v40321 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 56 ⟨7, 114175, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40322. -/
noncomputable def v40322 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 57 ⟨7, 114175, 6, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40323. -/
noncomputable def v40323 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 58 ⟨7, 114175, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40324. -/
noncomputable def v40324 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 59 ⟨7, 114175, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40325. -/
noncomputable def v40325 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 60 ⟨7, 114175, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40326. -/
noncomputable def v40326 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 61 ⟨7, 114175, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40327. -/
noncomputable def v40327 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 62 ⟨7, 114175, 8, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40328. -/
noncomputable def v40328 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 63 ⟨7, 114175, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40329. -/
noncomputable def v40329 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 64 ⟨7, 114175, 10, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40330. -/
noncomputable def v40330 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 65 ⟨7, 114175, 10, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40331. -/
noncomputable def v40331 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 66 ⟨7, 114175, 10, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40332. -/
noncomputable def v40332 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 67 ⟨7, 114175, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40333. -/
noncomputable def v40333 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 68 ⟨7, 114175, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40334. -/
noncomputable def v40334 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 69 ⟨7, 114175, 11, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40335. -/
noncomputable def v40335 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 70 ⟨7, 114175, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40336. -/
noncomputable def v40336 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 71 ⟨7, 114175, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40337. -/
noncomputable def v40337 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 72 ⟨7, 114175, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40338. -/
noncomputable def v40338 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 73 ⟨7, 114175, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40339. -/
noncomputable def v40339 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 74 ⟨7, 114175, 13, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40340. -/
noncomputable def v40340 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114175 group7_114175_valid 75 ⟨7, 114175, 13, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 114489. -/
noncomputable def group7Mask114489 : List PatternKey := [⟨7, 114489, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 114489, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114489, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114489, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114489, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114489, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114489, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114489, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114489, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114489, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114489, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114489, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114489, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114489, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114489, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114489, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114489, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114489, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114489, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114489, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114489, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114489, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114489, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114489, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_114489_valid : ∀ k ∈ group7Mask114489, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (114489 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 40341. -/
noncomputable def v40341 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114489 group7_114489_valid 0 ⟨7, 114489, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40342. -/
noncomputable def v40342 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114489 group7_114489_valid 1 ⟨7, 114489, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40343. -/
noncomputable def v40343 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114489 group7_114489_valid 2 ⟨7, 114489, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40344. -/
noncomputable def v40344 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114489 group7_114489_valid 3 ⟨7, 114489, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40345. -/
noncomputable def v40345 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114489 group7_114489_valid 4 ⟨7, 114489, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40346. -/
noncomputable def v40346 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114489 group7_114489_valid 5 ⟨7, 114489, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40347. -/
noncomputable def v40347 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114489 group7_114489_valid 6 ⟨7, 114489, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40348. -/
noncomputable def v40348 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114489 group7_114489_valid 7 ⟨7, 114489, 3, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40349. -/
noncomputable def v40349 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114489 group7_114489_valid 8 ⟨7, 114489, 3, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40350. -/
noncomputable def v40350 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114489 group7_114489_valid 9 ⟨7, 114489, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40351. -/
noncomputable def v40351 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114489 group7_114489_valid 10 ⟨7, 114489, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40352. -/
noncomputable def v40352 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114489 group7_114489_valid 11 ⟨7, 114489, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40353. -/
noncomputable def v40353 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114489 group7_114489_valid 12 ⟨7, 114489, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40354. -/
noncomputable def v40354 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114489 group7_114489_valid 13 ⟨7, 114489, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40355. -/
noncomputable def v40355 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114489 group7_114489_valid 14 ⟨7, 114489, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40356. -/
noncomputable def v40356 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114489 group7_114489_valid 15 ⟨7, 114489, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40357. -/
noncomputable def v40357 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114489 group7_114489_valid 16 ⟨7, 114489, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40358. -/
noncomputable def v40358 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114489 group7_114489_valid 17 ⟨7, 114489, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40359. -/
noncomputable def v40359 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114489 group7_114489_valid 18 ⟨7, 114489, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40360. -/
noncomputable def v40360 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114489 group7_114489_valid 19 ⟨7, 114489, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40361. -/
noncomputable def v40361 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114489 group7_114489_valid 20 ⟨7, 114489, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40362. -/
noncomputable def v40362 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114489 group7_114489_valid 21 ⟨7, 114489, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40363. -/
noncomputable def v40363 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114489 group7_114489_valid 22 ⟨7, 114489, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40364. -/
noncomputable def v40364 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114489 group7_114489_valid 23 ⟨7, 114489, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
end EN.Certificate.SharedKeys
