/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part130

/-! Certify the serialized canonical keys of the patterns used in the replay. -/

@[expose] public section

namespace EN.Certificate.SharedKeys
/-- The canonical keys on 7 active vertices and adjacency mask 1048575. -/
noncomputable def group7Mask1048575 : List PatternKey := [⟨7, 1048575, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 1048575, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1048575, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 1048575, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1048575, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    1048575, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1048575, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    1048575, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1048575, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_1048575_valid : ∀ k ∈ group7Mask1048575, ∃ K, serialize K = k :=
  sevenTargetsWithImagesOK_sound (1048575 : ActiveMask 5) (ReplayMin.Minimum7.minimum _ (by
    decide +kernel)) ReplayCompact.Counts7.images1042 ReplayCompact.Counts7.imagesOK1042 _ (by
    decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 47891. -/
noncomputable def v47891 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1048575 group7_1048575_valid 0 ⟨7, 1048575, 0, 0, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47892. -/
noncomputable def v47892 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1048575 group7_1048575_valid 1 ⟨7, 1048575, 0, 1, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47893. -/
noncomputable def v47893 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1048575 group7_1048575_valid 2 ⟨7, 1048575, 0, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47894. -/
noncomputable def v47894 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1048575 group7_1048575_valid 3 ⟨7, 1048575, 0, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47895. -/
noncomputable def v47895 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1048575 group7_1048575_valid 4 ⟨7, 1048575, 0, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47896. -/
noncomputable def v47896 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1048575 group7_1048575_valid 5 ⟨7, 1048575, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47897. -/
noncomputable def v47897 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1048575 group7_1048575_valid 6 ⟨7, 1048575, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47898. -/
noncomputable def v47898 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1048575 group7_1048575_valid 7 ⟨7, 1048575, 4, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47899. -/
noncomputable def v47899 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1048575 group7_1048575_valid 8 ⟨7, 1048575, 4, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 2097151. -/
noncomputable def group7Mask2097151 : List PatternKey := [⟨7, 2097151, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 2097151, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2097151, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_2097151_valid : ∀ k ∈ group7Mask2097151, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (2097151 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 47900. -/
noncomputable def v47900 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2097151 group7_2097151_valid 0 ⟨7, 2097151, 0, 0, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47901. -/
noncomputable def v47901 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2097151 group7_2097151_valid 1 ⟨7, 2097151, 0, 1, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47902. -/
noncomputable def v47902 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2097151 group7_2097151_valid 2 ⟨7, 2097151, 0, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
end EN.Certificate.SharedKeys
