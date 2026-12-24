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
/-- The canonical keys on 7 active vertices and adjacency mask 1015743. -/
noncomputable def group7Mask1015743 : List PatternKey := [⟨7, 1015743, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 1015743, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1015743, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 1015743, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1015743, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    1015743, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1015743, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    1015743, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1015743, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    1015743, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1015743, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_1015743_valid : ∀ k ∈ group7Mask1015743, ∃ K, serialize K = k :=
  sevenTargetsWithImagesOK_sound (1015743 : ActiveMask 5) (ReplayMin.Minimum7.minimum _ (by
    decide +kernel)) ReplayCompact.Counts7.images1040 ReplayCompact.Counts7.imagesOK1040 _ (by
    decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 47864. -/
noncomputable def v47864 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1015743 group7_1015743_valid 0 ⟨7, 1015743, 0, 0, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47865. -/
noncomputable def v47865 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1015743 group7_1015743_valid 1 ⟨7, 1015743, 0, 1, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47866. -/
noncomputable def v47866 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1015743 group7_1015743_valid 2 ⟨7, 1015743, 0, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47867. -/
noncomputable def v47867 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1015743 group7_1015743_valid 3 ⟨7, 1015743, 0, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47868. -/
noncomputable def v47868 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1015743 group7_1015743_valid 4 ⟨7, 1015743, 0, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47869. -/
noncomputable def v47869 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1015743 group7_1015743_valid 5 ⟨7, 1015743, 0, 16, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47870. -/
noncomputable def v47870 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1015743 group7_1015743_valid 6 ⟨7, 1015743, 7, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47871. -/
noncomputable def v47871 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1015743 group7_1015743_valid 7 ⟨7, 1015743, 7, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47872. -/
noncomputable def v47872 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1015743 group7_1015743_valid 8 ⟨7, 1015743, 7, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47873. -/
noncomputable def v47873 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1015743 group7_1015743_valid 9 ⟨7, 1015743, 7, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47874. -/
noncomputable def v47874 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1015743 group7_1015743_valid 10 ⟨7, 1015743, 7, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
end EN.Certificate.SharedKeys
