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
/-- The canonical keys on 7 active vertices and adjacency mask 1015807. -/
noncomputable def group7Mask1015807 : List PatternKey := [⟨7, 1015807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 1015807, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1015807, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 1015807, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1015807, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    1015807, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1015807, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    1015807, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1015807, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    1015807, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1015807, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    1015807, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1015807, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    1015807, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1015807, 16, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    1015807, 16, 19, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_1015807_valid : ∀ k ∈ group7Mask1015807, ∃ K, serialize K = k :=
  sevenTargetsWithImagesOK_sound (1015807 : ActiveMask 5) (ReplayMin.Minimum7.minimum _ (by
    decide +kernel)) ReplayCompact.Counts7.images1041 ReplayCompact.Counts7.imagesOK1041 _ (by
    decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 47875. -/
noncomputable def v47875 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1015807 group7_1015807_valid 0 ⟨7, 1015807, 0, 0, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47876. -/
noncomputable def v47876 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1015807 group7_1015807_valid 1 ⟨7, 1015807, 0, 1, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47877. -/
noncomputable def v47877 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1015807 group7_1015807_valid 2 ⟨7, 1015807, 0, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47878. -/
noncomputable def v47878 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1015807 group7_1015807_valid 3 ⟨7, 1015807, 0, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47879. -/
noncomputable def v47879 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1015807 group7_1015807_valid 4 ⟨7, 1015807, 0, 16, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47880. -/
noncomputable def v47880 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1015807 group7_1015807_valid 5 ⟨7, 1015807, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47881. -/
noncomputable def v47881 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1015807 group7_1015807_valid 6 ⟨7, 1015807, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47882. -/
noncomputable def v47882 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1015807 group7_1015807_valid 7 ⟨7, 1015807, 2, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47883. -/
noncomputable def v47883 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1015807 group7_1015807_valid 8 ⟨7, 1015807, 2, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47884. -/
noncomputable def v47884 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1015807 group7_1015807_valid 9 ⟨7, 1015807, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47885. -/
noncomputable def v47885 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1015807 group7_1015807_valid 10 ⟨7, 1015807, 2, 9, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47886. -/
noncomputable def v47886 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1015807 group7_1015807_valid 11 ⟨7, 1015807, 2, 16, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47887. -/
noncomputable def v47887 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1015807 group7_1015807_valid 12 ⟨7, 1015807, 2, 18, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47888. -/
noncomputable def v47888 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1015807 group7_1015807_valid 13 ⟨7, 1015807, 16, 16, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47889. -/
noncomputable def v47889 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1015807 group7_1015807_valid 14 ⟨7, 1015807, 16, 17, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47890. -/
noncomputable def v47890 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1015807 group7_1015807_valid 15 ⟨7, 1015807, 16, 19, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
end EN.Certificate.SharedKeys
