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
/-- The canonical keys on 7 active vertices and adjacency mask 384957. -/
noncomputable def group7Mask384957 : List PatternKey := [⟨7, 384957, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 384957, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384957, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384957, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384957, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384957, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384957, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384957, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384957, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384957, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384957, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384957, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384957, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384957, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384957, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384957, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384957, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384957, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384957, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384957, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384957, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384957, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384957, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384957, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384957, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384957, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384957, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384957, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_384957_valid : ∀ k ∈ group7Mask384957, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (384957 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 46856. -/
noncomputable def v46856 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384957 group7_384957_valid 0 ⟨7, 384957, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46857. -/
noncomputable def v46857 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384957 group7_384957_valid 1 ⟨7, 384957, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46858. -/
noncomputable def v46858 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384957 group7_384957_valid 2 ⟨7, 384957, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46859. -/
noncomputable def v46859 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384957 group7_384957_valid 3 ⟨7, 384957, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46860. -/
noncomputable def v46860 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384957 group7_384957_valid 4 ⟨7, 384957, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46861. -/
noncomputable def v46861 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384957 group7_384957_valid 5 ⟨7, 384957, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46862. -/
noncomputable def v46862 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384957 group7_384957_valid 6 ⟨7, 384957, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46863. -/
noncomputable def v46863 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384957 group7_384957_valid 7 ⟨7, 384957, 0, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46864. -/
noncomputable def v46864 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384957 group7_384957_valid 8 ⟨7, 384957, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46865. -/
noncomputable def v46865 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384957 group7_384957_valid 9 ⟨7, 384957, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46866. -/
noncomputable def v46866 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384957 group7_384957_valid 10 ⟨7, 384957, 2, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46867. -/
noncomputable def v46867 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384957 group7_384957_valid 11 ⟨7, 384957, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46868. -/
noncomputable def v46868 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384957 group7_384957_valid 12 ⟨7, 384957, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46869. -/
noncomputable def v46869 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384957 group7_384957_valid 13 ⟨7, 384957, 2, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46870. -/
noncomputable def v46870 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384957 group7_384957_valid 14 ⟨7, 384957, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46871. -/
noncomputable def v46871 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384957 group7_384957_valid 15 ⟨7, 384957, 2, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46872. -/
noncomputable def v46872 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384957 group7_384957_valid 16 ⟨7, 384957, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46873. -/
noncomputable def v46873 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384957 group7_384957_valid 17 ⟨7, 384957, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46874. -/
noncomputable def v46874 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384957 group7_384957_valid 18 ⟨7, 384957, 4, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46875. -/
noncomputable def v46875 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384957 group7_384957_valid 19 ⟨7, 384957, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46876. -/
noncomputable def v46876 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384957 group7_384957_valid 20 ⟨7, 384957, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46877. -/
noncomputable def v46877 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384957 group7_384957_valid 21 ⟨7, 384957, 4, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46878. -/
noncomputable def v46878 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384957 group7_384957_valid 22 ⟨7, 384957, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46879. -/
noncomputable def v46879 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384957 group7_384957_valid 23 ⟨7, 384957, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46880. -/
noncomputable def v46880 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384957 group7_384957_valid 24 ⟨7, 384957, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46881. -/
noncomputable def v46881 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384957 group7_384957_valid 25 ⟨7, 384957, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46882. -/
noncomputable def v46882 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384957 group7_384957_valid 26 ⟨7, 384957, 5, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46883. -/
noncomputable def v46883 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384957 group7_384957_valid 27 ⟨7, 384957, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 384958. -/
noncomputable def group7Mask384958 : List PatternKey := [⟨7, 384958, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 384958, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384958, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384958, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384958, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384958, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384958, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384958, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384958, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384958, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384958, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384958, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384958, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384958, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384958, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384958, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384958, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384958, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384958, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384958, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384958, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384958, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384958, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384958, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384958, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384958, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384958, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384958, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384958, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384958, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384958, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384958, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384958, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384958, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384958, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384958, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384958, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384958, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384958, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_384958_valid : ∀ k ∈ group7Mask384958, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (384958 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 46884. -/
noncomputable def v46884 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 0 ⟨7, 384958, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46885. -/
noncomputable def v46885 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 1 ⟨7, 384958, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46886. -/
noncomputable def v46886 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 2 ⟨7, 384958, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46887. -/
noncomputable def v46887 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 3 ⟨7, 384958, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46888. -/
noncomputable def v46888 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 4 ⟨7, 384958, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46889. -/
noncomputable def v46889 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 5 ⟨7, 384958, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46890. -/
noncomputable def v46890 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 6 ⟨7, 384958, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46891. -/
noncomputable def v46891 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 7 ⟨7, 384958, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46892. -/
noncomputable def v46892 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 8 ⟨7, 384958, 1, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46893. -/
noncomputable def v46893 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 9 ⟨7, 384958, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46894. -/
noncomputable def v46894 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 10 ⟨7, 384958, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46895. -/
noncomputable def v46895 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 11 ⟨7, 384958, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46896. -/
noncomputable def v46896 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 12 ⟨7, 384958, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46897. -/
noncomputable def v46897 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 13 ⟨7, 384958, 2, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46898. -/
noncomputable def v46898 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 14 ⟨7, 384958, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46899. -/
noncomputable def v46899 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 15 ⟨7, 384958, 2, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46900. -/
noncomputable def v46900 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 16 ⟨7, 384958, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46901. -/
noncomputable def v46901 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 17 ⟨7, 384958, 2, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46902. -/
noncomputable def v46902 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 18 ⟨7, 384958, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46903. -/
noncomputable def v46903 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 19 ⟨7, 384958, 2, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46904. -/
noncomputable def v46904 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 20 ⟨7, 384958, 2, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46905. -/
noncomputable def v46905 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 21 ⟨7, 384958, 2, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46906. -/
noncomputable def v46906 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 22 ⟨7, 384958, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46907. -/
noncomputable def v46907 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 23 ⟨7, 384958, 2, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46908. -/
noncomputable def v46908 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 24 ⟨7, 384958, 2, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46909. -/
noncomputable def v46909 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 25 ⟨7, 384958, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46910. -/
noncomputable def v46910 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 26 ⟨7, 384958, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46911. -/
noncomputable def v46911 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 27 ⟨7, 384958, 4, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46912. -/
noncomputable def v46912 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 28 ⟨7, 384958, 4, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46913. -/
noncomputable def v46913 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 29 ⟨7, 384958, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46914. -/
noncomputable def v46914 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 30 ⟨7, 384958, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46915. -/
noncomputable def v46915 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 31 ⟨7, 384958, 4, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46916. -/
noncomputable def v46916 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 32 ⟨7, 384958, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46917. -/
noncomputable def v46917 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 33 ⟨7, 384958, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46918. -/
noncomputable def v46918 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 34 ⟨7, 384958, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46919. -/
noncomputable def v46919 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 35 ⟨7, 384958, 5, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46920. -/
noncomputable def v46920 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 36 ⟨7, 384958, 5, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46921. -/
noncomputable def v46921 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 37 ⟨7, 384958, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46922. -/
noncomputable def v46922 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 38 ⟨7, 384958, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46923. -/
noncomputable def v46923 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 39 ⟨7, 384958, 5, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46924. -/
noncomputable def v46924 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 40 ⟨7, 384958, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46925. -/
noncomputable def v46925 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 41 ⟨7, 384958, 5, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46926. -/
noncomputable def v46926 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 42 ⟨7, 384958, 7, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46927. -/
noncomputable def v46927 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 43 ⟨7, 384958, 7, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46928. -/
noncomputable def v46928 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 44 ⟨7, 384958, 7, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46929. -/
noncomputable def v46929 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 45 ⟨7, 384958, 7, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46930. -/
noncomputable def v46930 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 46 ⟨7, 384958, 7, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46931. -/
noncomputable def v46931 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 47 ⟨7, 384958, 7, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46932. -/
noncomputable def v46932 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 48 ⟨7, 384958, 7, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46933. -/
noncomputable def v46933 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 49 ⟨7, 384958, 7, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46934. -/
noncomputable def v46934 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 50 ⟨7, 384958, 7, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46935. -/
noncomputable def v46935 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 51 ⟨7, 384958, 7, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46936. -/
noncomputable def v46936 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 52 ⟨7, 384958, 9, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46937. -/
noncomputable def v46937 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 53 ⟨7, 384958, 9, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46938. -/
noncomputable def v46938 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 54 ⟨7, 384958, 9, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46939. -/
noncomputable def v46939 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 55 ⟨7, 384958, 9, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46940. -/
noncomputable def v46940 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 56 ⟨7, 384958, 9, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46941. -/
noncomputable def v46941 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 57 ⟨7, 384958, 9, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46942. -/
noncomputable def v46942 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 58 ⟨7, 384958, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46943. -/
noncomputable def v46943 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 59 ⟨7, 384958, 10, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46944. -/
noncomputable def v46944 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 60 ⟨7, 384958, 10, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46945. -/
noncomputable def v46945 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 61 ⟨7, 384958, 10, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46946. -/
noncomputable def v46946 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 62 ⟨7, 384958, 10, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46947. -/
noncomputable def v46947 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 63 ⟨7, 384958, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46948. -/
noncomputable def v46948 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 64 ⟨7, 384958, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46949. -/
noncomputable def v46949 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 65 ⟨7, 384958, 11, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46950. -/
noncomputable def v46950 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 66 ⟨7, 384958, 11, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46951. -/
noncomputable def v46951 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 67 ⟨7, 384958, 11, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46952. -/
noncomputable def v46952 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 68 ⟨7, 384958, 11, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46953. -/
noncomputable def v46953 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 69 ⟨7, 384958, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46954. -/
noncomputable def v46954 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 70 ⟨7, 384958, 14, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46955. -/
noncomputable def v46955 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 71 ⟨7, 384958, 14, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46956. -/
noncomputable def v46956 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 72 ⟨7, 384958, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46957. -/
noncomputable def v46957 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 73 ⟨7, 384958, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46958. -/
noncomputable def v46958 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 74 ⟨7, 384958, 16, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46959. -/
noncomputable def v46959 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384958 group7_384958_valid 75 ⟨7, 384958, 16, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 384959. -/
noncomputable def group7Mask384959 : List PatternKey := [⟨7, 384959, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 384959, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384959, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384959, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384959, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384959, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384959, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384959, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384959, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384959, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384959, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384959, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384959, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384959, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384959, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384959, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384959, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384959, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384959, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384959, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384959, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384959, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384959, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384959, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384959, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384959, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384959, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384959, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384959, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384959, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384959, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384959, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384959, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384959, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384959, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384959, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384959, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384959, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384959, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384959, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384959, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384959, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384959, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384959, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384959, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_384959_valid : ∀ k ∈ group7Mask384959, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (384959 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 46960. -/
noncomputable def v46960 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 0 ⟨7, 384959, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46961. -/
noncomputable def v46961 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 1 ⟨7, 384959, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46962. -/
noncomputable def v46962 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 2 ⟨7, 384959, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46963. -/
noncomputable def v46963 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 3 ⟨7, 384959, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46964. -/
noncomputable def v46964 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 4 ⟨7, 384959, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46965. -/
noncomputable def v46965 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 5 ⟨7, 384959, 0, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46966. -/
noncomputable def v46966 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 6 ⟨7, 384959, 0, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46967. -/
noncomputable def v46967 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 7 ⟨7, 384959, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46968. -/
noncomputable def v46968 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 8 ⟨7, 384959, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46969. -/
noncomputable def v46969 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 9 ⟨7, 384959, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46970. -/
noncomputable def v46970 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 10 ⟨7, 384959, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46971. -/
noncomputable def v46971 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 11 ⟨7, 384959, 0, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46972. -/
noncomputable def v46972 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 12 ⟨7, 384959, 1, 1, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46973. -/
noncomputable def v46973 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 13 ⟨7, 384959, 1, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46974. -/
noncomputable def v46974 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 14 ⟨7, 384959, 1, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46975. -/
noncomputable def v46975 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 15 ⟨7, 384959, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46976. -/
noncomputable def v46976 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 16 ⟨7, 384959, 1, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46977. -/
noncomputable def v46977 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 17 ⟨7, 384959, 1, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46978. -/
noncomputable def v46978 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 18 ⟨7, 384959, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46979. -/
noncomputable def v46979 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 19 ⟨7, 384959, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46980. -/
noncomputable def v46980 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 20 ⟨7, 384959, 1, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46981. -/
noncomputable def v46981 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 21 ⟨7, 384959, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46982. -/
noncomputable def v46982 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 22 ⟨7, 384959, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46983. -/
noncomputable def v46983 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 23 ⟨7, 384959, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46984. -/
noncomputable def v46984 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 24 ⟨7, 384959, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46985. -/
noncomputable def v46985 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 25 ⟨7, 384959, 2, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46986. -/
noncomputable def v46986 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 26 ⟨7, 384959, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46987. -/
noncomputable def v46987 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 27 ⟨7, 384959, 2, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46988. -/
noncomputable def v46988 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 28 ⟨7, 384959, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46989. -/
noncomputable def v46989 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 29 ⟨7, 384959, 2, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46990. -/
noncomputable def v46990 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 30 ⟨7, 384959, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46991. -/
noncomputable def v46991 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 31 ⟨7, 384959, 2, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46992. -/
noncomputable def v46992 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 32 ⟨7, 384959, 2, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46993. -/
noncomputable def v46993 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 33 ⟨7, 384959, 2, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46994. -/
noncomputable def v46994 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 34 ⟨7, 384959, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46995. -/
noncomputable def v46995 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 35 ⟨7, 384959, 2, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46996. -/
noncomputable def v46996 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 36 ⟨7, 384959, 2, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46997. -/
noncomputable def v46997 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 37 ⟨7, 384959, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46998. -/
noncomputable def v46998 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 38 ⟨7, 384959, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46999. -/
noncomputable def v46999 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 39 ⟨7, 384959, 4, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47000. -/
noncomputable def v47000 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 40 ⟨7, 384959, 4, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47001. -/
noncomputable def v47001 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 41 ⟨7, 384959, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47002. -/
noncomputable def v47002 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 42 ⟨7, 384959, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47003. -/
noncomputable def v47003 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 43 ⟨7, 384959, 4, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47004. -/
noncomputable def v47004 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 44 ⟨7, 384959, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47005. -/
noncomputable def v47005 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 45 ⟨7, 384959, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47006. -/
noncomputable def v47006 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 46 ⟨7, 384959, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47007. -/
noncomputable def v47007 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 47 ⟨7, 384959, 5, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47008. -/
noncomputable def v47008 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 48 ⟨7, 384959, 5, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47009. -/
noncomputable def v47009 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 49 ⟨7, 384959, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47010. -/
noncomputable def v47010 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 50 ⟨7, 384959, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47011. -/
noncomputable def v47011 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 51 ⟨7, 384959, 5, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47012. -/
noncomputable def v47012 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 52 ⟨7, 384959, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47013. -/
noncomputable def v47013 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 53 ⟨7, 384959, 5, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47014. -/
noncomputable def v47014 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 54 ⟨7, 384959, 7, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47015. -/
noncomputable def v47015 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 55 ⟨7, 384959, 7, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47016. -/
noncomputable def v47016 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 56 ⟨7, 384959, 7, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47017. -/
noncomputable def v47017 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 57 ⟨7, 384959, 7, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47018. -/
noncomputable def v47018 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 58 ⟨7, 384959, 7, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47019. -/
noncomputable def v47019 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 59 ⟨7, 384959, 7, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47020. -/
noncomputable def v47020 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 60 ⟨7, 384959, 7, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47021. -/
noncomputable def v47021 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 61 ⟨7, 384959, 7, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47022. -/
noncomputable def v47022 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 62 ⟨7, 384959, 7, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47023. -/
noncomputable def v47023 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 63 ⟨7, 384959, 7, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47024. -/
noncomputable def v47024 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 64 ⟨7, 384959, 9, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47025. -/
noncomputable def v47025 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 65 ⟨7, 384959, 9, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47026. -/
noncomputable def v47026 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 66 ⟨7, 384959, 9, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47027. -/
noncomputable def v47027 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 67 ⟨7, 384959, 9, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47028. -/
noncomputable def v47028 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 68 ⟨7, 384959, 9, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47029. -/
noncomputable def v47029 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 69 ⟨7, 384959, 9, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47030. -/
noncomputable def v47030 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 70 ⟨7, 384959, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47031. -/
noncomputable def v47031 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 71 ⟨7, 384959, 10, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47032. -/
noncomputable def v47032 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 72 ⟨7, 384959, 10, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47033. -/
noncomputable def v47033 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 73 ⟨7, 384959, 10, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47034. -/
noncomputable def v47034 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 74 ⟨7, 384959, 10, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47035. -/
noncomputable def v47035 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 75 ⟨7, 384959, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47036. -/
noncomputable def v47036 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 76 ⟨7, 384959, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47037. -/
noncomputable def v47037 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 77 ⟨7, 384959, 11, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47038. -/
noncomputable def v47038 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 78 ⟨7, 384959, 11, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47039. -/
noncomputable def v47039 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 79 ⟨7, 384959, 11, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47040. -/
noncomputable def v47040 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 80 ⟨7, 384959, 11, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47041. -/
noncomputable def v47041 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 81 ⟨7, 384959, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47042. -/
noncomputable def v47042 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 82 ⟨7, 384959, 14, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47043. -/
noncomputable def v47043 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 83 ⟨7, 384959, 14, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47044. -/
noncomputable def v47044 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 84 ⟨7, 384959, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47045. -/
noncomputable def v47045 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 85 ⟨7, 384959, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47046. -/
noncomputable def v47046 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 86 ⟨7, 384959, 16, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47047. -/
noncomputable def v47047 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384959 group7_384959_valid 87 ⟨7, 384959, 16, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 385022. -/
noncomputable def group7Mask385022 : List PatternKey := [⟨7, 385022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 385022, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    385022, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    385022, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    385022, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    385022, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    385022, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    385022, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    385022, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    385022, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    385022, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    385022, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    385022, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    385022, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    385022, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    385022, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    385022, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    385022, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    385022, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    385022, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    385022, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    385022, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    385022, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    385022, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    385022, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    385022, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    385022, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_385022_valid : ∀ k ∈ group7Mask385022, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (385022 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 47048. -/
noncomputable def v47048 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385022 group7_385022_valid 0 ⟨7, 385022, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47049. -/
noncomputable def v47049 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385022 group7_385022_valid 1 ⟨7, 385022, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47050. -/
noncomputable def v47050 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385022 group7_385022_valid 2 ⟨7, 385022, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47051. -/
noncomputable def v47051 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385022 group7_385022_valid 3 ⟨7, 385022, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47052. -/
noncomputable def v47052 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385022 group7_385022_valid 4 ⟨7, 385022, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47053. -/
noncomputable def v47053 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385022 group7_385022_valid 5 ⟨7, 385022, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47054. -/
noncomputable def v47054 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385022 group7_385022_valid 6 ⟨7, 385022, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47055. -/
noncomputable def v47055 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385022 group7_385022_valid 7 ⟨7, 385022, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47056. -/
noncomputable def v47056 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385022 group7_385022_valid 8 ⟨7, 385022, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47057. -/
noncomputable def v47057 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385022 group7_385022_valid 9 ⟨7, 385022, 1, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47058. -/
noncomputable def v47058 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385022 group7_385022_valid 10 ⟨7, 385022, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47059. -/
noncomputable def v47059 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385022 group7_385022_valid 11 ⟨7, 385022, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47060. -/
noncomputable def v47060 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385022 group7_385022_valid 12 ⟨7, 385022, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47061. -/
noncomputable def v47061 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385022 group7_385022_valid 13 ⟨7, 385022, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47062. -/
noncomputable def v47062 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385022 group7_385022_valid 14 ⟨7, 385022, 2, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47063. -/
noncomputable def v47063 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385022 group7_385022_valid 15 ⟨7, 385022, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47064. -/
noncomputable def v47064 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385022 group7_385022_valid 16 ⟨7, 385022, 2, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47065. -/
noncomputable def v47065 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385022 group7_385022_valid 17 ⟨7, 385022, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47066. -/
noncomputable def v47066 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385022 group7_385022_valid 18 ⟨7, 385022, 2, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47067. -/
noncomputable def v47067 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385022 group7_385022_valid 19 ⟨7, 385022, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47068. -/
noncomputable def v47068 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385022 group7_385022_valid 20 ⟨7, 385022, 2, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47069. -/
noncomputable def v47069 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385022 group7_385022_valid 21 ⟨7, 385022, 2, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47070. -/
noncomputable def v47070 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385022 group7_385022_valid 22 ⟨7, 385022, 2, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47071. -/
noncomputable def v47071 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385022 group7_385022_valid 23 ⟨7, 385022, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47072. -/
noncomputable def v47072 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385022 group7_385022_valid 24 ⟨7, 385022, 2, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47073. -/
noncomputable def v47073 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385022 group7_385022_valid 25 ⟨7, 385022, 2, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47074. -/
noncomputable def v47074 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385022 group7_385022_valid 26 ⟨7, 385022, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47075. -/
noncomputable def v47075 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385022 group7_385022_valid 27 ⟨7, 385022, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47076. -/
noncomputable def v47076 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385022 group7_385022_valid 28 ⟨7, 385022, 4, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47077. -/
noncomputable def v47077 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385022 group7_385022_valid 29 ⟨7, 385022, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47078. -/
noncomputable def v47078 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385022 group7_385022_valid 30 ⟨7, 385022, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47079. -/
noncomputable def v47079 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385022 group7_385022_valid 31 ⟨7, 385022, 4, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47080. -/
noncomputable def v47080 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385022 group7_385022_valid 32 ⟨7, 385022, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47081. -/
noncomputable def v47081 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385022 group7_385022_valid 33 ⟨7, 385022, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47082. -/
noncomputable def v47082 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385022 group7_385022_valid 34 ⟨7, 385022, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47083. -/
noncomputable def v47083 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385022 group7_385022_valid 35 ⟨7, 385022, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47084. -/
noncomputable def v47084 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385022 group7_385022_valid 36 ⟨7, 385022, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47085. -/
noncomputable def v47085 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385022 group7_385022_valid 37 ⟨7, 385022, 5, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47086. -/
noncomputable def v47086 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385022 group7_385022_valid 38 ⟨7, 385022, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47087. -/
noncomputable def v47087 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385022 group7_385022_valid 39 ⟨7, 385022, 5, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47088. -/
noncomputable def v47088 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385022 group7_385022_valid 40 ⟨7, 385022, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47089. -/
noncomputable def v47089 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385022 group7_385022_valid 41 ⟨7, 385022, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47090. -/
noncomputable def v47090 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385022 group7_385022_valid 42 ⟨7, 385022, 11, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47091. -/
noncomputable def v47091 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385022 group7_385022_valid 43 ⟨7, 385022, 11, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47092. -/
noncomputable def v47092 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385022 group7_385022_valid 44 ⟨7, 385022, 11, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47093. -/
noncomputable def v47093 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385022 group7_385022_valid 45 ⟨7, 385022, 11, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47094. -/
noncomputable def v47094 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385022 group7_385022_valid 46 ⟨7, 385022, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47095. -/
noncomputable def v47095 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385022 group7_385022_valid 47 ⟨7, 385022, 14, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47096. -/
noncomputable def v47096 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385022 group7_385022_valid 48 ⟨7, 385022, 14, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47097. -/
noncomputable def v47097 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385022 group7_385022_valid 49 ⟨7, 385022, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47098. -/
noncomputable def v47098 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385022 group7_385022_valid 50 ⟨7, 385022, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47099. -/
noncomputable def v47099 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385022 group7_385022_valid 51 ⟨7, 385022, 16, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47100. -/
noncomputable def v47100 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385022 group7_385022_valid 52 ⟨7, 385022, 16, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 385023. -/
noncomputable def group7Mask385023 : List PatternKey := [⟨7, 385023, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 385023, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    385023, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    385023, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    385023, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    385023, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    385023, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    385023, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    385023, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    385023, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    385023, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    385023, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    385023, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    385023, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    385023, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    385023, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    385023, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    385023, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    385023, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    385023, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    385023, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    385023, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    385023, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    385023, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    385023, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    385023, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    385023, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    385023, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    385023, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    385023, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    385023, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    385023, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_385023_valid : ∀ k ∈ group7Mask385023, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (385023 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 47101. -/
noncomputable def v47101 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 0 ⟨7, 385023, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47102. -/
noncomputable def v47102 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 1 ⟨7, 385023, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47103. -/
noncomputable def v47103 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 2 ⟨7, 385023, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47104. -/
noncomputable def v47104 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 3 ⟨7, 385023, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47105. -/
noncomputable def v47105 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 4 ⟨7, 385023, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47106. -/
noncomputable def v47106 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 5 ⟨7, 385023, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47107. -/
noncomputable def v47107 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 6 ⟨7, 385023, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47108. -/
noncomputable def v47108 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 7 ⟨7, 385023, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47109. -/
noncomputable def v47109 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 8 ⟨7, 385023, 0, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47110. -/
noncomputable def v47110 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 9 ⟨7, 385023, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47111. -/
noncomputable def v47111 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 10 ⟨7, 385023, 1, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47112. -/
noncomputable def v47112 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 11 ⟨7, 385023, 1, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47113. -/
noncomputable def v47113 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 12 ⟨7, 385023, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47114. -/
noncomputable def v47114 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 13 ⟨7, 385023, 1, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47115. -/
noncomputable def v47115 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 14 ⟨7, 385023, 1, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47116. -/
noncomputable def v47116 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 15 ⟨7, 385023, 1, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47117. -/
noncomputable def v47117 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 16 ⟨7, 385023, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47118. -/
noncomputable def v47118 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 17 ⟨7, 385023, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47119. -/
noncomputable def v47119 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 18 ⟨7, 385023, 1, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47120. -/
noncomputable def v47120 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 19 ⟨7, 385023, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47121. -/
noncomputable def v47121 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 20 ⟨7, 385023, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47122. -/
noncomputable def v47122 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 21 ⟨7, 385023, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47123. -/
noncomputable def v47123 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 22 ⟨7, 385023, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47124. -/
noncomputable def v47124 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 23 ⟨7, 385023, 2, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47125. -/
noncomputable def v47125 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 24 ⟨7, 385023, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47126. -/
noncomputable def v47126 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 25 ⟨7, 385023, 2, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47127. -/
noncomputable def v47127 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 26 ⟨7, 385023, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47128. -/
noncomputable def v47128 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 27 ⟨7, 385023, 2, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47129. -/
noncomputable def v47129 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 28 ⟨7, 385023, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47130. -/
noncomputable def v47130 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 29 ⟨7, 385023, 2, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47131. -/
noncomputable def v47131 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 30 ⟨7, 385023, 2, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47132. -/
noncomputable def v47132 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 31 ⟨7, 385023, 2, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47133. -/
noncomputable def v47133 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 32 ⟨7, 385023, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47134. -/
noncomputable def v47134 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 33 ⟨7, 385023, 2, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47135. -/
noncomputable def v47135 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 34 ⟨7, 385023, 2, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47136. -/
noncomputable def v47136 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 35 ⟨7, 385023, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47137. -/
noncomputable def v47137 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 36 ⟨7, 385023, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47138. -/
noncomputable def v47138 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 37 ⟨7, 385023, 4, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47139. -/
noncomputable def v47139 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 38 ⟨7, 385023, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47140. -/
noncomputable def v47140 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 39 ⟨7, 385023, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47141. -/
noncomputable def v47141 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 40 ⟨7, 385023, 4, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47142. -/
noncomputable def v47142 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 41 ⟨7, 385023, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47143. -/
noncomputable def v47143 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 42 ⟨7, 385023, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47144. -/
noncomputable def v47144 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 43 ⟨7, 385023, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47145. -/
noncomputable def v47145 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 44 ⟨7, 385023, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47146. -/
noncomputable def v47146 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 45 ⟨7, 385023, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47147. -/
noncomputable def v47147 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 46 ⟨7, 385023, 5, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47148. -/
noncomputable def v47148 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 47 ⟨7, 385023, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47149. -/
noncomputable def v47149 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 48 ⟨7, 385023, 5, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47150. -/
noncomputable def v47150 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 49 ⟨7, 385023, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47151. -/
noncomputable def v47151 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 50 ⟨7, 385023, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47152. -/
noncomputable def v47152 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 51 ⟨7, 385023, 11, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47153. -/
noncomputable def v47153 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 52 ⟨7, 385023, 11, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47154. -/
noncomputable def v47154 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 53 ⟨7, 385023, 11, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47155. -/
noncomputable def v47155 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 54 ⟨7, 385023, 11, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47156. -/
noncomputable def v47156 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 55 ⟨7, 385023, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47157. -/
noncomputable def v47157 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 56 ⟨7, 385023, 14, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47158. -/
noncomputable def v47158 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 57 ⟨7, 385023, 14, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47159. -/
noncomputable def v47159 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 58 ⟨7, 385023, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47160. -/
noncomputable def v47160 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 59 ⟨7, 385023, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47161. -/
noncomputable def v47161 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 60 ⟨7, 385023, 16, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47162. -/
noncomputable def v47162 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask385023 group7_385023_valid 61 ⟨7, 385023, 16, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 393149. -/
noncomputable def group7Mask393149 : List PatternKey := [⟨7, 393149, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 393149, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393149, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    393149, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393149, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    393149, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393149, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    393149, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393149, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    393149, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393149, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    393149, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393149, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    393149, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393149, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    393149, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393149, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    393149, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393149, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    393149, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393149, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    393149, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393149, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    393149, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393149, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    393149, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393149, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    393149, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393149, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    393149, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393149, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_393149_valid : ∀ k ∈ group7Mask393149, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (393149 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 47163. -/
noncomputable def v47163 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393149 group7_393149_valid 0 ⟨7, 393149, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47164. -/
noncomputable def v47164 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393149 group7_393149_valid 1 ⟨7, 393149, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47165. -/
noncomputable def v47165 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393149 group7_393149_valid 2 ⟨7, 393149, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47166. -/
noncomputable def v47166 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393149 group7_393149_valid 3 ⟨7, 393149, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47167. -/
noncomputable def v47167 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393149 group7_393149_valid 4 ⟨7, 393149, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47168. -/
noncomputable def v47168 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393149 group7_393149_valid 5 ⟨7, 393149, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47169. -/
noncomputable def v47169 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393149 group7_393149_valid 6 ⟨7, 393149, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47170. -/
noncomputable def v47170 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393149 group7_393149_valid 7 ⟨7, 393149, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47171. -/
noncomputable def v47171 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393149 group7_393149_valid 8 ⟨7, 393149, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47172. -/
noncomputable def v47172 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393149 group7_393149_valid 9 ⟨7, 393149, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47173. -/
noncomputable def v47173 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393149 group7_393149_valid 10 ⟨7, 393149, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47174. -/
noncomputable def v47174 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393149 group7_393149_valid 11 ⟨7, 393149, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47175. -/
noncomputable def v47175 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393149 group7_393149_valid 12 ⟨7, 393149, 2, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47176. -/
noncomputable def v47176 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393149 group7_393149_valid 13 ⟨7, 393149, 2, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47177. -/
noncomputable def v47177 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393149 group7_393149_valid 14 ⟨7, 393149, 2, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47178. -/
noncomputable def v47178 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393149 group7_393149_valid 15 ⟨7, 393149, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47179. -/
noncomputable def v47179 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393149 group7_393149_valid 16 ⟨7, 393149, 2, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47180. -/
noncomputable def v47180 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393149 group7_393149_valid 17 ⟨7, 393149, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47181. -/
noncomputable def v47181 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393149 group7_393149_valid 18 ⟨7, 393149, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47182. -/
noncomputable def v47182 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393149 group7_393149_valid 19 ⟨7, 393149, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47183. -/
noncomputable def v47183 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393149 group7_393149_valid 20 ⟨7, 393149, 5, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47184. -/
noncomputable def v47184 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393149 group7_393149_valid 21 ⟨7, 393149, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47185. -/
noncomputable def v47185 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393149 group7_393149_valid 22 ⟨7, 393149, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47186. -/
noncomputable def v47186 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393149 group7_393149_valid 23 ⟨7, 393149, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47187. -/
noncomputable def v47187 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393149 group7_393149_valid 24 ⟨7, 393149, 11, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47188. -/
noncomputable def v47188 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393149 group7_393149_valid 25 ⟨7, 393149, 11, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47189. -/
noncomputable def v47189 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393149 group7_393149_valid 26 ⟨7, 393149, 11, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47190. -/
noncomputable def v47190 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393149 group7_393149_valid 27 ⟨7, 393149, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47191. -/
noncomputable def v47191 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393149 group7_393149_valid 28 ⟨7, 393149, 14, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47192. -/
noncomputable def v47192 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393149 group7_393149_valid 29 ⟨7, 393149, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47193. -/
noncomputable def v47193 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393149 group7_393149_valid 30 ⟨7, 393149, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 393151. -/
noncomputable def group7Mask393151 : List PatternKey := [⟨7, 393151, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 393151, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393151, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    393151, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393151, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    393151, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393151, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    393151, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393151, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    393151, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393151, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    393151, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393151, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    393151, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393151, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    393151, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393151, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    393151, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393151, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    393151, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393151, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    393151, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393151, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    393151, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393151, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    393151, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393151, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    393151, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393151, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    393151, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393151, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    393151, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393151, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    393151, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_393151_valid : ∀ k ∈ group7Mask393151, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (393151 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 47194. -/
noncomputable def v47194 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393151 group7_393151_valid 0 ⟨7, 393151, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47195. -/
noncomputable def v47195 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393151 group7_393151_valid 1 ⟨7, 393151, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47196. -/
noncomputable def v47196 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393151 group7_393151_valid 2 ⟨7, 393151, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47197. -/
noncomputable def v47197 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393151 group7_393151_valid 3 ⟨7, 393151, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47198. -/
noncomputable def v47198 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393151 group7_393151_valid 4 ⟨7, 393151, 0, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47199. -/
noncomputable def v47199 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393151 group7_393151_valid 5 ⟨7, 393151, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47200. -/
noncomputable def v47200 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393151 group7_393151_valid 6 ⟨7, 393151, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47201. -/
noncomputable def v47201 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393151 group7_393151_valid 7 ⟨7, 393151, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47202. -/
noncomputable def v47202 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393151 group7_393151_valid 8 ⟨7, 393151, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47203. -/
noncomputable def v47203 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393151 group7_393151_valid 9 ⟨7, 393151, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47204. -/
noncomputable def v47204 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393151 group7_393151_valid 10 ⟨7, 393151, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47205. -/
noncomputable def v47205 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393151 group7_393151_valid 11 ⟨7, 393151, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47206. -/
noncomputable def v47206 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393151 group7_393151_valid 12 ⟨7, 393151, 2, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47207. -/
noncomputable def v47207 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393151 group7_393151_valid 13 ⟨7, 393151, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47208. -/
noncomputable def v47208 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393151 group7_393151_valid 14 ⟨7, 393151, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47209. -/
noncomputable def v47209 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393151 group7_393151_valid 15 ⟨7, 393151, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47210. -/
noncomputable def v47210 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393151 group7_393151_valid 16 ⟨7, 393151, 2, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47211. -/
noncomputable def v47211 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393151 group7_393151_valid 17 ⟨7, 393151, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47212. -/
noncomputable def v47212 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393151 group7_393151_valid 18 ⟨7, 393151, 5, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47213. -/
noncomputable def v47213 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393151 group7_393151_valid 19 ⟨7, 393151, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47214. -/
noncomputable def v47214 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393151 group7_393151_valid 20 ⟨7, 393151, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47215. -/
noncomputable def v47215 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393151 group7_393151_valid 21 ⟨7, 393151, 7, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47216. -/
noncomputable def v47216 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393151 group7_393151_valid 22 ⟨7, 393151, 7, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47217. -/
noncomputable def v47217 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393151 group7_393151_valid 23 ⟨7, 393151, 7, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47218. -/
noncomputable def v47218 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393151 group7_393151_valid 24 ⟨7, 393151, 7, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47219. -/
noncomputable def v47219 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393151 group7_393151_valid 25 ⟨7, 393151, 7, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47220. -/
noncomputable def v47220 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393151 group7_393151_valid 26 ⟨7, 393151, 7, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47221. -/
noncomputable def v47221 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393151 group7_393151_valid 27 ⟨7, 393151, 7, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47222. -/
noncomputable def v47222 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393151 group7_393151_valid 28 ⟨7, 393151, 7, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47223. -/
noncomputable def v47223 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393151 group7_393151_valid 29 ⟨7, 393151, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47224. -/
noncomputable def v47224 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393151 group7_393151_valid 30 ⟨7, 393151, 10, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47225. -/
noncomputable def v47225 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393151 group7_393151_valid 31 ⟨7, 393151, 10, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47226. -/
noncomputable def v47226 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393151 group7_393151_valid 32 ⟨7, 393151, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47227. -/
noncomputable def v47227 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393151 group7_393151_valid 33 ⟨7, 393151, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 393215. -/
noncomputable def group7Mask393215 : List PatternKey := [⟨7, 393215, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 393215, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393215, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    393215, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393215, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    393215, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393215, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    393215, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393215, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    393215, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393215, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    393215, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393215, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    393215, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393215, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    393215, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393215, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    393215, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393215, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    393215, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_393215_valid : ∀ k ∈ group7Mask393215, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (393215 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 47228. -/
noncomputable def v47228 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393215 group7_393215_valid 0 ⟨7, 393215, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47229. -/
noncomputable def v47229 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393215 group7_393215_valid 1 ⟨7, 393215, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47230. -/
noncomputable def v47230 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393215 group7_393215_valid 2 ⟨7, 393215, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47231. -/
noncomputable def v47231 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393215 group7_393215_valid 3 ⟨7, 393215, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47232. -/
noncomputable def v47232 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393215 group7_393215_valid 4 ⟨7, 393215, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47233. -/
noncomputable def v47233 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393215 group7_393215_valid 5 ⟨7, 393215, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47234. -/
noncomputable def v47234 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393215 group7_393215_valid 6 ⟨7, 393215, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47235. -/
noncomputable def v47235 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393215 group7_393215_valid 7 ⟨7, 393215, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47236. -/
noncomputable def v47236 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393215 group7_393215_valid 8 ⟨7, 393215, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47237. -/
noncomputable def v47237 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393215 group7_393215_valid 9 ⟨7, 393215, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47238. -/
noncomputable def v47238 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393215 group7_393215_valid 10 ⟨7, 393215, 2, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47239. -/
noncomputable def v47239 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393215 group7_393215_valid 11 ⟨7, 393215, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47240. -/
noncomputable def v47240 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393215 group7_393215_valid 12 ⟨7, 393215, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47241. -/
noncomputable def v47241 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393215 group7_393215_valid 13 ⟨7, 393215, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47242. -/
noncomputable def v47242 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393215 group7_393215_valid 14 ⟨7, 393215, 2, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47243. -/
noncomputable def v47243 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393215 group7_393215_valid 15 ⟨7, 393215, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47244. -/
noncomputable def v47244 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393215 group7_393215_valid 16 ⟨7, 393215, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47245. -/
noncomputable def v47245 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393215 group7_393215_valid 17 ⟨7, 393215, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47246. -/
noncomputable def v47246 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393215 group7_393215_valid 18 ⟨7, 393215, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47247. -/
noncomputable def v47247 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask393215 group7_393215_valid 19 ⟨7, 393215, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 425917. -/
noncomputable def group7Mask425917 : List PatternKey := [⟨7, 425917, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 425917, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425917, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    425917, 0, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425917, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    425917, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425917, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    425917, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425917, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    425917, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425917, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    425917, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425917, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    425917, 2, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425917, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    425917, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425917, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    425917, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425917, 11, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    425917, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425917, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    425917, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_425917_valid : ∀ k ∈ group7Mask425917, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (425917 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 47248. -/
noncomputable def v47248 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425917 group7_425917_valid 0 ⟨7, 425917, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47249. -/
noncomputable def v47249 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425917 group7_425917_valid 1 ⟨7, 425917, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47250. -/
noncomputable def v47250 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425917 group7_425917_valid 2 ⟨7, 425917, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47251. -/
noncomputable def v47251 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425917 group7_425917_valid 3 ⟨7, 425917, 0, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47252. -/
noncomputable def v47252 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425917 group7_425917_valid 4 ⟨7, 425917, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47253. -/
noncomputable def v47253 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425917 group7_425917_valid 5 ⟨7, 425917, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47254. -/
noncomputable def v47254 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425917 group7_425917_valid 6 ⟨7, 425917, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47255. -/
noncomputable def v47255 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425917 group7_425917_valid 7 ⟨7, 425917, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47256. -/
noncomputable def v47256 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425917 group7_425917_valid 8 ⟨7, 425917, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47257. -/
noncomputable def v47257 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425917 group7_425917_valid 9 ⟨7, 425917, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47258. -/
noncomputable def v47258 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425917 group7_425917_valid 10 ⟨7, 425917, 2, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47259. -/
noncomputable def v47259 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425917 group7_425917_valid 11 ⟨7, 425917, 2, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47260. -/
noncomputable def v47260 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425917 group7_425917_valid 12 ⟨7, 425917, 2, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47261. -/
noncomputable def v47261 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425917 group7_425917_valid 13 ⟨7, 425917, 2, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47262. -/
noncomputable def v47262 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425917 group7_425917_valid 14 ⟨7, 425917, 2, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47263. -/
noncomputable def v47263 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425917 group7_425917_valid 15 ⟨7, 425917, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47264. -/
noncomputable def v47264 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425917 group7_425917_valid 16 ⟨7, 425917, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47265. -/
noncomputable def v47265 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425917 group7_425917_valid 17 ⟨7, 425917, 11, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47266. -/
noncomputable def v47266 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425917 group7_425917_valid 18 ⟨7, 425917, 11, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47267. -/
noncomputable def v47267 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425917 group7_425917_valid 19 ⟨7, 425917, 11, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47268. -/
noncomputable def v47268 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425917 group7_425917_valid 20 ⟨7, 425917, 17, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47269. -/
noncomputable def v47269 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425917 group7_425917_valid 21 ⟨7, 425917, 17, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 425919. -/
noncomputable def group7Mask425919 : List PatternKey := [⟨7, 425919, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 425919, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425919, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    425919, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425919, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    425919, 0, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425919, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    425919, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425919, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    425919, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425919, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    425919, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425919, 2, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    425919, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425919, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    425919, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425919, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    425919, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425919, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    425919, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425919, 7, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    425919, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425919, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    425919, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_425919_valid : ∀ k ∈ group7Mask425919, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (425919 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 47270. -/
noncomputable def v47270 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425919 group7_425919_valid 0 ⟨7, 425919, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47271. -/
noncomputable def v47271 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425919 group7_425919_valid 1 ⟨7, 425919, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47272. -/
noncomputable def v47272 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425919 group7_425919_valid 2 ⟨7, 425919, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47273. -/
noncomputable def v47273 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425919 group7_425919_valid 3 ⟨7, 425919, 0, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47274. -/
noncomputable def v47274 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425919 group7_425919_valid 4 ⟨7, 425919, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47275. -/
noncomputable def v47275 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425919 group7_425919_valid 5 ⟨7, 425919, 0, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47276. -/
noncomputable def v47276 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425919 group7_425919_valid 6 ⟨7, 425919, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47277. -/
noncomputable def v47277 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425919 group7_425919_valid 7 ⟨7, 425919, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47278. -/
noncomputable def v47278 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425919 group7_425919_valid 8 ⟨7, 425919, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47279. -/
noncomputable def v47279 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425919 group7_425919_valid 9 ⟨7, 425919, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47280. -/
noncomputable def v47280 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425919 group7_425919_valid 10 ⟨7, 425919, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47281. -/
noncomputable def v47281 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425919 group7_425919_valid 11 ⟨7, 425919, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47282. -/
noncomputable def v47282 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425919 group7_425919_valid 12 ⟨7, 425919, 2, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47283. -/
noncomputable def v47283 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425919 group7_425919_valid 13 ⟨7, 425919, 2, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47284. -/
noncomputable def v47284 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425919 group7_425919_valid 14 ⟨7, 425919, 7, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47285. -/
noncomputable def v47285 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425919 group7_425919_valid 15 ⟨7, 425919, 7, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47286. -/
noncomputable def v47286 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425919 group7_425919_valid 16 ⟨7, 425919, 7, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47287. -/
noncomputable def v47287 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425919 group7_425919_valid 17 ⟨7, 425919, 7, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47288. -/
noncomputable def v47288 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425919 group7_425919_valid 18 ⟨7, 425919, 7, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47289. -/
noncomputable def v47289 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425919 group7_425919_valid 19 ⟨7, 425919, 7, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47290. -/
noncomputable def v47290 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425919 group7_425919_valid 20 ⟨7, 425919, 7, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47291. -/
noncomputable def v47291 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425919 group7_425919_valid 21 ⟨7, 425919, 7, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47292. -/
noncomputable def v47292 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425919 group7_425919_valid 22 ⟨7, 425919, 17, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47293. -/
noncomputable def v47293 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425919 group7_425919_valid 23 ⟨7, 425919, 17, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 425983. -/
noncomputable def group7Mask425983 : List PatternKey := [⟨7, 425983, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 425983, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425983, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    425983, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425983, 0, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    425983, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425983, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    425983, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425983, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    425983, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425983, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    425983, 2, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425983, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    425983, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425983, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_425983_valid : ∀ k ∈ group7Mask425983, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (425983 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 47294. -/
noncomputable def v47294 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425983 group7_425983_valid 0 ⟨7, 425983, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47295. -/
noncomputable def v47295 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425983 group7_425983_valid 1 ⟨7, 425983, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47296. -/
noncomputable def v47296 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425983 group7_425983_valid 2 ⟨7, 425983, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47297. -/
noncomputable def v47297 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425983 group7_425983_valid 3 ⟨7, 425983, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47298. -/
noncomputable def v47298 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425983 group7_425983_valid 4 ⟨7, 425983, 0, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47299. -/
noncomputable def v47299 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425983 group7_425983_valid 5 ⟨7, 425983, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47300. -/
noncomputable def v47300 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425983 group7_425983_valid 6 ⟨7, 425983, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47301. -/
noncomputable def v47301 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425983 group7_425983_valid 7 ⟨7, 425983, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47302. -/
noncomputable def v47302 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425983 group7_425983_valid 8 ⟨7, 425983, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47303. -/
noncomputable def v47303 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425983 group7_425983_valid 9 ⟨7, 425983, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47304. -/
noncomputable def v47304 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425983 group7_425983_valid 10 ⟨7, 425983, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47305. -/
noncomputable def v47305 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425983 group7_425983_valid 11 ⟨7, 425983, 2, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47306. -/
noncomputable def v47306 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425983 group7_425983_valid 12 ⟨7, 425983, 2, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47307. -/
noncomputable def v47307 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425983 group7_425983_valid 13 ⟨7, 425983, 17, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47308. -/
noncomputable def v47308 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask425983 group7_425983_valid 14 ⟨7, 425983, 17, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 452606. -/
noncomputable def group7Mask452606 : List PatternKey := [⟨7, 452606, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 452606, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 452606, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    452606, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 452606, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    452606, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 452606, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    452606, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 452606, 1, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    452606, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 452606, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    452606, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_452606_valid : ∀ k ∈ group7Mask452606, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (452606 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 47309. -/
noncomputable def v47309 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask452606 group7_452606_valid 0 ⟨7, 452606, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47310. -/
noncomputable def v47310 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask452606 group7_452606_valid 1 ⟨7, 452606, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47311. -/
noncomputable def v47311 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask452606 group7_452606_valid 2 ⟨7, 452606, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47312. -/
noncomputable def v47312 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask452606 group7_452606_valid 3 ⟨7, 452606, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47313. -/
noncomputable def v47313 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask452606 group7_452606_valid 4 ⟨7, 452606, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47314. -/
noncomputable def v47314 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask452606 group7_452606_valid 5 ⟨7, 452606, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47315. -/
noncomputable def v47315 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask452606 group7_452606_valid 6 ⟨7, 452606, 1, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47316. -/
noncomputable def v47316 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask452606 group7_452606_valid 7 ⟨7, 452606, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47317. -/
noncomputable def v47317 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask452606 group7_452606_valid 8 ⟨7, 452606, 1, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47318. -/
noncomputable def v47318 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask452606 group7_452606_valid 9 ⟨7, 452606, 13, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47319. -/
noncomputable def v47319 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask452606 group7_452606_valid 10 ⟨7, 452606, 13, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47320. -/
noncomputable def v47320 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask452606 group7_452606_valid 11 ⟨7, 452606, 13, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 452607. -/
noncomputable def group7Mask452607 : List PatternKey := [⟨7, 452607, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 452607, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 452607, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    452607, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 452607, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    452607, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 452607, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    452607, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 452607, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    452607, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 452607, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    452607, 1, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 452607, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    452607, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 452607, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_452607_valid : ∀ k ∈ group7Mask452607, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (452607 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 47321. -/
noncomputable def v47321 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask452607 group7_452607_valid 0 ⟨7, 452607, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47322. -/
noncomputable def v47322 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask452607 group7_452607_valid 1 ⟨7, 452607, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47323. -/
noncomputable def v47323 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask452607 group7_452607_valid 2 ⟨7, 452607, 0, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47324. -/
noncomputable def v47324 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask452607 group7_452607_valid 3 ⟨7, 452607, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47325. -/
noncomputable def v47325 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask452607 group7_452607_valid 4 ⟨7, 452607, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47326. -/
noncomputable def v47326 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask452607 group7_452607_valid 5 ⟨7, 452607, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47327. -/
noncomputable def v47327 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask452607 group7_452607_valid 6 ⟨7, 452607, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47328. -/
noncomputable def v47328 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask452607 group7_452607_valid 7 ⟨7, 452607, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47329. -/
noncomputable def v47329 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask452607 group7_452607_valid 8 ⟨7, 452607, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47330. -/
noncomputable def v47330 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask452607 group7_452607_valid 9 ⟨7, 452607, 1, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47331. -/
noncomputable def v47331 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask452607 group7_452607_valid 10 ⟨7, 452607, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47332. -/
noncomputable def v47332 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask452607 group7_452607_valid 11 ⟨7, 452607, 1, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47333. -/
noncomputable def v47333 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask452607 group7_452607_valid 12 ⟨7, 452607, 13, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47334. -/
noncomputable def v47334 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask452607 group7_452607_valid 13 ⟨7, 452607, 13, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47335. -/
noncomputable def v47335 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask452607 group7_452607_valid 14 ⟨7, 452607, 13, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 454463. -/
noncomputable def group7Mask454463 : List PatternKey := [⟨7, 454463, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 454463, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454463, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454463, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454463, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454463, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454463, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454463, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454463, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454463, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454463, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454463, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454463, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454463, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454463, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454463, 8, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454463, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454463, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_454463_valid : ∀ k ∈ group7Mask454463, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (454463 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 47336. -/
noncomputable def v47336 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454463 group7_454463_valid 0 ⟨7, 454463, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47337. -/
noncomputable def v47337 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454463 group7_454463_valid 1 ⟨7, 454463, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47338. -/
noncomputable def v47338 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454463 group7_454463_valid 2 ⟨7, 454463, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47339. -/
noncomputable def v47339 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454463 group7_454463_valid 3 ⟨7, 454463, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47340. -/
noncomputable def v47340 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454463 group7_454463_valid 4 ⟨7, 454463, 0, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47341. -/
noncomputable def v47341 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454463 group7_454463_valid 5 ⟨7, 454463, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47342. -/
noncomputable def v47342 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454463 group7_454463_valid 6 ⟨7, 454463, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47343. -/
noncomputable def v47343 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454463 group7_454463_valid 7 ⟨7, 454463, 0, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47344. -/
noncomputable def v47344 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454463 group7_454463_valid 8 ⟨7, 454463, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47345. -/
noncomputable def v47345 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454463 group7_454463_valid 9 ⟨7, 454463, 0, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47346. -/
noncomputable def v47346 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454463 group7_454463_valid 10 ⟨7, 454463, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47347. -/
noncomputable def v47347 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454463 group7_454463_valid 11 ⟨7, 454463, 8, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47348. -/
noncomputable def v47348 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454463 group7_454463_valid 12 ⟨7, 454463, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47349. -/
noncomputable def v47349 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454463 group7_454463_valid 13 ⟨7, 454463, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47350. -/
noncomputable def v47350 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454463 group7_454463_valid 14 ⟨7, 454463, 8, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47351. -/
noncomputable def v47351 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454463 group7_454463_valid 15 ⟨7, 454463, 8, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47352. -/
noncomputable def v47352 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454463 group7_454463_valid 16 ⟨7, 454463, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47353. -/
noncomputable def v47353 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454463 group7_454463_valid 17 ⟨7, 454463, 10, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 454524. -/
noncomputable def group7Mask454524 : List PatternKey := [⟨7, 454524, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 454524, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454524, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454524, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454524, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454524, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454524, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454524, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454524, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454524, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454524, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454524, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_454524_valid : ∀ k ∈ group7Mask454524, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (454524 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 47354. -/
noncomputable def v47354 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454524 group7_454524_valid 0 ⟨7, 454524, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47355. -/
noncomputable def v47355 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454524 group7_454524_valid 1 ⟨7, 454524, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47356. -/
noncomputable def v47356 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454524 group7_454524_valid 2 ⟨7, 454524, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47357. -/
noncomputable def v47357 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454524 group7_454524_valid 3 ⟨7, 454524, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47358. -/
noncomputable def v47358 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454524 group7_454524_valid 4 ⟨7, 454524, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47359. -/
noncomputable def v47359 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454524 group7_454524_valid 5 ⟨7, 454524, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47360. -/
noncomputable def v47360 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454524 group7_454524_valid 6 ⟨7, 454524, 2, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47361. -/
noncomputable def v47361 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454524 group7_454524_valid 7 ⟨7, 454524, 2, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47362. -/
noncomputable def v47362 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454524 group7_454524_valid 8 ⟨7, 454524, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47363. -/
noncomputable def v47363 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454524 group7_454524_valid 9 ⟨7, 454524, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47364. -/
noncomputable def v47364 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454524 group7_454524_valid 10 ⟨7, 454524, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47365. -/
noncomputable def v47365 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454524 group7_454524_valid 11 ⟨7, 454524, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 454525. -/
noncomputable def group7Mask454525 : List PatternKey := [⟨7, 454525, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 454525, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454525, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454525, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454525, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454525, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454525, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454525, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454525, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454525, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454525, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454525, 2, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454525, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454525, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454525, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454525, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454525, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454525, 3, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454525, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454525, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454525, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454525, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454525, 4, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 4, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454525, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454525, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454525, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454525, 5, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454525, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454525, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454525, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454525, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 13, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454525, 13, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454525, 14, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454525, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_454525_valid : ∀ k ∈ group7Mask454525, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (454525 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 47366. -/
noncomputable def v47366 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 0 ⟨7, 454525, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47367. -/
noncomputable def v47367 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 1 ⟨7, 454525, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47368. -/
noncomputable def v47368 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 2 ⟨7, 454525, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47369. -/
noncomputable def v47369 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 3 ⟨7, 454525, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47370. -/
noncomputable def v47370 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 4 ⟨7, 454525, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47371. -/
noncomputable def v47371 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 5 ⟨7, 454525, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47372. -/
noncomputable def v47372 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 6 ⟨7, 454525, 0, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47373. -/
noncomputable def v47373 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 7 ⟨7, 454525, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47374. -/
noncomputable def v47374 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 8 ⟨7, 454525, 0, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47375. -/
noncomputable def v47375 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 9 ⟨7, 454525, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47376. -/
noncomputable def v47376 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 10 ⟨7, 454525, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47377. -/
noncomputable def v47377 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 11 ⟨7, 454525, 2, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47378. -/
noncomputable def v47378 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 12 ⟨7, 454525, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47379. -/
noncomputable def v47379 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 13 ⟨7, 454525, 2, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47380. -/
noncomputable def v47380 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 14 ⟨7, 454525, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47381. -/
noncomputable def v47381 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 15 ⟨7, 454525, 2, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47382. -/
noncomputable def v47382 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 16 ⟨7, 454525, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47383. -/
noncomputable def v47383 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 17 ⟨7, 454525, 2, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47384. -/
noncomputable def v47384 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 18 ⟨7, 454525, 2, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47385. -/
noncomputable def v47385 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 19 ⟨7, 454525, 2, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47386. -/
noncomputable def v47386 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 20 ⟨7, 454525, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47387. -/
noncomputable def v47387 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 21 ⟨7, 454525, 2, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47388. -/
noncomputable def v47388 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 22 ⟨7, 454525, 2, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47389. -/
noncomputable def v47389 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 23 ⟨7, 454525, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47390. -/
noncomputable def v47390 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 24 ⟨7, 454525, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47391. -/
noncomputable def v47391 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 25 ⟨7, 454525, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47392. -/
noncomputable def v47392 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 26 ⟨7, 454525, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47393. -/
noncomputable def v47393 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 27 ⟨7, 454525, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47394. -/
noncomputable def v47394 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 28 ⟨7, 454525, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47395. -/
noncomputable def v47395 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 29 ⟨7, 454525, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47396. -/
noncomputable def v47396 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 30 ⟨7, 454525, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47397. -/
noncomputable def v47397 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 31 ⟨7, 454525, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47398. -/
noncomputable def v47398 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 32 ⟨7, 454525, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47399. -/
noncomputable def v47399 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 33 ⟨7, 454525, 3, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47400. -/
noncomputable def v47400 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 34 ⟨7, 454525, 3, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47401. -/
noncomputable def v47401 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 35 ⟨7, 454525, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47402. -/
noncomputable def v47402 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 36 ⟨7, 454525, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47403. -/
noncomputable def v47403 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 37 ⟨7, 454525, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47404. -/
noncomputable def v47404 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 38 ⟨7, 454525, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47405. -/
noncomputable def v47405 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 39 ⟨7, 454525, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47406. -/
noncomputable def v47406 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 40 ⟨7, 454525, 4, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47407. -/
noncomputable def v47407 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 41 ⟨7, 454525, 4, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47408. -/
noncomputable def v47408 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 42 ⟨7, 454525, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47409. -/
noncomputable def v47409 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 43 ⟨7, 454525, 4, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47410. -/
noncomputable def v47410 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 44 ⟨7, 454525, 4, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47411. -/
noncomputable def v47411 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 45 ⟨7, 454525, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47412. -/
noncomputable def v47412 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 46 ⟨7, 454525, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47413. -/
noncomputable def v47413 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 47 ⟨7, 454525, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47414. -/
noncomputable def v47414 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 48 ⟨7, 454525, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47415. -/
noncomputable def v47415 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 49 ⟨7, 454525, 5, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47416. -/
noncomputable def v47416 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 50 ⟨7, 454525, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47417. -/
noncomputable def v47417 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 51 ⟨7, 454525, 5, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47418. -/
noncomputable def v47418 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 52 ⟨7, 454525, 5, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47419. -/
noncomputable def v47419 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 53 ⟨7, 454525, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47420. -/
noncomputable def v47420 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 54 ⟨7, 454525, 11, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47421. -/
noncomputable def v47421 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 55 ⟨7, 454525, 11, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47422. -/
noncomputable def v47422 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 56 ⟨7, 454525, 11, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47423. -/
noncomputable def v47423 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 57 ⟨7, 454525, 13, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47424. -/
noncomputable def v47424 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 58 ⟨7, 454525, 13, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47425. -/
noncomputable def v47425 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 59 ⟨7, 454525, 13, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47426. -/
noncomputable def v47426 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 60 ⟨7, 454525, 13, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47427. -/
noncomputable def v47427 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 61 ⟨7, 454525, 13, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47428. -/
noncomputable def v47428 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 62 ⟨7, 454525, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47429. -/
noncomputable def v47429 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 63 ⟨7, 454525, 14, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47430. -/
noncomputable def v47430 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 64 ⟨7, 454525, 14, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47431. -/
noncomputable def v47431 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454525 group7_454525_valid 65 ⟨7, 454525, 18, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 454527. -/
noncomputable def group7Mask454527 : List PatternKey := [⟨7, 454527, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 454527, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454527, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454527, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454527, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454527, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454527, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454527, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454527, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454527, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454527, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454527, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454527, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454527, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454527, 0, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454527, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454527, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454527, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454527, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454527, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454527, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454527, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454527, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454527, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454527, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454527, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454527, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454527, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454527, 2, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454527, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454527, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454527, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454527, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454527, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454527, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454527, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454527, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454527, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454527, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454527, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454527, 4, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454527, 4, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454527, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454527, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454527, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454527, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454527, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454527, 6, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454527, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454527, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454527, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454527, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454527, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454527, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454527, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454527, 8, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454527, 8, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454527, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454527, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454527, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454527, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454527, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454527, 9, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454527, 9, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454527, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454527, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454527, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454527, 10, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454527, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454527, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454527, 15, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454527, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454527, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_454527_valid : ∀ k ∈ group7Mask454527, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (454527 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 47432. -/
noncomputable def v47432 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 0 ⟨7, 454527, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47433. -/
noncomputable def v47433 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 1 ⟨7, 454527, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47434. -/
noncomputable def v47434 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 2 ⟨7, 454527, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47435. -/
noncomputable def v47435 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 3 ⟨7, 454527, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47436. -/
noncomputable def v47436 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 4 ⟨7, 454527, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47437. -/
noncomputable def v47437 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 5 ⟨7, 454527, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47438. -/
noncomputable def v47438 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 6 ⟨7, 454527, 0, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47439. -/
noncomputable def v47439 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 7 ⟨7, 454527, 0, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47440. -/
noncomputable def v47440 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 8 ⟨7, 454527, 0, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47441. -/
noncomputable def v47441 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 9 ⟨7, 454527, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47442. -/
noncomputable def v47442 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 10 ⟨7, 454527, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47443. -/
noncomputable def v47443 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 11 ⟨7, 454527, 0, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47444. -/
noncomputable def v47444 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 12 ⟨7, 454527, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47445. -/
noncomputable def v47445 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 13 ⟨7, 454527, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47446. -/
noncomputable def v47446 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 14 ⟨7, 454527, 0, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47447. -/
noncomputable def v47447 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 15 ⟨7, 454527, 0, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47448. -/
noncomputable def v47448 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 16 ⟨7, 454527, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47449. -/
noncomputable def v47449 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 17 ⟨7, 454527, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47450. -/
noncomputable def v47450 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 18 ⟨7, 454527, 2, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47451. -/
noncomputable def v47451 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 19 ⟨7, 454527, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47452. -/
noncomputable def v47452 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 20 ⟨7, 454527, 2, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47453. -/
noncomputable def v47453 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 21 ⟨7, 454527, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47454. -/
noncomputable def v47454 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 22 ⟨7, 454527, 2, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47455. -/
noncomputable def v47455 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 23 ⟨7, 454527, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47456. -/
noncomputable def v47456 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 24 ⟨7, 454527, 2, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47457. -/
noncomputable def v47457 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 25 ⟨7, 454527, 2, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47458. -/
noncomputable def v47458 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 26 ⟨7, 454527, 2, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47459. -/
noncomputable def v47459 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 27 ⟨7, 454527, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47460. -/
noncomputable def v47460 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 28 ⟨7, 454527, 2, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47461. -/
noncomputable def v47461 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 29 ⟨7, 454527, 2, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47462. -/
noncomputable def v47462 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 30 ⟨7, 454527, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47463. -/
noncomputable def v47463 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 31 ⟨7, 454527, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47464. -/
noncomputable def v47464 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 32 ⟨7, 454527, 4, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47465. -/
noncomputable def v47465 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 33 ⟨7, 454527, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47466. -/
noncomputable def v47466 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 34 ⟨7, 454527, 4, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47467. -/
noncomputable def v47467 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 35 ⟨7, 454527, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47468. -/
noncomputable def v47468 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 36 ⟨7, 454527, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47469. -/
noncomputable def v47469 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 37 ⟨7, 454527, 4, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47470. -/
noncomputable def v47470 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 38 ⟨7, 454527, 4, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47471. -/
noncomputable def v47471 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 39 ⟨7, 454527, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47472. -/
noncomputable def v47472 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 40 ⟨7, 454527, 4, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47473. -/
noncomputable def v47473 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 41 ⟨7, 454527, 4, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47474. -/
noncomputable def v47474 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 42 ⟨7, 454527, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47475. -/
noncomputable def v47475 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 43 ⟨7, 454527, 6, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47476. -/
noncomputable def v47476 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 44 ⟨7, 454527, 6, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47477. -/
noncomputable def v47477 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 45 ⟨7, 454527, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47478. -/
noncomputable def v47478 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 46 ⟨7, 454527, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47479. -/
noncomputable def v47479 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 47 ⟨7, 454527, 6, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47480. -/
noncomputable def v47480 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 48 ⟨7, 454527, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47481. -/
noncomputable def v47481 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 49 ⟨7, 454527, 8, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47482. -/
noncomputable def v47482 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 50 ⟨7, 454527, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47483. -/
noncomputable def v47483 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 51 ⟨7, 454527, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47484. -/
noncomputable def v47484 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 52 ⟨7, 454527, 8, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47485. -/
noncomputable def v47485 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 53 ⟨7, 454527, 8, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47486. -/
noncomputable def v47486 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 54 ⟨7, 454527, 8, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47487. -/
noncomputable def v47487 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 55 ⟨7, 454527, 8, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47488. -/
noncomputable def v47488 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 56 ⟨7, 454527, 8, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47489. -/
noncomputable def v47489 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 57 ⟨7, 454527, 9, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47490. -/
noncomputable def v47490 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 58 ⟨7, 454527, 9, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47491. -/
noncomputable def v47491 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 59 ⟨7, 454527, 9, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47492. -/
noncomputable def v47492 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 60 ⟨7, 454527, 9, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47493. -/
noncomputable def v47493 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 61 ⟨7, 454527, 9, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47494. -/
noncomputable def v47494 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 62 ⟨7, 454527, 9, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47495. -/
noncomputable def v47495 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 63 ⟨7, 454527, 9, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47496. -/
noncomputable def v47496 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 64 ⟨7, 454527, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47497. -/
noncomputable def v47497 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 65 ⟨7, 454527, 10, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47498. -/
noncomputable def v47498 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 66 ⟨7, 454527, 10, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47499. -/
noncomputable def v47499 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 67 ⟨7, 454527, 10, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47500. -/
noncomputable def v47500 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 68 ⟨7, 454527, 10, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47501. -/
noncomputable def v47501 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 69 ⟨7, 454527, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47502. -/
noncomputable def v47502 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 70 ⟨7, 454527, 15, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47503. -/
noncomputable def v47503 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 71 ⟨7, 454527, 17, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47504. -/
noncomputable def v47504 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454527 group7_454527_valid 72 ⟨7, 454527, 17, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
end EN.Certificate.SharedKeys
