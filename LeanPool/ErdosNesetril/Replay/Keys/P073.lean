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
/-- The canonical keys on 7 active vertices and adjacency mask 378358. -/
noncomputable def group7Mask378358 : List PatternKey := [⟨7, 378358, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 378358, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378358, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378358, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378358, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378358, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378358, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378358, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378358, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378358, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378358, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378358, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378358, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378358, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378358, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378358, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378358, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378358, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378358, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378358, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378358, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378358, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378358, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378358, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378358, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378358, 4, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378358, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378358, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378358, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378358, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378358, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378358, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378358, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_378358_valid : ∀ k ∈ group7Mask378358, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (378358 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 44893. -/
noncomputable def v44893 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378358 group7_378358_valid 0 ⟨7, 378358, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44894. -/
noncomputable def v44894 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378358 group7_378358_valid 1 ⟨7, 378358, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44895. -/
noncomputable def v44895 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378358 group7_378358_valid 2 ⟨7, 378358, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44896. -/
noncomputable def v44896 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378358 group7_378358_valid 3 ⟨7, 378358, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44897. -/
noncomputable def v44897 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378358 group7_378358_valid 4 ⟨7, 378358, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44898. -/
noncomputable def v44898 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378358 group7_378358_valid 5 ⟨7, 378358, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44899. -/
noncomputable def v44899 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378358 group7_378358_valid 6 ⟨7, 378358, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44900. -/
noncomputable def v44900 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378358 group7_378358_valid 7 ⟨7, 378358, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44901. -/
noncomputable def v44901 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378358 group7_378358_valid 8 ⟨7, 378358, 1, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44902. -/
noncomputable def v44902 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378358 group7_378358_valid 9 ⟨7, 378358, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44903. -/
noncomputable def v44903 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378358 group7_378358_valid 10 ⟨7, 378358, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44904. -/
noncomputable def v44904 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378358 group7_378358_valid 11 ⟨7, 378358, 1, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44905. -/
noncomputable def v44905 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378358 group7_378358_valid 12 ⟨7, 378358, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44906. -/
noncomputable def v44906 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378358 group7_378358_valid 13 ⟨7, 378358, 2, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44907. -/
noncomputable def v44907 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378358 group7_378358_valid 14 ⟨7, 378358, 2, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44908. -/
noncomputable def v44908 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378358 group7_378358_valid 15 ⟨7, 378358, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44909. -/
noncomputable def v44909 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378358 group7_378358_valid 16 ⟨7, 378358, 2, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44910. -/
noncomputable def v44910 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378358 group7_378358_valid 17 ⟨7, 378358, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44911. -/
noncomputable def v44911 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378358 group7_378358_valid 18 ⟨7, 378358, 2, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44912. -/
noncomputable def v44912 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378358 group7_378358_valid 19 ⟨7, 378358, 2, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44913. -/
noncomputable def v44913 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378358 group7_378358_valid 20 ⟨7, 378358, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44914. -/
noncomputable def v44914 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378358 group7_378358_valid 21 ⟨7, 378358, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44915. -/
noncomputable def v44915 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378358 group7_378358_valid 22 ⟨7, 378358, 4, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44916. -/
noncomputable def v44916 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378358 group7_378358_valid 23 ⟨7, 378358, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44917. -/
noncomputable def v44917 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378358 group7_378358_valid 24 ⟨7, 378358, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44918. -/
noncomputable def v44918 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378358 group7_378358_valid 25 ⟨7, 378358, 4, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44919. -/
noncomputable def v44919 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378358 group7_378358_valid 26 ⟨7, 378358, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44920. -/
noncomputable def v44920 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378358 group7_378358_valid 27 ⟨7, 378358, 14, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44921. -/
noncomputable def v44921 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378358 group7_378358_valid 28 ⟨7, 378358, 14, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44922. -/
noncomputable def v44922 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378358 group7_378358_valid 29 ⟨7, 378358, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44923. -/
noncomputable def v44923 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378358 group7_378358_valid 30 ⟨7, 378358, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44924. -/
noncomputable def v44924 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378358 group7_378358_valid 31 ⟨7, 378358, 15, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44925. -/
noncomputable def v44925 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378358 group7_378358_valid 32 ⟨7, 378358, 18, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 378359. -/
noncomputable def group7Mask378359 : List PatternKey := [⟨7, 378359, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 378359, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378359, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378359, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378359, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378359, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378359, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378359, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378359, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378359, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378359, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378359, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378359, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378359, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378359, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378359, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378359, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378359, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378359, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378359, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378359, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378359, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378359, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378359, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378359, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378359, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378359, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378359, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378359, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378359, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378359, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378359, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378359, 4, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378359, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378359, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378359, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378359, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378359, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378359, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378359, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_378359_valid : ∀ k ∈ group7Mask378359, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (378359 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 44926. -/
noncomputable def v44926 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378359 group7_378359_valid 0 ⟨7, 378359, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44927. -/
noncomputable def v44927 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378359 group7_378359_valid 1 ⟨7, 378359, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44928. -/
noncomputable def v44928 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378359 group7_378359_valid 2 ⟨7, 378359, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44929. -/
noncomputable def v44929 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378359 group7_378359_valid 3 ⟨7, 378359, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44930. -/
noncomputable def v44930 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378359 group7_378359_valid 4 ⟨7, 378359, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44931. -/
noncomputable def v44931 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378359 group7_378359_valid 5 ⟨7, 378359, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44932. -/
noncomputable def v44932 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378359 group7_378359_valid 6 ⟨7, 378359, 0, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44933. -/
noncomputable def v44933 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378359 group7_378359_valid 7 ⟨7, 378359, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44934. -/
noncomputable def v44934 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378359 group7_378359_valid 8 ⟨7, 378359, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44935. -/
noncomputable def v44935 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378359 group7_378359_valid 9 ⟨7, 378359, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44936. -/
noncomputable def v44936 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378359 group7_378359_valid 10 ⟨7, 378359, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44937. -/
noncomputable def v44937 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378359 group7_378359_valid 11 ⟨7, 378359, 1, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44938. -/
noncomputable def v44938 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378359 group7_378359_valid 12 ⟨7, 378359, 1, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44939. -/
noncomputable def v44939 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378359 group7_378359_valid 13 ⟨7, 378359, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44940. -/
noncomputable def v44940 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378359 group7_378359_valid 14 ⟨7, 378359, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44941. -/
noncomputable def v44941 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378359 group7_378359_valid 15 ⟨7, 378359, 1, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44942. -/
noncomputable def v44942 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378359 group7_378359_valid 16 ⟨7, 378359, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44943. -/
noncomputable def v44943 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378359 group7_378359_valid 17 ⟨7, 378359, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44944. -/
noncomputable def v44944 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378359 group7_378359_valid 18 ⟨7, 378359, 1, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44945. -/
noncomputable def v44945 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378359 group7_378359_valid 19 ⟨7, 378359, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44946. -/
noncomputable def v44946 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378359 group7_378359_valid 20 ⟨7, 378359, 2, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44947. -/
noncomputable def v44947 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378359 group7_378359_valid 21 ⟨7, 378359, 2, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44948. -/
noncomputable def v44948 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378359 group7_378359_valid 22 ⟨7, 378359, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44949. -/
noncomputable def v44949 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378359 group7_378359_valid 23 ⟨7, 378359, 2, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44950. -/
noncomputable def v44950 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378359 group7_378359_valid 24 ⟨7, 378359, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44951. -/
noncomputable def v44951 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378359 group7_378359_valid 25 ⟨7, 378359, 2, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44952. -/
noncomputable def v44952 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378359 group7_378359_valid 26 ⟨7, 378359, 2, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44953. -/
noncomputable def v44953 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378359 group7_378359_valid 27 ⟨7, 378359, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44954. -/
noncomputable def v44954 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378359 group7_378359_valid 28 ⟨7, 378359, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44955. -/
noncomputable def v44955 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378359 group7_378359_valid 29 ⟨7, 378359, 4, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44956. -/
noncomputable def v44956 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378359 group7_378359_valid 30 ⟨7, 378359, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44957. -/
noncomputable def v44957 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378359 group7_378359_valid 31 ⟨7, 378359, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44958. -/
noncomputable def v44958 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378359 group7_378359_valid 32 ⟨7, 378359, 4, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44959. -/
noncomputable def v44959 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378359 group7_378359_valid 33 ⟨7, 378359, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44960. -/
noncomputable def v44960 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378359 group7_378359_valid 34 ⟨7, 378359, 14, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44961. -/
noncomputable def v44961 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378359 group7_378359_valid 35 ⟨7, 378359, 14, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44962. -/
noncomputable def v44962 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378359 group7_378359_valid 36 ⟨7, 378359, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44963. -/
noncomputable def v44963 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378359 group7_378359_valid 37 ⟨7, 378359, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44964. -/
noncomputable def v44964 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378359 group7_378359_valid 38 ⟨7, 378359, 15, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44965. -/
noncomputable def v44965 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378359 group7_378359_valid 39 ⟨7, 378359, 18, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 378366. -/
noncomputable def group7Mask378366 : List PatternKey := [⟨7, 378366, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 378366, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378366, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378366, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378366, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378366, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378366, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378366, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378366, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378366, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378366, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378366, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378366, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378366, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378366, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378366, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378366, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378366, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378366, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378366, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378366, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378366, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378366, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378366, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378366, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378366, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378366, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378366, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378366, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378366, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378366, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378366, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378366, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378366, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378366, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378366, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378366, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378366, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378366, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378366, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378366, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378366, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378366, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378366, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378366, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_378366_valid : ∀ k ∈ group7Mask378366, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (378366 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 44966. -/
noncomputable def v44966 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378366 group7_378366_valid 0 ⟨7, 378366, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44967. -/
noncomputable def v44967 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378366 group7_378366_valid 1 ⟨7, 378366, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44968. -/
noncomputable def v44968 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378366 group7_378366_valid 2 ⟨7, 378366, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44969. -/
noncomputable def v44969 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378366 group7_378366_valid 3 ⟨7, 378366, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44970. -/
noncomputable def v44970 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378366 group7_378366_valid 4 ⟨7, 378366, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44971. -/
noncomputable def v44971 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378366 group7_378366_valid 5 ⟨7, 378366, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44972. -/
noncomputable def v44972 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378366 group7_378366_valid 6 ⟨7, 378366, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44973. -/
noncomputable def v44973 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378366 group7_378366_valid 7 ⟨7, 378366, 1, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44974. -/
noncomputable def v44974 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378366 group7_378366_valid 8 ⟨7, 378366, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44975. -/
noncomputable def v44975 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378366 group7_378366_valid 9 ⟨7, 378366, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44976. -/
noncomputable def v44976 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378366 group7_378366_valid 10 ⟨7, 378366, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44977. -/
noncomputable def v44977 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378366 group7_378366_valid 11 ⟨7, 378366, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44978. -/
noncomputable def v44978 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378366 group7_378366_valid 12 ⟨7, 378366, 2, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44979. -/
noncomputable def v44979 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378366 group7_378366_valid 13 ⟨7, 378366, 2, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44980. -/
noncomputable def v44980 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378366 group7_378366_valid 14 ⟨7, 378366, 2, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44981. -/
noncomputable def v44981 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378366 group7_378366_valid 15 ⟨7, 378366, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44982. -/
noncomputable def v44982 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378366 group7_378366_valid 16 ⟨7, 378366, 2, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44983. -/
noncomputable def v44983 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378366 group7_378366_valid 17 ⟨7, 378366, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44984. -/
noncomputable def v44984 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378366 group7_378366_valid 18 ⟨7, 378366, 2, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44985. -/
noncomputable def v44985 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378366 group7_378366_valid 19 ⟨7, 378366, 2, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44986. -/
noncomputable def v44986 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378366 group7_378366_valid 20 ⟨7, 378366, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44987. -/
noncomputable def v44987 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378366 group7_378366_valid 21 ⟨7, 378366, 4, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44988. -/
noncomputable def v44988 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378366 group7_378366_valid 22 ⟨7, 378366, 4, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44989. -/
noncomputable def v44989 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378366 group7_378366_valid 23 ⟨7, 378366, 4, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44990. -/
noncomputable def v44990 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378366 group7_378366_valid 24 ⟨7, 378366, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44991. -/
noncomputable def v44991 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378366 group7_378366_valid 25 ⟨7, 378366, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44992. -/
noncomputable def v44992 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378366 group7_378366_valid 26 ⟨7, 378366, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44993. -/
noncomputable def v44993 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378366 group7_378366_valid 27 ⟨7, 378366, 6, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44994. -/
noncomputable def v44994 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378366 group7_378366_valid 28 ⟨7, 378366, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44995. -/
noncomputable def v44995 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378366 group7_378366_valid 29 ⟨7, 378366, 6, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44996. -/
noncomputable def v44996 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378366 group7_378366_valid 30 ⟨7, 378366, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44997. -/
noncomputable def v44997 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378366 group7_378366_valid 31 ⟨7, 378366, 6, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44998. -/
noncomputable def v44998 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378366 group7_378366_valid 32 ⟨7, 378366, 7, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44999. -/
noncomputable def v44999 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378366 group7_378366_valid 33 ⟨7, 378366, 7, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45000. -/
noncomputable def v45000 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378366 group7_378366_valid 34 ⟨7, 378366, 7, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45001. -/
noncomputable def v45001 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378366 group7_378366_valid 35 ⟨7, 378366, 7, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45002. -/
noncomputable def v45002 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378366 group7_378366_valid 36 ⟨7, 378366, 7, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45003. -/
noncomputable def v45003 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378366 group7_378366_valid 37 ⟨7, 378366, 7, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45004. -/
noncomputable def v45004 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378366 group7_378366_valid 38 ⟨7, 378366, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45005. -/
noncomputable def v45005 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378366 group7_378366_valid 39 ⟨7, 378366, 14, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45006. -/
noncomputable def v45006 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378366 group7_378366_valid 40 ⟨7, 378366, 14, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45007. -/
noncomputable def v45007 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378366 group7_378366_valid 41 ⟨7, 378366, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45008. -/
noncomputable def v45008 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378366 group7_378366_valid 42 ⟨7, 378366, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45009. -/
noncomputable def v45009 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378366 group7_378366_valid 43 ⟨7, 378366, 16, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45010. -/
noncomputable def v45010 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378366 group7_378366_valid 44 ⟨7, 378366, 16, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 378367. -/
noncomputable def group7Mask378367 : List PatternKey := [⟨7, 378367, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 378367, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378367, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378367, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378367, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378367, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378367, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378367, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378367, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378367, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378367, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378367, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378367, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378367, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378367, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378367, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378367, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378367, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378367, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378367, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378367, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378367, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378367, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378367, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378367, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378367, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378367, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378367, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378367, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378367, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378367, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378367, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378367, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378367, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378367, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378367, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378367, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378367, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378367, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378367, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378367, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378367, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378367, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378367, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378367, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378367, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378367, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378367, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378367, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378367, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378367, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378367, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378367, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378367, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_378367_valid : ∀ k ∈ group7Mask378367, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (378367 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 45011. -/
noncomputable def v45011 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378367 group7_378367_valid 0 ⟨7, 378367, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45012. -/
noncomputable def v45012 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378367 group7_378367_valid 1 ⟨7, 378367, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45013. -/
noncomputable def v45013 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378367 group7_378367_valid 2 ⟨7, 378367, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45014. -/
noncomputable def v45014 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378367 group7_378367_valid 3 ⟨7, 378367, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45015. -/
noncomputable def v45015 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378367 group7_378367_valid 4 ⟨7, 378367, 0, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45016. -/
noncomputable def v45016 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378367 group7_378367_valid 5 ⟨7, 378367, 0, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45017. -/
noncomputable def v45017 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378367 group7_378367_valid 6 ⟨7, 378367, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45018. -/
noncomputable def v45018 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378367 group7_378367_valid 7 ⟨7, 378367, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45019. -/
noncomputable def v45019 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378367 group7_378367_valid 8 ⟨7, 378367, 0, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45020. -/
noncomputable def v45020 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378367 group7_378367_valid 9 ⟨7, 378367, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45021. -/
noncomputable def v45021 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378367 group7_378367_valid 10 ⟨7, 378367, 1, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45022. -/
noncomputable def v45022 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378367 group7_378367_valid 11 ⟨7, 378367, 1, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45023. -/
noncomputable def v45023 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378367 group7_378367_valid 12 ⟨7, 378367, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45024. -/
noncomputable def v45024 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378367 group7_378367_valid 13 ⟨7, 378367, 1, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45025. -/
noncomputable def v45025 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378367 group7_378367_valid 14 ⟨7, 378367, 1, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45026. -/
noncomputable def v45026 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378367 group7_378367_valid 15 ⟨7, 378367, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45027. -/
noncomputable def v45027 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378367 group7_378367_valid 16 ⟨7, 378367, 1, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45028. -/
noncomputable def v45028 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378367 group7_378367_valid 17 ⟨7, 378367, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45029. -/
noncomputable def v45029 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378367 group7_378367_valid 18 ⟨7, 378367, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45030. -/
noncomputable def v45030 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378367 group7_378367_valid 19 ⟨7, 378367, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45031. -/
noncomputable def v45031 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378367 group7_378367_valid 20 ⟨7, 378367, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45032. -/
noncomputable def v45032 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378367 group7_378367_valid 21 ⟨7, 378367, 2, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45033. -/
noncomputable def v45033 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378367 group7_378367_valid 22 ⟨7, 378367, 2, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45034. -/
noncomputable def v45034 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378367 group7_378367_valid 23 ⟨7, 378367, 2, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45035. -/
noncomputable def v45035 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378367 group7_378367_valid 24 ⟨7, 378367, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45036. -/
noncomputable def v45036 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378367 group7_378367_valid 25 ⟨7, 378367, 2, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45037. -/
noncomputable def v45037 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378367 group7_378367_valid 26 ⟨7, 378367, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45038. -/
noncomputable def v45038 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378367 group7_378367_valid 27 ⟨7, 378367, 2, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45039. -/
noncomputable def v45039 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378367 group7_378367_valid 28 ⟨7, 378367, 2, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45040. -/
noncomputable def v45040 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378367 group7_378367_valid 29 ⟨7, 378367, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45041. -/
noncomputable def v45041 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378367 group7_378367_valid 30 ⟨7, 378367, 4, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45042. -/
noncomputable def v45042 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378367 group7_378367_valid 31 ⟨7, 378367, 4, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45043. -/
noncomputable def v45043 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378367 group7_378367_valid 32 ⟨7, 378367, 4, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45044. -/
noncomputable def v45044 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378367 group7_378367_valid 33 ⟨7, 378367, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45045. -/
noncomputable def v45045 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378367 group7_378367_valid 34 ⟨7, 378367, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45046. -/
noncomputable def v45046 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378367 group7_378367_valid 35 ⟨7, 378367, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45047. -/
noncomputable def v45047 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378367 group7_378367_valid 36 ⟨7, 378367, 6, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45048. -/
noncomputable def v45048 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378367 group7_378367_valid 37 ⟨7, 378367, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45049. -/
noncomputable def v45049 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378367 group7_378367_valid 38 ⟨7, 378367, 6, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45050. -/
noncomputable def v45050 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378367 group7_378367_valid 39 ⟨7, 378367, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45051. -/
noncomputable def v45051 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378367 group7_378367_valid 40 ⟨7, 378367, 6, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45052. -/
noncomputable def v45052 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378367 group7_378367_valid 41 ⟨7, 378367, 7, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45053. -/
noncomputable def v45053 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378367 group7_378367_valid 42 ⟨7, 378367, 7, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45054. -/
noncomputable def v45054 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378367 group7_378367_valid 43 ⟨7, 378367, 7, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45055. -/
noncomputable def v45055 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378367 group7_378367_valid 44 ⟨7, 378367, 7, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45056. -/
noncomputable def v45056 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378367 group7_378367_valid 45 ⟨7, 378367, 7, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45057. -/
noncomputable def v45057 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378367 group7_378367_valid 46 ⟨7, 378367, 7, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45058. -/
noncomputable def v45058 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378367 group7_378367_valid 47 ⟨7, 378367, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45059. -/
noncomputable def v45059 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378367 group7_378367_valid 48 ⟨7, 378367, 14, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45060. -/
noncomputable def v45060 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378367 group7_378367_valid 49 ⟨7, 378367, 14, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45061. -/
noncomputable def v45061 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378367 group7_378367_valid 50 ⟨7, 378367, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45062. -/
noncomputable def v45062 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378367 group7_378367_valid 51 ⟨7, 378367, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45063. -/
noncomputable def v45063 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378367 group7_378367_valid 52 ⟨7, 378367, 16, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45064. -/
noncomputable def v45064 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378367 group7_378367_valid 53 ⟨7, 378367, 16, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 378878. -/
noncomputable def group7Mask378878 : List PatternKey := [⟨7, 378878, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 378878, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378878, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378878, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378878, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378878, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378878, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378878, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378878, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378878, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378878, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378878, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378878, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378878, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378878, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378878, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378878, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378878, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378878, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_378878_valid : ∀ k ∈ group7Mask378878, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (378878 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 45065. -/
noncomputable def v45065 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378878 group7_378878_valid 0 ⟨7, 378878, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45066. -/
noncomputable def v45066 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378878 group7_378878_valid 1 ⟨7, 378878, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45067. -/
noncomputable def v45067 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378878 group7_378878_valid 2 ⟨7, 378878, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45068. -/
noncomputable def v45068 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378878 group7_378878_valid 3 ⟨7, 378878, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45069. -/
noncomputable def v45069 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378878 group7_378878_valid 4 ⟨7, 378878, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45070. -/
noncomputable def v45070 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378878 group7_378878_valid 5 ⟨7, 378878, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45071. -/
noncomputable def v45071 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378878 group7_378878_valid 6 ⟨7, 378878, 1, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45072. -/
noncomputable def v45072 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378878 group7_378878_valid 7 ⟨7, 378878, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45073. -/
noncomputable def v45073 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378878 group7_378878_valid 8 ⟨7, 378878, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45074. -/
noncomputable def v45074 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378878 group7_378878_valid 9 ⟨7, 378878, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45075. -/
noncomputable def v45075 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378878 group7_378878_valid 10 ⟨7, 378878, 2, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45076. -/
noncomputable def v45076 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378878 group7_378878_valid 11 ⟨7, 378878, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45077. -/
noncomputable def v45077 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378878 group7_378878_valid 12 ⟨7, 378878, 2, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45078. -/
noncomputable def v45078 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378878 group7_378878_valid 13 ⟨7, 378878, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45079. -/
noncomputable def v45079 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378878 group7_378878_valid 14 ⟨7, 378878, 2, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45080. -/
noncomputable def v45080 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378878 group7_378878_valid 15 ⟨7, 378878, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45081. -/
noncomputable def v45081 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378878 group7_378878_valid 16 ⟨7, 378878, 14, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45082. -/
noncomputable def v45082 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378878 group7_378878_valid 17 ⟨7, 378878, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45083. -/
noncomputable def v45083 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378878 group7_378878_valid 18 ⟨7, 378878, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 378879. -/
noncomputable def group7Mask378879 : List PatternKey := [⟨7, 378879, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 378879, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378879, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378879, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378879, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378879, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378879, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378879, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378879, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378879, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378879, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378879, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378879, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378879, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378879, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378879, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378879, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378879, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378879, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378879, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378879, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378879, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378879, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378879, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_378879_valid : ∀ k ∈ group7Mask378879, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (378879 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 45084. -/
noncomputable def v45084 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378879 group7_378879_valid 0 ⟨7, 378879, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45085. -/
noncomputable def v45085 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378879 group7_378879_valid 1 ⟨7, 378879, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45086. -/
noncomputable def v45086 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378879 group7_378879_valid 2 ⟨7, 378879, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45087. -/
noncomputable def v45087 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378879 group7_378879_valid 3 ⟨7, 378879, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45088. -/
noncomputable def v45088 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378879 group7_378879_valid 4 ⟨7, 378879, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45089. -/
noncomputable def v45089 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378879 group7_378879_valid 5 ⟨7, 378879, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45090. -/
noncomputable def v45090 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378879 group7_378879_valid 6 ⟨7, 378879, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45091. -/
noncomputable def v45091 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378879 group7_378879_valid 7 ⟨7, 378879, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45092. -/
noncomputable def v45092 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378879 group7_378879_valid 8 ⟨7, 378879, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45093. -/
noncomputable def v45093 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378879 group7_378879_valid 9 ⟨7, 378879, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45094. -/
noncomputable def v45094 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378879 group7_378879_valid 10 ⟨7, 378879, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45095. -/
noncomputable def v45095 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378879 group7_378879_valid 11 ⟨7, 378879, 1, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45096. -/
noncomputable def v45096 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378879 group7_378879_valid 12 ⟨7, 378879, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45097. -/
noncomputable def v45097 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378879 group7_378879_valid 13 ⟨7, 378879, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45098. -/
noncomputable def v45098 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378879 group7_378879_valid 14 ⟨7, 378879, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45099. -/
noncomputable def v45099 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378879 group7_378879_valid 15 ⟨7, 378879, 2, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45100. -/
noncomputable def v45100 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378879 group7_378879_valid 16 ⟨7, 378879, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45101. -/
noncomputable def v45101 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378879 group7_378879_valid 17 ⟨7, 378879, 2, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45102. -/
noncomputable def v45102 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378879 group7_378879_valid 18 ⟨7, 378879, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45103. -/
noncomputable def v45103 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378879 group7_378879_valid 19 ⟨7, 378879, 2, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45104. -/
noncomputable def v45104 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378879 group7_378879_valid 20 ⟨7, 378879, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45105. -/
noncomputable def v45105 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378879 group7_378879_valid 21 ⟨7, 378879, 14, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45106. -/
noncomputable def v45106 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378879 group7_378879_valid 22 ⟨7, 378879, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45107. -/
noncomputable def v45107 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378879 group7_378879_valid 23 ⟨7, 378879, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 380275. -/
noncomputable def group7Mask380275 : List PatternKey := [⟨7, 380275, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 380275, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380275, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380275, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380275, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380275, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380275, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380275, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380275, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380275, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380275, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380275, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380275, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380275, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380275, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380275, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380275, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380275, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380275, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380275, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_380275_valid : ∀ k ∈ group7Mask380275, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (380275 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 45108. -/
noncomputable def v45108 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380275 group7_380275_valid 0 ⟨7, 380275, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45109. -/
noncomputable def v45109 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380275 group7_380275_valid 1 ⟨7, 380275, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45110. -/
noncomputable def v45110 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380275 group7_380275_valid 2 ⟨7, 380275, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45111. -/
noncomputable def v45111 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380275 group7_380275_valid 3 ⟨7, 380275, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45112. -/
noncomputable def v45112 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380275 group7_380275_valid 4 ⟨7, 380275, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45113. -/
noncomputable def v45113 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380275 group7_380275_valid 5 ⟨7, 380275, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45114. -/
noncomputable def v45114 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380275 group7_380275_valid 6 ⟨7, 380275, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45115. -/
noncomputable def v45115 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380275 group7_380275_valid 7 ⟨7, 380275, 0, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45116. -/
noncomputable def v45116 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380275 group7_380275_valid 8 ⟨7, 380275, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45117. -/
noncomputable def v45117 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380275 group7_380275_valid 9 ⟨7, 380275, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45118. -/
noncomputable def v45118 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380275 group7_380275_valid 10 ⟨7, 380275, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45119. -/
noncomputable def v45119 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380275 group7_380275_valid 11 ⟨7, 380275, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45120. -/
noncomputable def v45120 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380275 group7_380275_valid 12 ⟨7, 380275, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45121. -/
noncomputable def v45121 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380275 group7_380275_valid 13 ⟨7, 380275, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45122. -/
noncomputable def v45122 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380275 group7_380275_valid 14 ⟨7, 380275, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45123. -/
noncomputable def v45123 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380275 group7_380275_valid 15 ⟨7, 380275, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45124. -/
noncomputable def v45124 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380275 group7_380275_valid 16 ⟨7, 380275, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45125. -/
noncomputable def v45125 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380275 group7_380275_valid 17 ⟨7, 380275, 5, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45126. -/
noncomputable def v45126 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380275 group7_380275_valid 18 ⟨7, 380275, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45127. -/
noncomputable def v45127 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380275 group7_380275_valid 19 ⟨7, 380275, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 380278. -/
noncomputable def group7Mask380278 : List PatternKey := [⟨7, 380278, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 380278, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380278, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380278, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380278, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380278, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380278, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380278, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380278, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380278, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380278, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380278, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380278, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380278, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380278, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380278, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380278, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380278, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380278, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380278, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380278, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380278, 4, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380278, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380278, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380278, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380278, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380278, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380278, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380278, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380278, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380278, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380278, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380278, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380278, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380278, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380278, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380278, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380278, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380278, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380278, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380278, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380278, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380278, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_380278_valid : ∀ k ∈ group7Mask380278, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (380278 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 45128. -/
noncomputable def v45128 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380278 group7_380278_valid 0 ⟨7, 380278, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45129. -/
noncomputable def v45129 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380278 group7_380278_valid 1 ⟨7, 380278, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45130. -/
noncomputable def v45130 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380278 group7_380278_valid 2 ⟨7, 380278, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45131. -/
noncomputable def v45131 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380278 group7_380278_valid 3 ⟨7, 380278, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45132. -/
noncomputable def v45132 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380278 group7_380278_valid 4 ⟨7, 380278, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45133. -/
noncomputable def v45133 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380278 group7_380278_valid 5 ⟨7, 380278, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45134. -/
noncomputable def v45134 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380278 group7_380278_valid 6 ⟨7, 380278, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45135. -/
noncomputable def v45135 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380278 group7_380278_valid 7 ⟨7, 380278, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45136. -/
noncomputable def v45136 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380278 group7_380278_valid 8 ⟨7, 380278, 1, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45137. -/
noncomputable def v45137 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380278 group7_380278_valid 9 ⟨7, 380278, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45138. -/
noncomputable def v45138 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380278 group7_380278_valid 10 ⟨7, 380278, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45139. -/
noncomputable def v45139 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380278 group7_380278_valid 11 ⟨7, 380278, 1, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45140. -/
noncomputable def v45140 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380278 group7_380278_valid 12 ⟨7, 380278, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45141. -/
noncomputable def v45141 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380278 group7_380278_valid 13 ⟨7, 380278, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45142. -/
noncomputable def v45142 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380278 group7_380278_valid 14 ⟨7, 380278, 4, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45143. -/
noncomputable def v45143 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380278 group7_380278_valid 15 ⟨7, 380278, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45144. -/
noncomputable def v45144 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380278 group7_380278_valid 16 ⟨7, 380278, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45145. -/
noncomputable def v45145 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380278 group7_380278_valid 17 ⟨7, 380278, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45146. -/
noncomputable def v45146 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380278 group7_380278_valid 18 ⟨7, 380278, 4, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45147. -/
noncomputable def v45147 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380278 group7_380278_valid 19 ⟨7, 380278, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45148. -/
noncomputable def v45148 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380278 group7_380278_valid 20 ⟨7, 380278, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45149. -/
noncomputable def v45149 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380278 group7_380278_valid 21 ⟨7, 380278, 4, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45150. -/
noncomputable def v45150 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380278 group7_380278_valid 22 ⟨7, 380278, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45151. -/
noncomputable def v45151 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380278 group7_380278_valid 23 ⟨7, 380278, 6, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45152. -/
noncomputable def v45152 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380278 group7_380278_valid 24 ⟨7, 380278, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45153. -/
noncomputable def v45153 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380278 group7_380278_valid 25 ⟨7, 380278, 6, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45154. -/
noncomputable def v45154 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380278 group7_380278_valid 26 ⟨7, 380278, 6, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45155. -/
noncomputable def v45155 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380278 group7_380278_valid 27 ⟨7, 380278, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45156. -/
noncomputable def v45156 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380278 group7_380278_valid 28 ⟨7, 380278, 6, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45157. -/
noncomputable def v45157 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380278 group7_380278_valid 29 ⟨7, 380278, 6, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45158. -/
noncomputable def v45158 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380278 group7_380278_valid 30 ⟨7, 380278, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45159. -/
noncomputable def v45159 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380278 group7_380278_valid 31 ⟨7, 380278, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45160. -/
noncomputable def v45160 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380278 group7_380278_valid 32 ⟨7, 380278, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45161. -/
noncomputable def v45161 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380278 group7_380278_valid 33 ⟨7, 380278, 8, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45162. -/
noncomputable def v45162 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380278 group7_380278_valid 34 ⟨7, 380278, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45163. -/
noncomputable def v45163 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380278 group7_380278_valid 35 ⟨7, 380278, 10, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45164. -/
noncomputable def v45164 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380278 group7_380278_valid 36 ⟨7, 380278, 10, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45165. -/
noncomputable def v45165 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380278 group7_380278_valid 37 ⟨7, 380278, 10, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45166. -/
noncomputable def v45166 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380278 group7_380278_valid 38 ⟨7, 380278, 10, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45167. -/
noncomputable def v45167 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380278 group7_380278_valid 39 ⟨7, 380278, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45168. -/
noncomputable def v45168 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380278 group7_380278_valid 40 ⟨7, 380278, 11, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45169. -/
noncomputable def v45169 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380278 group7_380278_valid 41 ⟨7, 380278, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45170. -/
noncomputable def v45170 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380278 group7_380278_valid 42 ⟨7, 380278, 14, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 380279. -/
noncomputable def group7Mask380279 : List PatternKey := [⟨7, 380279, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 380279, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380279, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380279, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380279, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380279, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380279, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380279, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380279, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380279, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380279, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380279, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380279, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380279, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380279, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380279, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380279, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380279, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380279, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380279, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380279, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380279, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380279, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380279, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380279, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380279, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380279, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380279, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380279, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380279, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380279, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380279, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380279, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380279, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380279, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380279, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380279, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380279, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380279, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380279, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380279, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380279, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380279, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380279, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380279, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380279, 4, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380279, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380279, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380279, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380279, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380279, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380279, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380279, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380279, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380279, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380279, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380279, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380279, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380279, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380279, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380279, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380279, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380279, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380279, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380279, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380279, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380279, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380279, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380279, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380279, 8, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380279, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380279, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380279, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380279, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380279, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380279, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380279, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380279, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380279, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380279, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380279, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380279, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380279, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380279, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380279, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380279, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380279, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380279, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380279, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380279, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380279, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_380279_valid : ∀ k ∈ group7Mask380279, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (380279 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 45171. -/
noncomputable def v45171 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 0 ⟨7, 380279, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45172. -/
noncomputable def v45172 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 1 ⟨7, 380279, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45173. -/
noncomputable def v45173 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 2 ⟨7, 380279, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45174. -/
noncomputable def v45174 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 3 ⟨7, 380279, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45175. -/
noncomputable def v45175 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 4 ⟨7, 380279, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45176. -/
noncomputable def v45176 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 5 ⟨7, 380279, 0, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45177. -/
noncomputable def v45177 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 6 ⟨7, 380279, 0, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45178. -/
noncomputable def v45178 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 7 ⟨7, 380279, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45179. -/
noncomputable def v45179 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 8 ⟨7, 380279, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45180. -/
noncomputable def v45180 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 9 ⟨7, 380279, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45181. -/
noncomputable def v45181 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 10 ⟨7, 380279, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45182. -/
noncomputable def v45182 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 11 ⟨7, 380279, 0, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45183. -/
noncomputable def v45183 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 12 ⟨7, 380279, 0, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45184. -/
noncomputable def v45184 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 13 ⟨7, 380279, 1, 1, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45185. -/
noncomputable def v45185 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 14 ⟨7, 380279, 1, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45186. -/
noncomputable def v45186 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 15 ⟨7, 380279, 1, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45187. -/
noncomputable def v45187 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 16 ⟨7, 380279, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45188. -/
noncomputable def v45188 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 17 ⟨7, 380279, 1, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45189. -/
noncomputable def v45189 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 18 ⟨7, 380279, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45190. -/
noncomputable def v45190 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 19 ⟨7, 380279, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45191. -/
noncomputable def v45191 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 20 ⟨7, 380279, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45192. -/
noncomputable def v45192 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 21 ⟨7, 380279, 1, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45193. -/
noncomputable def v45193 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 22 ⟨7, 380279, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45194. -/
noncomputable def v45194 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 23 ⟨7, 380279, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45195. -/
noncomputable def v45195 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 24 ⟨7, 380279, 1, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45196. -/
noncomputable def v45196 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 25 ⟨7, 380279, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45197. -/
noncomputable def v45197 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 26 ⟨7, 380279, 2, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45198. -/
noncomputable def v45198 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 27 ⟨7, 380279, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45199. -/
noncomputable def v45199 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 28 ⟨7, 380279, 2, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45200. -/
noncomputable def v45200 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 29 ⟨7, 380279, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45201. -/
noncomputable def v45201 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 30 ⟨7, 380279, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45202. -/
noncomputable def v45202 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 31 ⟨7, 380279, 2, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45203. -/
noncomputable def v45203 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 32 ⟨7, 380279, 2, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45204. -/
noncomputable def v45204 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 33 ⟨7, 380279, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45205. -/
noncomputable def v45205 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 34 ⟨7, 380279, 2, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45206. -/
noncomputable def v45206 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 35 ⟨7, 380279, 2, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45207. -/
noncomputable def v45207 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 36 ⟨7, 380279, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45208. -/
noncomputable def v45208 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 37 ⟨7, 380279, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45209. -/
noncomputable def v45209 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 38 ⟨7, 380279, 4, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45210. -/
noncomputable def v45210 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 39 ⟨7, 380279, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45211. -/
noncomputable def v45211 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 40 ⟨7, 380279, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45212. -/
noncomputable def v45212 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 41 ⟨7, 380279, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45213. -/
noncomputable def v45213 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 42 ⟨7, 380279, 4, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45214. -/
noncomputable def v45214 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 43 ⟨7, 380279, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45215. -/
noncomputable def v45215 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 44 ⟨7, 380279, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45216. -/
noncomputable def v45216 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 45 ⟨7, 380279, 4, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45217. -/
noncomputable def v45217 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 46 ⟨7, 380279, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45218. -/
noncomputable def v45218 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 47 ⟨7, 380279, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45219. -/
noncomputable def v45219 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 48 ⟨7, 380279, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45220. -/
noncomputable def v45220 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 49 ⟨7, 380279, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45221. -/
noncomputable def v45221 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 50 ⟨7, 380279, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45222. -/
noncomputable def v45222 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 51 ⟨7, 380279, 5, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45223. -/
noncomputable def v45223 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 52 ⟨7, 380279, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45224. -/
noncomputable def v45224 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 53 ⟨7, 380279, 5, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45225. -/
noncomputable def v45225 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 54 ⟨7, 380279, 5, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45226. -/
noncomputable def v45226 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 55 ⟨7, 380279, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45227. -/
noncomputable def v45227 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 56 ⟨7, 380279, 6, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45228. -/
noncomputable def v45228 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 57 ⟨7, 380279, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45229. -/
noncomputable def v45229 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 58 ⟨7, 380279, 6, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45230. -/
noncomputable def v45230 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 59 ⟨7, 380279, 6, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45231. -/
noncomputable def v45231 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 60 ⟨7, 380279, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45232. -/
noncomputable def v45232 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 61 ⟨7, 380279, 6, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45233. -/
noncomputable def v45233 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 62 ⟨7, 380279, 6, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45234. -/
noncomputable def v45234 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 63 ⟨7, 380279, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45235. -/
noncomputable def v45235 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 64 ⟨7, 380279, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45236. -/
noncomputable def v45236 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 65 ⟨7, 380279, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45237. -/
noncomputable def v45237 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 66 ⟨7, 380279, 8, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45238. -/
noncomputable def v45238 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 67 ⟨7, 380279, 8, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45239. -/
noncomputable def v45239 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 68 ⟨7, 380279, 8, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45240. -/
noncomputable def v45240 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 69 ⟨7, 380279, 8, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45241. -/
noncomputable def v45241 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 70 ⟨7, 380279, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45242. -/
noncomputable def v45242 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 71 ⟨7, 380279, 10, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45243. -/
noncomputable def v45243 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 72 ⟨7, 380279, 10, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45244. -/
noncomputable def v45244 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 73 ⟨7, 380279, 10, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45245. -/
noncomputable def v45245 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 74 ⟨7, 380279, 10, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45246. -/
noncomputable def v45246 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 75 ⟨7, 380279, 10, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45247. -/
noncomputable def v45247 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 76 ⟨7, 380279, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45248. -/
noncomputable def v45248 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 77 ⟨7, 380279, 11, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45249. -/
noncomputable def v45249 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 78 ⟨7, 380279, 11, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45250. -/
noncomputable def v45250 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 79 ⟨7, 380279, 11, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45251. -/
noncomputable def v45251 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 80 ⟨7, 380279, 11, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45252. -/
noncomputable def v45252 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 81 ⟨7, 380279, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45253. -/
noncomputable def v45253 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 82 ⟨7, 380279, 14, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45254. -/
noncomputable def v45254 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 83 ⟨7, 380279, 14, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45255. -/
noncomputable def v45255 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 84 ⟨7, 380279, 14, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45256. -/
noncomputable def v45256 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 85 ⟨7, 380279, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45257. -/
noncomputable def v45257 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 86 ⟨7, 380279, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45258. -/
noncomputable def v45258 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 87 ⟨7, 380279, 15, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45259. -/
noncomputable def v45259 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 88 ⟨7, 380279, 16, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45260. -/
noncomputable def v45260 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 89 ⟨7, 380279, 16, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45261. -/
noncomputable def v45261 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380279 group7_380279_valid 90 ⟨7, 380279, 18, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 380287. -/
noncomputable def group7Mask380287 : List PatternKey := [⟨7, 380287, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 380287, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380287, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380287, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380287, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380287, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380287, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380287, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380287, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380287, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380287, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380287, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380287, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380287, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380287, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380287, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380287, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380287, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380287, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380287, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380287, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380287, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380287, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380287, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380287, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380287, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380287, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380287, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380287, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380287, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380287, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380287, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380287, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380287, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_380287_valid : ∀ k ∈ group7Mask380287, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (380287 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 45262. -/
noncomputable def v45262 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380287 group7_380287_valid 0 ⟨7, 380287, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45263. -/
noncomputable def v45263 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380287 group7_380287_valid 1 ⟨7, 380287, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45264. -/
noncomputable def v45264 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380287 group7_380287_valid 2 ⟨7, 380287, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45265. -/
noncomputable def v45265 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380287 group7_380287_valid 3 ⟨7, 380287, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45266. -/
noncomputable def v45266 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380287 group7_380287_valid 4 ⟨7, 380287, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45267. -/
noncomputable def v45267 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380287 group7_380287_valid 5 ⟨7, 380287, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45268. -/
noncomputable def v45268 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380287 group7_380287_valid 6 ⟨7, 380287, 0, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45269. -/
noncomputable def v45269 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380287 group7_380287_valid 7 ⟨7, 380287, 0, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45270. -/
noncomputable def v45270 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380287 group7_380287_valid 8 ⟨7, 380287, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45271. -/
noncomputable def v45271 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380287 group7_380287_valid 9 ⟨7, 380287, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45272. -/
noncomputable def v45272 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380287 group7_380287_valid 10 ⟨7, 380287, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45273. -/
noncomputable def v45273 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380287 group7_380287_valid 11 ⟨7, 380287, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45274. -/
noncomputable def v45274 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380287 group7_380287_valid 12 ⟨7, 380287, 0, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45275. -/
noncomputable def v45275 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380287 group7_380287_valid 13 ⟨7, 380287, 0, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45276. -/
noncomputable def v45276 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380287 group7_380287_valid 14 ⟨7, 380287, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45277. -/
noncomputable def v45277 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380287 group7_380287_valid 15 ⟨7, 380287, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45278. -/
noncomputable def v45278 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380287 group7_380287_valid 16 ⟨7, 380287, 4, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45279. -/
noncomputable def v45279 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380287 group7_380287_valid 17 ⟨7, 380287, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45280. -/
noncomputable def v45280 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380287 group7_380287_valid 18 ⟨7, 380287, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45281. -/
noncomputable def v45281 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380287 group7_380287_valid 19 ⟨7, 380287, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45282. -/
noncomputable def v45282 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380287 group7_380287_valid 20 ⟨7, 380287, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45283. -/
noncomputable def v45283 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380287 group7_380287_valid 21 ⟨7, 380287, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45284. -/
noncomputable def v45284 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380287 group7_380287_valid 22 ⟨7, 380287, 6, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45285. -/
noncomputable def v45285 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380287 group7_380287_valid 23 ⟨7, 380287, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45286. -/
noncomputable def v45286 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380287 group7_380287_valid 24 ⟨7, 380287, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45287. -/
noncomputable def v45287 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380287 group7_380287_valid 25 ⟨7, 380287, 6, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45288. -/
noncomputable def v45288 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380287 group7_380287_valid 26 ⟨7, 380287, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45289. -/
noncomputable def v45289 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380287 group7_380287_valid 27 ⟨7, 380287, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45290. -/
noncomputable def v45290 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380287 group7_380287_valid 28 ⟨7, 380287, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45291. -/
noncomputable def v45291 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380287 group7_380287_valid 29 ⟨7, 380287, 8, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45292. -/
noncomputable def v45292 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380287 group7_380287_valid 30 ⟨7, 380287, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45293. -/
noncomputable def v45293 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380287 group7_380287_valid 31 ⟨7, 380287, 10, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45294. -/
noncomputable def v45294 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380287 group7_380287_valid 32 ⟨7, 380287, 10, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45295. -/
noncomputable def v45295 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380287 group7_380287_valid 33 ⟨7, 380287, 10, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 380406. -/
noncomputable def group7Mask380406 : List PatternKey := [⟨7, 380406, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 380406, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380406, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380406, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380406, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380406, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380406, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380406, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380406, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380406, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380406, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380406, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380406, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380406, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380406, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380406, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380406, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380406, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380406, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380406, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380406, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380406, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380406, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380406, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380406, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380406, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380406, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380406, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380406, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380406, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380406, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380406, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380406, 4, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380406, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380406, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380406, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380406, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380406, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380406, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380406, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380406, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380406, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380406, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380406, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380406, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380406, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380406, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380406, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380406, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380406, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380406, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_380406_valid : ∀ k ∈ group7Mask380406, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (380406 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 45296. -/
noncomputable def v45296 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380406 group7_380406_valid 0 ⟨7, 380406, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45297. -/
noncomputable def v45297 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380406 group7_380406_valid 1 ⟨7, 380406, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45298. -/
noncomputable def v45298 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380406 group7_380406_valid 2 ⟨7, 380406, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45299. -/
noncomputable def v45299 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380406 group7_380406_valid 3 ⟨7, 380406, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45300. -/
noncomputable def v45300 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380406 group7_380406_valid 4 ⟨7, 380406, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45301. -/
noncomputable def v45301 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380406 group7_380406_valid 5 ⟨7, 380406, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45302. -/
noncomputable def v45302 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380406 group7_380406_valid 6 ⟨7, 380406, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45303. -/
noncomputable def v45303 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380406 group7_380406_valid 7 ⟨7, 380406, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45304. -/
noncomputable def v45304 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380406 group7_380406_valid 8 ⟨7, 380406, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45305. -/
noncomputable def v45305 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380406 group7_380406_valid 9 ⟨7, 380406, 1, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45306. -/
noncomputable def v45306 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380406 group7_380406_valid 10 ⟨7, 380406, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45307. -/
noncomputable def v45307 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380406 group7_380406_valid 11 ⟨7, 380406, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45308. -/
noncomputable def v45308 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380406 group7_380406_valid 12 ⟨7, 380406, 1, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45309. -/
noncomputable def v45309 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380406 group7_380406_valid 13 ⟨7, 380406, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45310. -/
noncomputable def v45310 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380406 group7_380406_valid 14 ⟨7, 380406, 2, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45311. -/
noncomputable def v45311 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380406 group7_380406_valid 15 ⟨7, 380406, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45312. -/
noncomputable def v45312 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380406 group7_380406_valid 16 ⟨7, 380406, 2, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45313. -/
noncomputable def v45313 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380406 group7_380406_valid 17 ⟨7, 380406, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45314. -/
noncomputable def v45314 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380406 group7_380406_valid 18 ⟨7, 380406, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45315. -/
noncomputable def v45315 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380406 group7_380406_valid 19 ⟨7, 380406, 2, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45316. -/
noncomputable def v45316 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380406 group7_380406_valid 20 ⟨7, 380406, 2, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45317. -/
noncomputable def v45317 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380406 group7_380406_valid 21 ⟨7, 380406, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45318. -/
noncomputable def v45318 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380406 group7_380406_valid 22 ⟨7, 380406, 2, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45319. -/
noncomputable def v45319 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380406 group7_380406_valid 23 ⟨7, 380406, 2, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45320. -/
noncomputable def v45320 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380406 group7_380406_valid 24 ⟨7, 380406, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45321. -/
noncomputable def v45321 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380406 group7_380406_valid 25 ⟨7, 380406, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45322. -/
noncomputable def v45322 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380406 group7_380406_valid 26 ⟨7, 380406, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45323. -/
noncomputable def v45323 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380406 group7_380406_valid 27 ⟨7, 380406, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45324. -/
noncomputable def v45324 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380406 group7_380406_valid 28 ⟨7, 380406, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45325. -/
noncomputable def v45325 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380406 group7_380406_valid 29 ⟨7, 380406, 4, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45326. -/
noncomputable def v45326 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380406 group7_380406_valid 30 ⟨7, 380406, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45327. -/
noncomputable def v45327 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380406 group7_380406_valid 31 ⟨7, 380406, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45328. -/
noncomputable def v45328 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380406 group7_380406_valid 32 ⟨7, 380406, 4, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45329. -/
noncomputable def v45329 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380406 group7_380406_valid 33 ⟨7, 380406, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45330. -/
noncomputable def v45330 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380406 group7_380406_valid 34 ⟨7, 380406, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45331. -/
noncomputable def v45331 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380406 group7_380406_valid 35 ⟨7, 380406, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45332. -/
noncomputable def v45332 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380406 group7_380406_valid 36 ⟨7, 380406, 5, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45333. -/
noncomputable def v45333 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380406 group7_380406_valid 37 ⟨7, 380406, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45334. -/
noncomputable def v45334 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380406 group7_380406_valid 38 ⟨7, 380406, 5, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45335. -/
noncomputable def v45335 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380406 group7_380406_valid 39 ⟨7, 380406, 5, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45336. -/
noncomputable def v45336 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380406 group7_380406_valid 40 ⟨7, 380406, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45337. -/
noncomputable def v45337 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380406 group7_380406_valid 41 ⟨7, 380406, 11, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45338. -/
noncomputable def v45338 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380406 group7_380406_valid 42 ⟨7, 380406, 11, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45339. -/
noncomputable def v45339 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380406 group7_380406_valid 43 ⟨7, 380406, 11, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45340. -/
noncomputable def v45340 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380406 group7_380406_valid 44 ⟨7, 380406, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45341. -/
noncomputable def v45341 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380406 group7_380406_valid 45 ⟨7, 380406, 14, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45342. -/
noncomputable def v45342 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380406 group7_380406_valid 46 ⟨7, 380406, 14, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45343. -/
noncomputable def v45343 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380406 group7_380406_valid 47 ⟨7, 380406, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45344. -/
noncomputable def v45344 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380406 group7_380406_valid 48 ⟨7, 380406, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45345. -/
noncomputable def v45345 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380406 group7_380406_valid 49 ⟨7, 380406, 15, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45346. -/
noncomputable def v45346 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380406 group7_380406_valid 50 ⟨7, 380406, 18, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 380407. -/
noncomputable def group7Mask380407 : List PatternKey := [⟨7, 380407, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 380407, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380407, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380407, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380407, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380407, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380407, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380407, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380407, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380407, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380407, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380407, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380407, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380407, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380407, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380407, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380407, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380407, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380407, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380407, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380407, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380407, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380407, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380407, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380407, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380407, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380407, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380407, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380407, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380407, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380407, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380407, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380407, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380407, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380407, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380407, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380407, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380407, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380407, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380407, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380407, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380407, 4, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380407, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380407, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380407, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380407, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380407, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380407, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380407, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380407, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380407, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380407, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380407, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380407, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380407, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380407, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380407, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380407, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380407, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380407, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_380407_valid : ∀ k ∈ group7Mask380407, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (380407 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 45347. -/
noncomputable def v45347 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 0 ⟨7, 380407, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45348. -/
noncomputable def v45348 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 1 ⟨7, 380407, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45349. -/
noncomputable def v45349 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 2 ⟨7, 380407, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45350. -/
noncomputable def v45350 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 3 ⟨7, 380407, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45351. -/
noncomputable def v45351 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 4 ⟨7, 380407, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45352. -/
noncomputable def v45352 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 5 ⟨7, 380407, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45353. -/
noncomputable def v45353 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 6 ⟨7, 380407, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45354. -/
noncomputable def v45354 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 7 ⟨7, 380407, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45355. -/
noncomputable def v45355 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 8 ⟨7, 380407, 0, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45356. -/
noncomputable def v45356 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 9 ⟨7, 380407, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45357. -/
noncomputable def v45357 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 10 ⟨7, 380407, 1, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45358. -/
noncomputable def v45358 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 11 ⟨7, 380407, 1, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45359. -/
noncomputable def v45359 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 12 ⟨7, 380407, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45360. -/
noncomputable def v45360 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 13 ⟨7, 380407, 1, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45361. -/
noncomputable def v45361 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 14 ⟨7, 380407, 1, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45362. -/
noncomputable def v45362 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 15 ⟨7, 380407, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45363. -/
noncomputable def v45363 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 16 ⟨7, 380407, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45364. -/
noncomputable def v45364 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 17 ⟨7, 380407, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45365. -/
noncomputable def v45365 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 18 ⟨7, 380407, 1, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45366. -/
noncomputable def v45366 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 19 ⟨7, 380407, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45367. -/
noncomputable def v45367 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 20 ⟨7, 380407, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45368. -/
noncomputable def v45368 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 21 ⟨7, 380407, 1, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45369. -/
noncomputable def v45369 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 22 ⟨7, 380407, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45370. -/
noncomputable def v45370 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 23 ⟨7, 380407, 2, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45371. -/
noncomputable def v45371 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 24 ⟨7, 380407, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45372. -/
noncomputable def v45372 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 25 ⟨7, 380407, 2, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45373. -/
noncomputable def v45373 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 26 ⟨7, 380407, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45374. -/
noncomputable def v45374 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 27 ⟨7, 380407, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45375. -/
noncomputable def v45375 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 28 ⟨7, 380407, 2, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45376. -/
noncomputable def v45376 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 29 ⟨7, 380407, 2, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45377. -/
noncomputable def v45377 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 30 ⟨7, 380407, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45378. -/
noncomputable def v45378 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 31 ⟨7, 380407, 2, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45379. -/
noncomputable def v45379 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 32 ⟨7, 380407, 2, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45380. -/
noncomputable def v45380 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 33 ⟨7, 380407, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45381. -/
noncomputable def v45381 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 34 ⟨7, 380407, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45382. -/
noncomputable def v45382 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 35 ⟨7, 380407, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45383. -/
noncomputable def v45383 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 36 ⟨7, 380407, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45384. -/
noncomputable def v45384 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 37 ⟨7, 380407, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45385. -/
noncomputable def v45385 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 38 ⟨7, 380407, 4, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45386. -/
noncomputable def v45386 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 39 ⟨7, 380407, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45387. -/
noncomputable def v45387 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 40 ⟨7, 380407, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45388. -/
noncomputable def v45388 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 41 ⟨7, 380407, 4, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45389. -/
noncomputable def v45389 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 42 ⟨7, 380407, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45390. -/
noncomputable def v45390 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 43 ⟨7, 380407, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45391. -/
noncomputable def v45391 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 44 ⟨7, 380407, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45392. -/
noncomputable def v45392 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 45 ⟨7, 380407, 5, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45393. -/
noncomputable def v45393 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 46 ⟨7, 380407, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45394. -/
noncomputable def v45394 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 47 ⟨7, 380407, 5, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45395. -/
noncomputable def v45395 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 48 ⟨7, 380407, 5, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45396. -/
noncomputable def v45396 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 49 ⟨7, 380407, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45397. -/
noncomputable def v45397 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 50 ⟨7, 380407, 11, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45398. -/
noncomputable def v45398 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 51 ⟨7, 380407, 11, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45399. -/
noncomputable def v45399 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 52 ⟨7, 380407, 11, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45400. -/
noncomputable def v45400 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 53 ⟨7, 380407, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45401. -/
noncomputable def v45401 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 54 ⟨7, 380407, 14, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45402. -/
noncomputable def v45402 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 55 ⟨7, 380407, 14, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45403. -/
noncomputable def v45403 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 56 ⟨7, 380407, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45404. -/
noncomputable def v45404 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 57 ⟨7, 380407, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45405. -/
noncomputable def v45405 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 58 ⟨7, 380407, 15, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45406. -/
noncomputable def v45406 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380407 group7_380407_valid 59 ⟨7, 380407, 18, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 380410. -/
noncomputable def group7Mask380410 : List PatternKey := [⟨7, 380410, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 380410, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380410, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380410, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380410, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380410, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380410, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380410, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380410, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380410, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380410, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380410, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380410, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380410, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380410, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380410, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380410, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380410, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380410, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380410, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380410, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380410, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380410, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380410, 4, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380410, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380410, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380410, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380410, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380410, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380410, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380410, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380410, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380410, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380410, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380410, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380410, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380410, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380410, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380410, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380410, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380410, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380410, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380410, 8, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380410, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380410, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380410, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380410, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380410, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380410, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_380410_valid : ∀ k ∈ group7Mask380410, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (380410 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 45407. -/
noncomputable def v45407 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380410 group7_380410_valid 0 ⟨7, 380410, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45408. -/
noncomputable def v45408 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380410 group7_380410_valid 1 ⟨7, 380410, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45409. -/
noncomputable def v45409 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380410 group7_380410_valid 2 ⟨7, 380410, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45410. -/
noncomputable def v45410 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380410 group7_380410_valid 3 ⟨7, 380410, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45411. -/
noncomputable def v45411 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380410 group7_380410_valid 4 ⟨7, 380410, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45412. -/
noncomputable def v45412 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380410 group7_380410_valid 5 ⟨7, 380410, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45413. -/
noncomputable def v45413 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380410 group7_380410_valid 6 ⟨7, 380410, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45414. -/
noncomputable def v45414 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380410 group7_380410_valid 7 ⟨7, 380410, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45415. -/
noncomputable def v45415 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380410 group7_380410_valid 8 ⟨7, 380410, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45416. -/
noncomputable def v45416 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380410 group7_380410_valid 9 ⟨7, 380410, 1, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45417. -/
noncomputable def v45417 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380410 group7_380410_valid 10 ⟨7, 380410, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45418. -/
noncomputable def v45418 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380410 group7_380410_valid 11 ⟨7, 380410, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45419. -/
noncomputable def v45419 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380410 group7_380410_valid 12 ⟨7, 380410, 1, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45420. -/
noncomputable def v45420 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380410 group7_380410_valid 13 ⟨7, 380410, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45421. -/
noncomputable def v45421 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380410 group7_380410_valid 14 ⟨7, 380410, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45422. -/
noncomputable def v45422 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380410 group7_380410_valid 15 ⟨7, 380410, 4, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45423. -/
noncomputable def v45423 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380410 group7_380410_valid 16 ⟨7, 380410, 4, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45424. -/
noncomputable def v45424 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380410 group7_380410_valid 17 ⟨7, 380410, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45425. -/
noncomputable def v45425 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380410 group7_380410_valid 18 ⟨7, 380410, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45426. -/
noncomputable def v45426 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380410 group7_380410_valid 19 ⟨7, 380410, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45427. -/
noncomputable def v45427 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380410 group7_380410_valid 20 ⟨7, 380410, 4, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45428. -/
noncomputable def v45428 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380410 group7_380410_valid 21 ⟨7, 380410, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45429. -/
noncomputable def v45429 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380410 group7_380410_valid 22 ⟨7, 380410, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45430. -/
noncomputable def v45430 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380410 group7_380410_valid 23 ⟨7, 380410, 4, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45431. -/
noncomputable def v45431 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380410 group7_380410_valid 24 ⟨7, 380410, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45432. -/
noncomputable def v45432 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380410 group7_380410_valid 25 ⟨7, 380410, 6, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45433. -/
noncomputable def v45433 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380410 group7_380410_valid 26 ⟨7, 380410, 6, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45434. -/
noncomputable def v45434 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380410 group7_380410_valid 27 ⟨7, 380410, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45435. -/
noncomputable def v45435 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380410 group7_380410_valid 28 ⟨7, 380410, 6, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45436. -/
noncomputable def v45436 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380410 group7_380410_valid 29 ⟨7, 380410, 6, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45437. -/
noncomputable def v45437 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380410 group7_380410_valid 30 ⟨7, 380410, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45438. -/
noncomputable def v45438 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380410 group7_380410_valid 31 ⟨7, 380410, 6, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45439. -/
noncomputable def v45439 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380410 group7_380410_valid 32 ⟨7, 380410, 6, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45440. -/
noncomputable def v45440 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380410 group7_380410_valid 33 ⟨7, 380410, 7, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45441. -/
noncomputable def v45441 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380410 group7_380410_valid 34 ⟨7, 380410, 7, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45442. -/
noncomputable def v45442 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380410 group7_380410_valid 35 ⟨7, 380410, 7, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45443. -/
noncomputable def v45443 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380410 group7_380410_valid 36 ⟨7, 380410, 7, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45444. -/
noncomputable def v45444 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380410 group7_380410_valid 37 ⟨7, 380410, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45445. -/
noncomputable def v45445 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380410 group7_380410_valid 38 ⟨7, 380410, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45446. -/
noncomputable def v45446 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380410 group7_380410_valid 39 ⟨7, 380410, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45447. -/
noncomputable def v45447 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380410 group7_380410_valid 40 ⟨7, 380410, 8, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45448. -/
noncomputable def v45448 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380410 group7_380410_valid 41 ⟨7, 380410, 8, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45449. -/
noncomputable def v45449 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380410 group7_380410_valid 42 ⟨7, 380410, 8, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45450. -/
noncomputable def v45450 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380410 group7_380410_valid 43 ⟨7, 380410, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45451. -/
noncomputable def v45451 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380410 group7_380410_valid 44 ⟨7, 380410, 10, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45452. -/
noncomputable def v45452 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380410 group7_380410_valid 45 ⟨7, 380410, 10, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45453. -/
noncomputable def v45453 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380410 group7_380410_valid 46 ⟨7, 380410, 10, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45454. -/
noncomputable def v45454 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380410 group7_380410_valid 47 ⟨7, 380410, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45455. -/
noncomputable def v45455 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380410 group7_380410_valid 48 ⟨7, 380410, 14, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 380411. -/
noncomputable def group7Mask380411 : List PatternKey := [⟨7, 380411, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 380411, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380411, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380411, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380411, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380411, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380411, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380411, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380411, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380411, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380411, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380411, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380411, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380411, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380411, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380411, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380411, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380411, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380411, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380411, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380411, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380411, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380411, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380411, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380411, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380411, 4, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380411, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380411, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380411, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380411, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380411, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380411, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380411, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380411, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380411, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380411, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380411, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380411, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380411, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380411, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380411, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380411, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380411, 8, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380411, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380411, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380411, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380411, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380411, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380411, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380411, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380411, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380411, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380411, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_380411_valid : ∀ k ∈ group7Mask380411, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (380411 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 45456. -/
noncomputable def v45456 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 0 ⟨7, 380411, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45457. -/
noncomputable def v45457 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 1 ⟨7, 380411, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45458. -/
noncomputable def v45458 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 2 ⟨7, 380411, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45459. -/
noncomputable def v45459 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 3 ⟨7, 380411, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45460. -/
noncomputable def v45460 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 4 ⟨7, 380411, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45461. -/
noncomputable def v45461 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 5 ⟨7, 380411, 0, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45462. -/
noncomputable def v45462 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 6 ⟨7, 380411, 0, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45463. -/
noncomputable def v45463 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 7 ⟨7, 380411, 0, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45464. -/
noncomputable def v45464 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 8 ⟨7, 380411, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45465. -/
noncomputable def v45465 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 9 ⟨7, 380411, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45466. -/
noncomputable def v45466 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 10 ⟨7, 380411, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45467. -/
noncomputable def v45467 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 11 ⟨7, 380411, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45468. -/
noncomputable def v45468 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 12 ⟨7, 380411, 0, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45469. -/
noncomputable def v45469 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 13 ⟨7, 380411, 0, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45470. -/
noncomputable def v45470 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 14 ⟨7, 380411, 1, 1, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45471. -/
noncomputable def v45471 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 15 ⟨7, 380411, 1, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45472. -/
noncomputable def v45472 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 16 ⟨7, 380411, 1, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45473. -/
noncomputable def v45473 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 17 ⟨7, 380411, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45474. -/
noncomputable def v45474 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 18 ⟨7, 380411, 1, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45475. -/
noncomputable def v45475 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 19 ⟨7, 380411, 1, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45476. -/
noncomputable def v45476 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 20 ⟨7, 380411, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45477. -/
noncomputable def v45477 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 21 ⟨7, 380411, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45478. -/
noncomputable def v45478 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 22 ⟨7, 380411, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45479. -/
noncomputable def v45479 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 23 ⟨7, 380411, 1, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45480. -/
noncomputable def v45480 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 24 ⟨7, 380411, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45481. -/
noncomputable def v45481 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 25 ⟨7, 380411, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45482. -/
noncomputable def v45482 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 26 ⟨7, 380411, 1, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45483. -/
noncomputable def v45483 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 27 ⟨7, 380411, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45484. -/
noncomputable def v45484 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 28 ⟨7, 380411, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45485. -/
noncomputable def v45485 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 29 ⟨7, 380411, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45486. -/
noncomputable def v45486 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 30 ⟨7, 380411, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45487. -/
noncomputable def v45487 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 31 ⟨7, 380411, 3, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45488. -/
noncomputable def v45488 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 32 ⟨7, 380411, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45489. -/
noncomputable def v45489 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 33 ⟨7, 380411, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45490. -/
noncomputable def v45490 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 34 ⟨7, 380411, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45491. -/
noncomputable def v45491 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 35 ⟨7, 380411, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45492. -/
noncomputable def v45492 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 36 ⟨7, 380411, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45493. -/
noncomputable def v45493 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 37 ⟨7, 380411, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45494. -/
noncomputable def v45494 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 38 ⟨7, 380411, 3, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45495. -/
noncomputable def v45495 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 39 ⟨7, 380411, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45496. -/
noncomputable def v45496 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 40 ⟨7, 380411, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45497. -/
noncomputable def v45497 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 41 ⟨7, 380411, 4, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45498. -/
noncomputable def v45498 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 42 ⟨7, 380411, 4, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45499. -/
noncomputable def v45499 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 43 ⟨7, 380411, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45500. -/
noncomputable def v45500 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 44 ⟨7, 380411, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45501. -/
noncomputable def v45501 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 45 ⟨7, 380411, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45502. -/
noncomputable def v45502 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 46 ⟨7, 380411, 4, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45503. -/
noncomputable def v45503 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 47 ⟨7, 380411, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45504. -/
noncomputable def v45504 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 48 ⟨7, 380411, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45505. -/
noncomputable def v45505 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 49 ⟨7, 380411, 4, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45506. -/
noncomputable def v45506 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 50 ⟨7, 380411, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45507. -/
noncomputable def v45507 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 51 ⟨7, 380411, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45508. -/
noncomputable def v45508 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 52 ⟨7, 380411, 5, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45509. -/
noncomputable def v45509 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 53 ⟨7, 380411, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45510. -/
noncomputable def v45510 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 54 ⟨7, 380411, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45511. -/
noncomputable def v45511 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 55 ⟨7, 380411, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45512. -/
noncomputable def v45512 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 56 ⟨7, 380411, 5, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45513. -/
noncomputable def v45513 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 57 ⟨7, 380411, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45514. -/
noncomputable def v45514 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 58 ⟨7, 380411, 5, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45515. -/
noncomputable def v45515 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 59 ⟨7, 380411, 5, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45516. -/
noncomputable def v45516 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 60 ⟨7, 380411, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45517. -/
noncomputable def v45517 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 61 ⟨7, 380411, 6, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45518. -/
noncomputable def v45518 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 62 ⟨7, 380411, 6, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45519. -/
noncomputable def v45519 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 63 ⟨7, 380411, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45520. -/
noncomputable def v45520 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 64 ⟨7, 380411, 6, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45521. -/
noncomputable def v45521 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 65 ⟨7, 380411, 6, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45522. -/
noncomputable def v45522 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 66 ⟨7, 380411, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45523. -/
noncomputable def v45523 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 67 ⟨7, 380411, 6, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45524. -/
noncomputable def v45524 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 68 ⟨7, 380411, 6, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45525. -/
noncomputable def v45525 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 69 ⟨7, 380411, 7, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45526. -/
noncomputable def v45526 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 70 ⟨7, 380411, 7, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45527. -/
noncomputable def v45527 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 71 ⟨7, 380411, 7, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45528. -/
noncomputable def v45528 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 72 ⟨7, 380411, 7, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45529. -/
noncomputable def v45529 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 73 ⟨7, 380411, 7, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45530. -/
noncomputable def v45530 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 74 ⟨7, 380411, 7, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45531. -/
noncomputable def v45531 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 75 ⟨7, 380411, 7, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45532. -/
noncomputable def v45532 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 76 ⟨7, 380411, 7, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45533. -/
noncomputable def v45533 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 77 ⟨7, 380411, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45534. -/
noncomputable def v45534 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 78 ⟨7, 380411, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45535. -/
noncomputable def v45535 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 79 ⟨7, 380411, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45536. -/
noncomputable def v45536 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 80 ⟨7, 380411, 8, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45537. -/
noncomputable def v45537 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 81 ⟨7, 380411, 8, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45538. -/
noncomputable def v45538 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 82 ⟨7, 380411, 8, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45539. -/
noncomputable def v45539 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 83 ⟨7, 380411, 8, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45540. -/
noncomputable def v45540 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 84 ⟨7, 380411, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45541. -/
noncomputable def v45541 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 85 ⟨7, 380411, 10, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45542. -/
noncomputable def v45542 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 86 ⟨7, 380411, 10, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45543. -/
noncomputable def v45543 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 87 ⟨7, 380411, 10, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45544. -/
noncomputable def v45544 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 88 ⟨7, 380411, 10, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45545. -/
noncomputable def v45545 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 89 ⟨7, 380411, 10, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45546. -/
noncomputable def v45546 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 90 ⟨7, 380411, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45547. -/
noncomputable def v45547 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 91 ⟨7, 380411, 11, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45548. -/
noncomputable def v45548 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 92 ⟨7, 380411, 11, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45549. -/
noncomputable def v45549 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 93 ⟨7, 380411, 11, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45550. -/
noncomputable def v45550 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 94 ⟨7, 380411, 11, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45551. -/
noncomputable def v45551 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 95 ⟨7, 380411, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45552. -/
noncomputable def v45552 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 96 ⟨7, 380411, 14, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45553. -/
noncomputable def v45553 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 97 ⟨7, 380411, 14, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45554. -/
noncomputable def v45554 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 98 ⟨7, 380411, 14, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45555. -/
noncomputable def v45555 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 99 ⟨7, 380411, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45556. -/
noncomputable def v45556 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 100 ⟨7, 380411, 15, 16, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45557. -/
noncomputable def v45557 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 101 ⟨7, 380411, 15, 18, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45558. -/
noncomputable def v45558 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 102 ⟨7, 380411, 16, 16, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45559. -/
noncomputable def v45559 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 103 ⟨7, 380411, 16, 18, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45560. -/
noncomputable def v45560 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380411 group7_380411_valid 104 ⟨7, 380411, 18, 18, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
end EN.Certificate.SharedKeys
