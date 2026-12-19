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
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0040698

/-! Certify the serialized canonical keys of the patterns used in the replay. -/

@[expose] public section

namespace EN.Certificate.SharedKeys
/-- The canonical keys on 7 active vertices and adjacency mask 40694. -/
noncomputable def group7Mask40694 : List PatternKey := [⟨7, 40694, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 40694, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40694, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40694, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40694, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40694,
    1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40694, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40694, 1, 12,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40694, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40694, 4, 4, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 40694, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40694, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 40694, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40694, 4, 11, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 40694, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40694, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 40694, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40694, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40694, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_40694_valid : ∀ k ∈ group7Mask40694, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (40694 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 23913. -/
noncomputable def v23913 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40694 group7_40694_valid 0 ⟨7, 40694, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23914. -/
noncomputable def v23914 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40694 group7_40694_valid 1 ⟨7, 40694, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23915. -/
noncomputable def v23915 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40694 group7_40694_valid 2 ⟨7, 40694, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23916. -/
noncomputable def v23916 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40694 group7_40694_valid 3 ⟨7, 40694, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23917. -/
noncomputable def v23917 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40694 group7_40694_valid 4 ⟨7, 40694, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23918. -/
noncomputable def v23918 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40694 group7_40694_valid 5 ⟨7, 40694, 1, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23919. -/
noncomputable def v23919 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40694 group7_40694_valid 6 ⟨7, 40694, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23920. -/
noncomputable def v23920 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40694 group7_40694_valid 7 ⟨7, 40694, 1, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23921. -/
noncomputable def v23921 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40694 group7_40694_valid 8 ⟨7, 40694, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23922. -/
noncomputable def v23922 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40694 group7_40694_valid 9 ⟨7, 40694, 4, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23923. -/
noncomputable def v23923 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40694 group7_40694_valid 10 ⟨7, 40694, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23924. -/
noncomputable def v23924 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40694 group7_40694_valid 11 ⟨7, 40694, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23925. -/
noncomputable def v23925 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40694 group7_40694_valid 12 ⟨7, 40694, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23926. -/
noncomputable def v23926 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40694 group7_40694_valid 13 ⟨7, 40694, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23927. -/
noncomputable def v23927 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40694 group7_40694_valid 14 ⟨7, 40694, 4, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23928. -/
noncomputable def v23928 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40694 group7_40694_valid 15 ⟨7, 40694, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23929. -/
noncomputable def v23929 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40694 group7_40694_valid 16 ⟨7, 40694, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23930. -/
noncomputable def v23930 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40694 group7_40694_valid 17 ⟨7, 40694, 12, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23931. -/
noncomputable def v23931 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40694 group7_40694_valid 18 ⟨7, 40694, 12, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 40695. -/
noncomputable def group7Mask40695 : List PatternKey := [⟨7, 40695, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 40695, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40695, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40695, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40695, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40695,
    1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40695, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40695, 1, 4, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40695, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40695, 1, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 40695, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40695, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 40695, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40695, 1, 15, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 40695, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40695, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40695, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40695, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40695,
    4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40695, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40695, 11,
    11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40695, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40695, 12, 12,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40695, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_40695_valid : ∀ k ∈ group7Mask40695, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (40695 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 23932. -/
noncomputable def v23932 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40695 group7_40695_valid 0 ⟨7, 40695, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23933. -/
noncomputable def v23933 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40695 group7_40695_valid 1 ⟨7, 40695, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23934. -/
noncomputable def v23934 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40695 group7_40695_valid 2 ⟨7, 40695, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23935. -/
noncomputable def v23935 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40695 group7_40695_valid 3 ⟨7, 40695, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23936. -/
noncomputable def v23936 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40695 group7_40695_valid 4 ⟨7, 40695, 0, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23937. -/
noncomputable def v23937 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40695 group7_40695_valid 5 ⟨7, 40695, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23938. -/
noncomputable def v23938 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40695 group7_40695_valid 6 ⟨7, 40695, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23939. -/
noncomputable def v23939 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40695 group7_40695_valid 7 ⟨7, 40695, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23940. -/
noncomputable def v23940 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40695 group7_40695_valid 8 ⟨7, 40695, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23941. -/
noncomputable def v23941 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40695 group7_40695_valid 9 ⟨7, 40695, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23942. -/
noncomputable def v23942 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40695 group7_40695_valid 10 ⟨7, 40695, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23943. -/
noncomputable def v23943 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40695 group7_40695_valid 11 ⟨7, 40695, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23944. -/
noncomputable def v23944 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40695 group7_40695_valid 12 ⟨7, 40695, 1, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23945. -/
noncomputable def v23945 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40695 group7_40695_valid 13 ⟨7, 40695, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23946. -/
noncomputable def v23946 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40695 group7_40695_valid 14 ⟨7, 40695, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23947. -/
noncomputable def v23947 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40695 group7_40695_valid 15 ⟨7, 40695, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23948. -/
noncomputable def v23948 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40695 group7_40695_valid 16 ⟨7, 40695, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23949. -/
noncomputable def v23949 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40695 group7_40695_valid 17 ⟨7, 40695, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23950. -/
noncomputable def v23950 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40695 group7_40695_valid 18 ⟨7, 40695, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23951. -/
noncomputable def v23951 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40695 group7_40695_valid 19 ⟨7, 40695, 4, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23952. -/
noncomputable def v23952 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40695 group7_40695_valid 20 ⟨7, 40695, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23953. -/
noncomputable def v23953 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40695 group7_40695_valid 21 ⟨7, 40695, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23954. -/
noncomputable def v23954 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40695 group7_40695_valid 22 ⟨7, 40695, 12, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23955. -/
noncomputable def v23955 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40695 group7_40695_valid 23 ⟨7, 40695, 12, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23956. -/
noncomputable def v23956 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0040698.keys40698
    EN.Certificate.ReplayTargetKeys.Mask0040698.keys40698_valid 0 ⟨7, 40698, 1, 1, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23957. -/
noncomputable def v23957 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0040698.keys40698
    EN.Certificate.ReplayTargetKeys.Mask0040698.keys40698_valid 1 ⟨7, 40698, 1, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23958. -/
noncomputable def v23958 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0040698.keys40698
    EN.Certificate.ReplayTargetKeys.Mask0040698.keys40698_valid 2 ⟨7, 40698, 1, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23959. -/
noncomputable def v23959 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0040698.keys40698
    EN.Certificate.ReplayTargetKeys.Mask0040698.keys40698_valid 3 ⟨7, 40698, 1, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23960. -/
noncomputable def v23960 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0040698.keys40698
    EN.Certificate.ReplayTargetKeys.Mask0040698.keys40698_valid 4 ⟨7, 40698, 1, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23961. -/
noncomputable def v23961 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0040698.keys40698
    EN.Certificate.ReplayTargetKeys.Mask0040698.keys40698_valid 5 ⟨7, 40698, 1, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23962. -/
noncomputable def v23962 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0040698.keys40698
    EN.Certificate.ReplayTargetKeys.Mask0040698.keys40698_valid 6 ⟨7, 40698, 1, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23963. -/
noncomputable def v23963 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0040698.keys40698
    EN.Certificate.ReplayTargetKeys.Mask0040698.keys40698_valid 7 ⟨7, 40698, 1, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23964. -/
noncomputable def v23964 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0040698.keys40698
    EN.Certificate.ReplayTargetKeys.Mask0040698.keys40698_valid 8 ⟨7, 40698, 1, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23965. -/
noncomputable def v23965 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0040698.keys40698
    EN.Certificate.ReplayTargetKeys.Mask0040698.keys40698_valid 9 ⟨7, 40698, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23966. -/
noncomputable def v23966 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0040698.keys40698
    EN.Certificate.ReplayTargetKeys.Mask0040698.keys40698_valid 10 ⟨7, 40698, 3, 4, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23967. -/
noncomputable def v23967 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0040698.keys40698
    EN.Certificate.ReplayTargetKeys.Mask0040698.keys40698_valid 11 ⟨7, 40698, 3, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23968. -/
noncomputable def v23968 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0040698.keys40698
    EN.Certificate.ReplayTargetKeys.Mask0040698.keys40698_valid 12 ⟨7, 40698, 3, 9, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23969. -/
noncomputable def v23969 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0040698.keys40698
    EN.Certificate.ReplayTargetKeys.Mask0040698.keys40698_valid 13 ⟨7, 40698, 3, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23970. -/
noncomputable def v23970 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0040698.keys40698
    EN.Certificate.ReplayTargetKeys.Mask0040698.keys40698_valid 14 ⟨7, 40698, 3, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23971. -/
noncomputable def v23971 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0040698.keys40698
    EN.Certificate.ReplayTargetKeys.Mask0040698.keys40698_valid 15 ⟨7, 40698, 3, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23972. -/
noncomputable def v23972 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0040698.keys40698
    EN.Certificate.ReplayTargetKeys.Mask0040698.keys40698_valid 16 ⟨7, 40698, 4, 4, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23973. -/
noncomputable def v23973 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0040698.keys40698
    EN.Certificate.ReplayTargetKeys.Mask0040698.keys40698_valid 17 ⟨7, 40698, 4, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23974. -/
noncomputable def v23974 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0040698.keys40698
    EN.Certificate.ReplayTargetKeys.Mask0040698.keys40698_valid 18 ⟨7, 40698, 4, 9, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23975. -/
noncomputable def v23975 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0040698.keys40698
    EN.Certificate.ReplayTargetKeys.Mask0040698.keys40698_valid 19 ⟨7, 40698, 4, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23976. -/
noncomputable def v23976 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0040698.keys40698
    EN.Certificate.ReplayTargetKeys.Mask0040698.keys40698_valid 20 ⟨7, 40698, 4, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23977. -/
noncomputable def v23977 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0040698.keys40698
    EN.Certificate.ReplayTargetKeys.Mask0040698.keys40698_valid 21 ⟨7, 40698, 4, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23978. -/
noncomputable def v23978 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0040698.keys40698
    EN.Certificate.ReplayTargetKeys.Mask0040698.keys40698_valid 22 ⟨7, 40698, 4, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23979. -/
noncomputable def v23979 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0040698.keys40698
    EN.Certificate.ReplayTargetKeys.Mask0040698.keys40698_valid 23 ⟨7, 40698, 11, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23980. -/
noncomputable def v23980 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0040698.keys40698
    EN.Certificate.ReplayTargetKeys.Mask0040698.keys40698_valid 24 ⟨7, 40698, 11, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23981. -/
noncomputable def v23981 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0040698.keys40698
    EN.Certificate.ReplayTargetKeys.Mask0040698.keys40698_valid 25 ⟨7, 40698, 11, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23982. -/
noncomputable def v23982 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0040698.keys40698
    EN.Certificate.ReplayTargetKeys.Mask0040698.keys40698_valid 26 ⟨7, 40698, 15, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 40699. -/
noncomputable def group7Mask40699 : List PatternKey := [⟨7, 40699, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 40699, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40699, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40699, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40699, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40699,
    0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40699, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40699, 1, 3,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40699, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40699, 1, 6, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 40699, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40699, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 40699, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40699, 1, 12, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 40699, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40699, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40699, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40699, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40699,
    3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40699, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40699, 3, 12,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40699, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40699, 4, 4, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 40699, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40699, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 40699, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40699, 4, 11, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 40699, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40699, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40699, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40699, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40699, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40699, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_40699_valid : ∀ k ∈ group7Mask40699, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (40699 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 23983. -/
noncomputable def v23983 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40699 group7_40699_valid 0 ⟨7, 40699, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23984. -/
noncomputable def v23984 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40699 group7_40699_valid 1 ⟨7, 40699, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23985. -/
noncomputable def v23985 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40699 group7_40699_valid 2 ⟨7, 40699, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23986. -/
noncomputable def v23986 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40699 group7_40699_valid 3 ⟨7, 40699, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23987. -/
noncomputable def v23987 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40699 group7_40699_valid 4 ⟨7, 40699, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23988. -/
noncomputable def v23988 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40699 group7_40699_valid 5 ⟨7, 40699, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23989. -/
noncomputable def v23989 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40699 group7_40699_valid 6 ⟨7, 40699, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23990. -/
noncomputable def v23990 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40699 group7_40699_valid 7 ⟨7, 40699, 1, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23991. -/
noncomputable def v23991 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40699 group7_40699_valid 8 ⟨7, 40699, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23992. -/
noncomputable def v23992 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40699 group7_40699_valid 9 ⟨7, 40699, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23993. -/
noncomputable def v23993 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40699 group7_40699_valid 10 ⟨7, 40699, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23994. -/
noncomputable def v23994 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40699 group7_40699_valid 11 ⟨7, 40699, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23995. -/
noncomputable def v23995 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40699 group7_40699_valid 12 ⟨7, 40699, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23996. -/
noncomputable def v23996 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40699 group7_40699_valid 13 ⟨7, 40699, 1, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23997. -/
noncomputable def v23997 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40699 group7_40699_valid 14 ⟨7, 40699, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23998. -/
noncomputable def v23998 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40699 group7_40699_valid 15 ⟨7, 40699, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23999. -/
noncomputable def v23999 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40699 group7_40699_valid 16 ⟨7, 40699, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24000. -/
noncomputable def v24000 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40699 group7_40699_valid 17 ⟨7, 40699, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24001. -/
noncomputable def v24001 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40699 group7_40699_valid 18 ⟨7, 40699, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24002. -/
noncomputable def v24002 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40699 group7_40699_valid 19 ⟨7, 40699, 3, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24003. -/
noncomputable def v24003 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40699 group7_40699_valid 20 ⟨7, 40699, 3, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24004. -/
noncomputable def v24004 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40699 group7_40699_valid 21 ⟨7, 40699, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24005. -/
noncomputable def v24005 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40699 group7_40699_valid 22 ⟨7, 40699, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24006. -/
noncomputable def v24006 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40699 group7_40699_valid 23 ⟨7, 40699, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24007. -/
noncomputable def v24007 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40699 group7_40699_valid 24 ⟨7, 40699, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24008. -/
noncomputable def v24008 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40699 group7_40699_valid 25 ⟨7, 40699, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24009. -/
noncomputable def v24009 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40699 group7_40699_valid 26 ⟨7, 40699, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24010. -/
noncomputable def v24010 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40699 group7_40699_valid 27 ⟨7, 40699, 4, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24011. -/
noncomputable def v24011 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40699 group7_40699_valid 28 ⟨7, 40699, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24012. -/
noncomputable def v24012 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40699 group7_40699_valid 29 ⟨7, 40699, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24013. -/
noncomputable def v24013 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40699 group7_40699_valid 30 ⟨7, 40699, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24014. -/
noncomputable def v24014 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40699 group7_40699_valid 31 ⟨7, 40699, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24015. -/
noncomputable def v24015 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40699 group7_40699_valid 32 ⟨7, 40699, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 40702. -/
noncomputable def group7Mask40702 : List PatternKey := [⟨7, 40702, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 40702, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40702, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40702, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40702, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40702,
    1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40702, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40702, 1, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40702, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40702, 1, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 40702, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40702, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 40702, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40702, 3, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 40702, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40702, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40702, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40702, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40702,
    4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40702, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40702, 4, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40702, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40702, 4, 12, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 40702, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40702, 6, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 40702, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40702, 6, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 40702, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40702, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 40702, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40702, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40702, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40702, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40702,
    11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40702, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40702, 12,
    12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40702, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_40702_valid : ∀ k ∈ group7Mask40702, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (40702 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 24016. -/
noncomputable def v24016 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40702 group7_40702_valid 0 ⟨7, 40702, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24017. -/
noncomputable def v24017 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40702 group7_40702_valid 1 ⟨7, 40702, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24018. -/
noncomputable def v24018 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40702 group7_40702_valid 2 ⟨7, 40702, 1, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24019. -/
noncomputable def v24019 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40702 group7_40702_valid 3 ⟨7, 40702, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24020. -/
noncomputable def v24020 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40702 group7_40702_valid 4 ⟨7, 40702, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24021. -/
noncomputable def v24021 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40702 group7_40702_valid 5 ⟨7, 40702, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24022. -/
noncomputable def v24022 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40702 group7_40702_valid 6 ⟨7, 40702, 1, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24023. -/
noncomputable def v24023 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40702 group7_40702_valid 7 ⟨7, 40702, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24024. -/
noncomputable def v24024 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40702 group7_40702_valid 8 ⟨7, 40702, 1, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24025. -/
noncomputable def v24025 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40702 group7_40702_valid 9 ⟨7, 40702, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24026. -/
noncomputable def v24026 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40702 group7_40702_valid 10 ⟨7, 40702, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24027. -/
noncomputable def v24027 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40702 group7_40702_valid 11 ⟨7, 40702, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24028. -/
noncomputable def v24028 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40702 group7_40702_valid 12 ⟨7, 40702, 3, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24029. -/
noncomputable def v24029 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40702 group7_40702_valid 13 ⟨7, 40702, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24030. -/
noncomputable def v24030 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40702 group7_40702_valid 14 ⟨7, 40702, 3, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24031. -/
noncomputable def v24031 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40702 group7_40702_valid 15 ⟨7, 40702, 3, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24032. -/
noncomputable def v24032 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40702 group7_40702_valid 16 ⟨7, 40702, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24033. -/
noncomputable def v24033 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40702 group7_40702_valid 17 ⟨7, 40702, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24034. -/
noncomputable def v24034 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40702 group7_40702_valid 18 ⟨7, 40702, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24035. -/
noncomputable def v24035 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40702 group7_40702_valid 19 ⟨7, 40702, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24036. -/
noncomputable def v24036 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40702 group7_40702_valid 20 ⟨7, 40702, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24037. -/
noncomputable def v24037 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40702 group7_40702_valid 21 ⟨7, 40702, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24038. -/
noncomputable def v24038 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40702 group7_40702_valid 22 ⟨7, 40702, 4, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24039. -/
noncomputable def v24039 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40702 group7_40702_valid 23 ⟨7, 40702, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24040. -/
noncomputable def v24040 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40702 group7_40702_valid 24 ⟨7, 40702, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24041. -/
noncomputable def v24041 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40702 group7_40702_valid 25 ⟨7, 40702, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24042. -/
noncomputable def v24042 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40702 group7_40702_valid 26 ⟨7, 40702, 6, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24043. -/
noncomputable def v24043 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40702 group7_40702_valid 27 ⟨7, 40702, 6, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24044. -/
noncomputable def v24044 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40702 group7_40702_valid 28 ⟨7, 40702, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24045. -/
noncomputable def v24045 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40702 group7_40702_valid 29 ⟨7, 40702, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24046. -/
noncomputable def v24046 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40702 group7_40702_valid 30 ⟨7, 40702, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24047. -/
noncomputable def v24047 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40702 group7_40702_valid 31 ⟨7, 40702, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24048. -/
noncomputable def v24048 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40702 group7_40702_valid 32 ⟨7, 40702, 9, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24049. -/
noncomputable def v24049 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40702 group7_40702_valid 33 ⟨7, 40702, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24050. -/
noncomputable def v24050 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40702 group7_40702_valid 34 ⟨7, 40702, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24051. -/
noncomputable def v24051 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40702 group7_40702_valid 35 ⟨7, 40702, 12, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24052. -/
noncomputable def v24052 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40702 group7_40702_valid 36 ⟨7, 40702, 12, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 40703. -/
noncomputable def group7Mask40703 : List PatternKey := [⟨7, 40703, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 40703, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40703, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40703, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40703, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40703,
    0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40703, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40703, 0, 12,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40703, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40703, 1, 2, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 40703, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40703, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 40703, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40703, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 40703, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40703, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40703, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40703, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40703,
    3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40703, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40703, 3, 6, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40703, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40703, 3, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 40703, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40703, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 40703, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40703, 4, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 40703, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40703, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40703, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40703, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40703,
    6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40703, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40703, 6, 9, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40703, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40703, 6, 12, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 40703, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40703, 9, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 40703, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40703, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 40703, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40703, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 40703, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40703, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40703, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_40703_valid : ∀ k ∈ group7Mask40703, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (40703 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 24053. -/
noncomputable def v24053 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40703 group7_40703_valid 0 ⟨7, 40703, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24054. -/
noncomputable def v24054 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40703 group7_40703_valid 1 ⟨7, 40703, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24055. -/
noncomputable def v24055 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40703 group7_40703_valid 2 ⟨7, 40703, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24056. -/
noncomputable def v24056 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40703 group7_40703_valid 3 ⟨7, 40703, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24057. -/
noncomputable def v24057 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40703 group7_40703_valid 4 ⟨7, 40703, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24058. -/
noncomputable def v24058 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40703 group7_40703_valid 5 ⟨7, 40703, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24059. -/
noncomputable def v24059 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40703 group7_40703_valid 6 ⟨7, 40703, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24060. -/
noncomputable def v24060 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40703 group7_40703_valid 7 ⟨7, 40703, 0, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24061. -/
noncomputable def v24061 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40703 group7_40703_valid 8 ⟨7, 40703, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24062. -/
noncomputable def v24062 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40703 group7_40703_valid 9 ⟨7, 40703, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24063. -/
noncomputable def v24063 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40703 group7_40703_valid 10 ⟨7, 40703, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24064. -/
noncomputable def v24064 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40703 group7_40703_valid 11 ⟨7, 40703, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24065. -/
noncomputable def v24065 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40703 group7_40703_valid 12 ⟨7, 40703, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24066. -/
noncomputable def v24066 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40703 group7_40703_valid 13 ⟨7, 40703, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24067. -/
noncomputable def v24067 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40703 group7_40703_valid 14 ⟨7, 40703, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24068. -/
noncomputable def v24068 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40703 group7_40703_valid 15 ⟨7, 40703, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24069. -/
noncomputable def v24069 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40703 group7_40703_valid 16 ⟨7, 40703, 1, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24070. -/
noncomputable def v24070 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40703 group7_40703_valid 17 ⟨7, 40703, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24071. -/
noncomputable def v24071 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40703 group7_40703_valid 18 ⟨7, 40703, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24072. -/
noncomputable def v24072 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40703 group7_40703_valid 19 ⟨7, 40703, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24073. -/
noncomputable def v24073 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40703 group7_40703_valid 20 ⟨7, 40703, 3, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24074. -/
noncomputable def v24074 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40703 group7_40703_valid 21 ⟨7, 40703, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24075. -/
noncomputable def v24075 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40703 group7_40703_valid 22 ⟨7, 40703, 3, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24076. -/
noncomputable def v24076 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40703 group7_40703_valid 23 ⟨7, 40703, 3, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24077. -/
noncomputable def v24077 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40703 group7_40703_valid 24 ⟨7, 40703, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24078. -/
noncomputable def v24078 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40703 group7_40703_valid 25 ⟨7, 40703, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24079. -/
noncomputable def v24079 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40703 group7_40703_valid 26 ⟨7, 40703, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24080. -/
noncomputable def v24080 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40703 group7_40703_valid 27 ⟨7, 40703, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24081. -/
noncomputable def v24081 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40703 group7_40703_valid 28 ⟨7, 40703, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24082. -/
noncomputable def v24082 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40703 group7_40703_valid 29 ⟨7, 40703, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24083. -/
noncomputable def v24083 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40703 group7_40703_valid 30 ⟨7, 40703, 4, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24084. -/
noncomputable def v24084 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40703 group7_40703_valid 31 ⟨7, 40703, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24085. -/
noncomputable def v24085 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40703 group7_40703_valid 32 ⟨7, 40703, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24086. -/
noncomputable def v24086 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40703 group7_40703_valid 33 ⟨7, 40703, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24087. -/
noncomputable def v24087 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40703 group7_40703_valid 34 ⟨7, 40703, 6, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24088. -/
noncomputable def v24088 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40703 group7_40703_valid 35 ⟨7, 40703, 6, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24089. -/
noncomputable def v24089 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40703 group7_40703_valid 36 ⟨7, 40703, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24090. -/
noncomputable def v24090 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40703 group7_40703_valid 37 ⟨7, 40703, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24091. -/
noncomputable def v24091 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40703 group7_40703_valid 38 ⟨7, 40703, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24092. -/
noncomputable def v24092 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40703 group7_40703_valid 39 ⟨7, 40703, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24093. -/
noncomputable def v24093 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40703 group7_40703_valid 40 ⟨7, 40703, 9, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24094. -/
noncomputable def v24094 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40703 group7_40703_valid 41 ⟨7, 40703, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24095. -/
noncomputable def v24095 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40703 group7_40703_valid 42 ⟨7, 40703, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24096. -/
noncomputable def v24096 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40703 group7_40703_valid 43 ⟨7, 40703, 12, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24097. -/
noncomputable def v24097 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40703 group7_40703_valid 44 ⟨7, 40703, 12, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 40958. -/
noncomputable def group7Mask40958 : List PatternKey := [⟨7, 40958, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 40958, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40958, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40958, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40958, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40958,
    1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40958, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40958, 1, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40958, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40958, 4, 5, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 40958, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40958, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 40958, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40958, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 40958, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_40958_valid : ∀ k ∈ group7Mask40958, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (40958 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 24098. -/
noncomputable def v24098 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40958 group7_40958_valid 0 ⟨7, 40958, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24099. -/
noncomputable def v24099 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40958 group7_40958_valid 1 ⟨7, 40958, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24100. -/
noncomputable def v24100 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40958 group7_40958_valid 2 ⟨7, 40958, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24101. -/
noncomputable def v24101 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40958 group7_40958_valid 3 ⟨7, 40958, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24102. -/
noncomputable def v24102 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40958 group7_40958_valid 4 ⟨7, 40958, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24103. -/
noncomputable def v24103 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40958 group7_40958_valid 5 ⟨7, 40958, 1, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24104. -/
noncomputable def v24104 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40958 group7_40958_valid 6 ⟨7, 40958, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24105. -/
noncomputable def v24105 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40958 group7_40958_valid 7 ⟨7, 40958, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24106. -/
noncomputable def v24106 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40958 group7_40958_valid 8 ⟨7, 40958, 4, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24107. -/
noncomputable def v24107 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40958 group7_40958_valid 9 ⟨7, 40958, 4, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24108. -/
noncomputable def v24108 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40958 group7_40958_valid 10 ⟨7, 40958, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24109. -/
noncomputable def v24109 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40958 group7_40958_valid 11 ⟨7, 40958, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24110. -/
noncomputable def v24110 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40958 group7_40958_valid 12 ⟨7, 40958, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24111. -/
noncomputable def v24111 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40958 group7_40958_valid 13 ⟨7, 40958, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24112. -/
noncomputable def v24112 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40958 group7_40958_valid 14 ⟨7, 40958, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 40959. -/
noncomputable def group7Mask40959 : List PatternKey := [⟨7, 40959, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 40959, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40959, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40959, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40959, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40959,
    1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40959, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40959, 1, 6, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40959, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40959, 1, 9, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 40959, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40959, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 40959, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40959, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 40959, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40959, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40959, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40959, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40959, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_40959_valid : ∀ k ∈ group7Mask40959, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (40959 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 24113. -/
noncomputable def v24113 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40959 group7_40959_valid 0 ⟨7, 40959, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24114. -/
noncomputable def v24114 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40959 group7_40959_valid 1 ⟨7, 40959, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24115. -/
noncomputable def v24115 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40959 group7_40959_valid 2 ⟨7, 40959, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24116. -/
noncomputable def v24116 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40959 group7_40959_valid 3 ⟨7, 40959, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24117. -/
noncomputable def v24117 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40959 group7_40959_valid 4 ⟨7, 40959, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24118. -/
noncomputable def v24118 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40959 group7_40959_valid 5 ⟨7, 40959, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24119. -/
noncomputable def v24119 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40959 group7_40959_valid 6 ⟨7, 40959, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24120. -/
noncomputable def v24120 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40959 group7_40959_valid 7 ⟨7, 40959, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24121. -/
noncomputable def v24121 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40959 group7_40959_valid 8 ⟨7, 40959, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24122. -/
noncomputable def v24122 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40959 group7_40959_valid 9 ⟨7, 40959, 1, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24123. -/
noncomputable def v24123 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40959 group7_40959_valid 10 ⟨7, 40959, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24124. -/
noncomputable def v24124 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40959 group7_40959_valid 11 ⟨7, 40959, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24125. -/
noncomputable def v24125 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40959 group7_40959_valid 12 ⟨7, 40959, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24126. -/
noncomputable def v24126 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40959 group7_40959_valid 13 ⟨7, 40959, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24127. -/
noncomputable def v24127 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40959 group7_40959_valid 14 ⟨7, 40959, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24128. -/
noncomputable def v24128 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40959 group7_40959_valid 15 ⟨7, 40959, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24129. -/
noncomputable def v24129 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40959 group7_40959_valid 16 ⟨7, 40959, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24130. -/
noncomputable def v24130 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40959 group7_40959_valid 17 ⟨7, 40959, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24131. -/
noncomputable def v24131 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40959 group7_40959_valid 18 ⟨7, 40959, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 41953. -/
noncomputable def group7Mask41953 : List PatternKey := [⟨7, 41953, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 41953, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41953, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    41953, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41953, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41953,
    5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41953, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41953, 6, 6,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41953, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41953, 6, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 41953, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41953, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 41953, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41953, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩]
theorem group7_41953_valid : ∀ k ∈ group7Mask41953, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (41953 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 24132. -/
noncomputable def v24132 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41953 group7_41953_valid 0 ⟨7, 41953, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24133. -/
noncomputable def v24133 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41953 group7_41953_valid 1 ⟨7, 41953, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24134. -/
noncomputable def v24134 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41953 group7_41953_valid 2 ⟨7, 41953, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24135. -/
noncomputable def v24135 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41953 group7_41953_valid 3 ⟨7, 41953, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24136. -/
noncomputable def v24136 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41953 group7_41953_valid 4 ⟨7, 41953, 5, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24137. -/
noncomputable def v24137 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41953 group7_41953_valid 5 ⟨7, 41953, 5, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24138. -/
noncomputable def v24138 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41953 group7_41953_valid 6 ⟨7, 41953, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24139. -/
noncomputable def v24139 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41953 group7_41953_valid 7 ⟨7, 41953, 6, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24140. -/
noncomputable def v24140 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41953 group7_41953_valid 8 ⟨7, 41953, 6, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24141. -/
noncomputable def v24141 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41953 group7_41953_valid 9 ⟨7, 41953, 6, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24142. -/
noncomputable def v24142 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41953 group7_41953_valid 10 ⟨7, 41953, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24143. -/
noncomputable def v24143 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41953 group7_41953_valid 11 ⟨7, 41953, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24144. -/
noncomputable def v24144 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41953 group7_41953_valid 12 ⟨7, 41953, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24145. -/
noncomputable def v24145 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41953 group7_41953_valid 13 ⟨7, 41953, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 41954. -/
noncomputable def group7Mask41954 : List PatternKey := [⟨7, 41954, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 41954, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41954, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    41954, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41954, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41954,
    1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41954, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41954, 5, 5,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41954, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41954, 5, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 41954, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41954, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 41954, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41954, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 41954, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41954, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    41954, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41954, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41954,
    7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41954, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41954, 7, 9, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41954, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41954, 7, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 41954, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41954, 9, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 41954, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41954, 13, 13, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 41954, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41954, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_41954_valid : ∀ k ∈ group7Mask41954, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (41954 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 24146. -/
noncomputable def v24146 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41954 group7_41954_valid 0 ⟨7, 41954, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24147. -/
noncomputable def v24147 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41954 group7_41954_valid 1 ⟨7, 41954, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24148. -/
noncomputable def v24148 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41954 group7_41954_valid 2 ⟨7, 41954, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24149. -/
noncomputable def v24149 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41954 group7_41954_valid 3 ⟨7, 41954, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24150. -/
noncomputable def v24150 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41954 group7_41954_valid 4 ⟨7, 41954, 1, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24151. -/
noncomputable def v24151 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41954 group7_41954_valid 5 ⟨7, 41954, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24152. -/
noncomputable def v24152 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41954 group7_41954_valid 6 ⟨7, 41954, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24153. -/
noncomputable def v24153 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41954 group7_41954_valid 7 ⟨7, 41954, 5, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24154. -/
noncomputable def v24154 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41954 group7_41954_valid 8 ⟨7, 41954, 5, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24155. -/
noncomputable def v24155 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41954 group7_41954_valid 9 ⟨7, 41954, 5, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24156. -/
noncomputable def v24156 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41954 group7_41954_valid 10 ⟨7, 41954, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24157. -/
noncomputable def v24157 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41954 group7_41954_valid 11 ⟨7, 41954, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24158. -/
noncomputable def v24158 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41954 group7_41954_valid 12 ⟨7, 41954, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24159. -/
noncomputable def v24159 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41954 group7_41954_valid 13 ⟨7, 41954, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24160. -/
noncomputable def v24160 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41954 group7_41954_valid 14 ⟨7, 41954, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24161. -/
noncomputable def v24161 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41954 group7_41954_valid 15 ⟨7, 41954, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24162. -/
noncomputable def v24162 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41954 group7_41954_valid 16 ⟨7, 41954, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24163. -/
noncomputable def v24163 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41954 group7_41954_valid 17 ⟨7, 41954, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24164. -/
noncomputable def v24164 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41954 group7_41954_valid 18 ⟨7, 41954, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24165. -/
noncomputable def v24165 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41954 group7_41954_valid 19 ⟨7, 41954, 7, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24166. -/
noncomputable def v24166 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41954 group7_41954_valid 20 ⟨7, 41954, 7, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24167. -/
noncomputable def v24167 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41954 group7_41954_valid 21 ⟨7, 41954, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24168. -/
noncomputable def v24168 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41954 group7_41954_valid 22 ⟨7, 41954, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24169. -/
noncomputable def v24169 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41954 group7_41954_valid 23 ⟨7, 41954, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24170. -/
noncomputable def v24170 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41954 group7_41954_valid 24 ⟨7, 41954, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24171. -/
noncomputable def v24171 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41954 group7_41954_valid 25 ⟨7, 41954, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24172. -/
noncomputable def v24172 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41954 group7_41954_valid 26 ⟨7, 41954, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24173. -/
noncomputable def v24173 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41954 group7_41954_valid 27 ⟨7, 41954, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24174. -/
noncomputable def v24174 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41954 group7_41954_valid 28 ⟨7, 41954, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 41955. -/
noncomputable def group7Mask41955 : List PatternKey := [⟨7, 41955, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 41955, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41955, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    41955, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41955, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41955,
    0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41955, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41955, 0, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41955, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41955, 1, 5, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 41955, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41955, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 41955, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41955, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 41955, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41955, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    41955, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41955, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41955,
    5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41955, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41955, 5, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41955, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41955, 6, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 41955, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41955, 6, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 41955, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41955, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 41955, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41955, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    41955, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41955, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41955,
    9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41955, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41955, 9, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41955, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41955, 13, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 41955, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_41955_valid : ∀ k ∈ group7Mask41955, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (41955 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 24175. -/
noncomputable def v24175 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41955 group7_41955_valid 0 ⟨7, 41955, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24176. -/
noncomputable def v24176 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41955 group7_41955_valid 1 ⟨7, 41955, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24177. -/
noncomputable def v24177 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41955 group7_41955_valid 2 ⟨7, 41955, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24178. -/
noncomputable def v24178 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41955 group7_41955_valid 3 ⟨7, 41955, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24179. -/
noncomputable def v24179 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41955 group7_41955_valid 4 ⟨7, 41955, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24180. -/
noncomputable def v24180 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41955 group7_41955_valid 5 ⟨7, 41955, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24181. -/
noncomputable def v24181 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41955 group7_41955_valid 6 ⟨7, 41955, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24182. -/
noncomputable def v24182 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41955 group7_41955_valid 7 ⟨7, 41955, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24183. -/
noncomputable def v24183 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41955 group7_41955_valid 8 ⟨7, 41955, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24184. -/
noncomputable def v24184 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41955 group7_41955_valid 9 ⟨7, 41955, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24185. -/
noncomputable def v24185 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41955 group7_41955_valid 10 ⟨7, 41955, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24186. -/
noncomputable def v24186 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41955 group7_41955_valid 11 ⟨7, 41955, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24187. -/
noncomputable def v24187 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41955 group7_41955_valid 12 ⟨7, 41955, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24188. -/
noncomputable def v24188 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41955 group7_41955_valid 13 ⟨7, 41955, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24189. -/
noncomputable def v24189 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41955 group7_41955_valid 14 ⟨7, 41955, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24190. -/
noncomputable def v24190 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41955 group7_41955_valid 15 ⟨7, 41955, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24191. -/
noncomputable def v24191 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41955 group7_41955_valid 16 ⟨7, 41955, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24192. -/
noncomputable def v24192 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41955 group7_41955_valid 17 ⟨7, 41955, 5, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24193. -/
noncomputable def v24193 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41955 group7_41955_valid 18 ⟨7, 41955, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24194. -/
noncomputable def v24194 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41955 group7_41955_valid 19 ⟨7, 41955, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24195. -/
noncomputable def v24195 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41955 group7_41955_valid 20 ⟨7, 41955, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24196. -/
noncomputable def v24196 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41955 group7_41955_valid 21 ⟨7, 41955, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24197. -/
noncomputable def v24197 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41955 group7_41955_valid 22 ⟨7, 41955, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24198. -/
noncomputable def v24198 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41955 group7_41955_valid 23 ⟨7, 41955, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24199. -/
noncomputable def v24199 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41955 group7_41955_valid 24 ⟨7, 41955, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24200. -/
noncomputable def v24200 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41955 group7_41955_valid 25 ⟨7, 41955, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24201. -/
noncomputable def v24201 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41955 group7_41955_valid 26 ⟨7, 41955, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24202. -/
noncomputable def v24202 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41955 group7_41955_valid 27 ⟨7, 41955, 7, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24203. -/
noncomputable def v24203 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41955 group7_41955_valid 28 ⟨7, 41955, 7, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24204. -/
noncomputable def v24204 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41955 group7_41955_valid 29 ⟨7, 41955, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24205. -/
noncomputable def v24205 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41955 group7_41955_valid 30 ⟨7, 41955, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24206. -/
noncomputable def v24206 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41955 group7_41955_valid 31 ⟨7, 41955, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24207. -/
noncomputable def v24207 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41955 group7_41955_valid 32 ⟨7, 41955, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24208. -/
noncomputable def v24208 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41955 group7_41955_valid 33 ⟨7, 41955, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24209. -/
noncomputable def v24209 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41955 group7_41955_valid 34 ⟨7, 41955, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24210. -/
noncomputable def v24210 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41955 group7_41955_valid 35 ⟨7, 41955, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24211. -/
noncomputable def v24211 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41955 group7_41955_valid 36 ⟨7, 41955, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 41958. -/
noncomputable def group7Mask41958 : List PatternKey := [⟨7, 41958, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 41958, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41958, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    41958, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41958, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41958,
    1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41958, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41958, 1, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41958, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41958, 5, 5, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 41958, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41958, 5, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 41958, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41958, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 41958, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41958, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    41958, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41958, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41958,
    6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41958, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41958, 8, 9,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41958, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41958, 8, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 41958, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41958, 13, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩]
theorem group7_41958_valid : ∀ k ∈ group7Mask41958, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (41958 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 24212. -/
noncomputable def v24212 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41958 group7_41958_valid 0 ⟨7, 41958, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24213. -/
noncomputable def v24213 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41958 group7_41958_valid 1 ⟨7, 41958, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24214. -/
noncomputable def v24214 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41958 group7_41958_valid 2 ⟨7, 41958, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24215. -/
noncomputable def v24215 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41958 group7_41958_valid 3 ⟨7, 41958, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24216. -/
noncomputable def v24216 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41958 group7_41958_valid 4 ⟨7, 41958, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24217. -/
noncomputable def v24217 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41958 group7_41958_valid 5 ⟨7, 41958, 1, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24218. -/
noncomputable def v24218 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41958 group7_41958_valid 6 ⟨7, 41958, 1, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24219. -/
noncomputable def v24219 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41958 group7_41958_valid 7 ⟨7, 41958, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24220. -/
noncomputable def v24220 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41958 group7_41958_valid 8 ⟨7, 41958, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24221. -/
noncomputable def v24221 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41958 group7_41958_valid 9 ⟨7, 41958, 5, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24222. -/
noncomputable def v24222 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41958 group7_41958_valid 10 ⟨7, 41958, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24223. -/
noncomputable def v24223 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41958 group7_41958_valid 11 ⟨7, 41958, 5, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24224. -/
noncomputable def v24224 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41958 group7_41958_valid 12 ⟨7, 41958, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24225. -/
noncomputable def v24225 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41958 group7_41958_valid 13 ⟨7, 41958, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24226. -/
noncomputable def v24226 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41958 group7_41958_valid 14 ⟨7, 41958, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24227. -/
noncomputable def v24227 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41958 group7_41958_valid 15 ⟨7, 41958, 6, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24228. -/
noncomputable def v24228 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41958 group7_41958_valid 16 ⟨7, 41958, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24229. -/
noncomputable def v24229 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41958 group7_41958_valid 17 ⟨7, 41958, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24230. -/
noncomputable def v24230 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41958 group7_41958_valid 18 ⟨7, 41958, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24231. -/
noncomputable def v24231 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41958 group7_41958_valid 19 ⟨7, 41958, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24232. -/
noncomputable def v24232 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41958 group7_41958_valid 20 ⟨7, 41958, 8, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24233. -/
noncomputable def v24233 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41958 group7_41958_valid 21 ⟨7, 41958, 8, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24234. -/
noncomputable def v24234 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41958 group7_41958_valid 22 ⟨7, 41958, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24235. -/
noncomputable def v24235 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41958 group7_41958_valid 23 ⟨7, 41958, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24236. -/
noncomputable def v24236 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41958 group7_41958_valid 24 ⟨7, 41958, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 41959. -/
noncomputable def group7Mask41959 : List PatternKey := [⟨7, 41959, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 41959, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41959, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    41959, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41959, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41959,
    0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41959, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41959, 1, 2,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41959, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41959, 1, 6, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 41959, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41959, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 41959, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41959, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 41959, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41959, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    41959, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41959, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41959,
    5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41959, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41959, 6, 7,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41959, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41959, 6, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 41959, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41959, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 41959, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41959, 8, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 41959, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41959, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    41959, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41959, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_41959_valid : ∀ k ∈ group7Mask41959, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (41959 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 24237. -/
noncomputable def v24237 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41959 group7_41959_valid 0 ⟨7, 41959, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24238. -/
noncomputable def v24238 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41959 group7_41959_valid 1 ⟨7, 41959, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24239. -/
noncomputable def v24239 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41959 group7_41959_valid 2 ⟨7, 41959, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24240. -/
noncomputable def v24240 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41959 group7_41959_valid 3 ⟨7, 41959, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24241. -/
noncomputable def v24241 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41959 group7_41959_valid 4 ⟨7, 41959, 0, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24242. -/
noncomputable def v24242 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41959 group7_41959_valid 5 ⟨7, 41959, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24243. -/
noncomputable def v24243 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41959 group7_41959_valid 6 ⟨7, 41959, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24244. -/
noncomputable def v24244 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41959 group7_41959_valid 7 ⟨7, 41959, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24245. -/
noncomputable def v24245 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41959 group7_41959_valid 8 ⟨7, 41959, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24246. -/
noncomputable def v24246 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41959 group7_41959_valid 9 ⟨7, 41959, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24247. -/
noncomputable def v24247 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41959 group7_41959_valid 10 ⟨7, 41959, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24248. -/
noncomputable def v24248 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41959 group7_41959_valid 11 ⟨7, 41959, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24249. -/
noncomputable def v24249 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41959 group7_41959_valid 12 ⟨7, 41959, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24250. -/
noncomputable def v24250 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41959 group7_41959_valid 13 ⟨7, 41959, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24251. -/
noncomputable def v24251 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41959 group7_41959_valid 14 ⟨7, 41959, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24252. -/
noncomputable def v24252 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41959 group7_41959_valid 15 ⟨7, 41959, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24253. -/
noncomputable def v24253 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41959 group7_41959_valid 16 ⟨7, 41959, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24254. -/
noncomputable def v24254 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41959 group7_41959_valid 17 ⟨7, 41959, 5, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24255. -/
noncomputable def v24255 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41959 group7_41959_valid 18 ⟨7, 41959, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24256. -/
noncomputable def v24256 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41959 group7_41959_valid 19 ⟨7, 41959, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24257. -/
noncomputable def v24257 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41959 group7_41959_valid 20 ⟨7, 41959, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24258. -/
noncomputable def v24258 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41959 group7_41959_valid 21 ⟨7, 41959, 6, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24259. -/
noncomputable def v24259 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41959 group7_41959_valid 22 ⟨7, 41959, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24260. -/
noncomputable def v24260 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41959 group7_41959_valid 23 ⟨7, 41959, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24261. -/
noncomputable def v24261 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41959 group7_41959_valid 24 ⟨7, 41959, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24262. -/
noncomputable def v24262 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41959 group7_41959_valid 25 ⟨7, 41959, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24263. -/
noncomputable def v24263 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41959 group7_41959_valid 26 ⟨7, 41959, 8, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24264. -/
noncomputable def v24264 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41959 group7_41959_valid 27 ⟨7, 41959, 8, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24265. -/
noncomputable def v24265 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41959 group7_41959_valid 28 ⟨7, 41959, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24266. -/
noncomputable def v24266 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41959 group7_41959_valid 29 ⟨7, 41959, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24267. -/
noncomputable def v24267 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41959 group7_41959_valid 30 ⟨7, 41959, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 41964. -/
noncomputable def group7Mask41964 : List PatternKey := [⟨7, 41964, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 41964, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41964, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    41964, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41964, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41964,
    2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41964, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41964, 2, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41964, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41964, 5, 6, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 41964, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41964, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 41964, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41964, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 41964, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41964, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    41964, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41964, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41964,
    7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41964, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41964, 7, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41964, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41964, 13, 13, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 41964, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41964, 15, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩]
theorem group7_41964_valid : ∀ k ∈ group7Mask41964, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (41964 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 24268. -/
noncomputable def v24268 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41964 group7_41964_valid 0 ⟨7, 41964, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24269. -/
noncomputable def v24269 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41964 group7_41964_valid 1 ⟨7, 41964, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24270. -/
noncomputable def v24270 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41964 group7_41964_valid 2 ⟨7, 41964, 2, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24271. -/
noncomputable def v24271 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41964 group7_41964_valid 3 ⟨7, 41964, 2, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24272. -/
noncomputable def v24272 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41964 group7_41964_valid 4 ⟨7, 41964, 2, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24273. -/
noncomputable def v24273 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41964 group7_41964_valid 5 ⟨7, 41964, 2, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24274. -/
noncomputable def v24274 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41964 group7_41964_valid 6 ⟨7, 41964, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24275. -/
noncomputable def v24275 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41964 group7_41964_valid 7 ⟨7, 41964, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24276. -/
noncomputable def v24276 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41964 group7_41964_valid 8 ⟨7, 41964, 5, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24277. -/
noncomputable def v24277 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41964 group7_41964_valid 9 ⟨7, 41964, 5, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24278. -/
noncomputable def v24278 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41964 group7_41964_valid 10 ⟨7, 41964, 5, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24279. -/
noncomputable def v24279 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41964 group7_41964_valid 11 ⟨7, 41964, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24280. -/
noncomputable def v24280 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41964 group7_41964_valid 12 ⟨7, 41964, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24281. -/
noncomputable def v24281 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41964 group7_41964_valid 13 ⟨7, 41964, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24282. -/
noncomputable def v24282 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41964 group7_41964_valid 14 ⟨7, 41964, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24283. -/
noncomputable def v24283 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41964 group7_41964_valid 15 ⟨7, 41964, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24284. -/
noncomputable def v24284 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41964 group7_41964_valid 16 ⟨7, 41964, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24285. -/
noncomputable def v24285 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41964 group7_41964_valid 17 ⟨7, 41964, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24286. -/
noncomputable def v24286 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41964 group7_41964_valid 18 ⟨7, 41964, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24287. -/
noncomputable def v24287 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41964 group7_41964_valid 19 ⟨7, 41964, 7, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24288. -/
noncomputable def v24288 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41964 group7_41964_valid 20 ⟨7, 41964, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24289. -/
noncomputable def v24289 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41964 group7_41964_valid 21 ⟨7, 41964, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24290. -/
noncomputable def v24290 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41964 group7_41964_valid 22 ⟨7, 41964, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24291. -/
noncomputable def v24291 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41964 group7_41964_valid 23 ⟨7, 41964, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24292. -/
noncomputable def v24292 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41964 group7_41964_valid 24 ⟨7, 41964, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 41965. -/
noncomputable def group7Mask41965 : List PatternKey := [⟨7, 41965, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 41965, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41965, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    41965, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41965, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41965,
    0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41965, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41965, 2, 2,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41965, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41965, 2, 5, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 41965, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41965, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 41965, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41965, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 41965, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41965, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    41965, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41965, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41965,
    5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41965, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41965, 6, 6,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41965, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41965, 6, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 41965, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41965, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 41965, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41965, 7, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 41965, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41965, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    41965, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41965, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    41965, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_41965_valid : ∀ k ∈ group7Mask41965, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (41965 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 24293. -/
noncomputable def v24293 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41965 group7_41965_valid 0 ⟨7, 41965, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24294. -/
noncomputable def v24294 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41965 group7_41965_valid 1 ⟨7, 41965, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24295. -/
noncomputable def v24295 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41965 group7_41965_valid 2 ⟨7, 41965, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24296. -/
noncomputable def v24296 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41965 group7_41965_valid 3 ⟨7, 41965, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24297. -/
noncomputable def v24297 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41965 group7_41965_valid 4 ⟨7, 41965, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24298. -/
noncomputable def v24298 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41965 group7_41965_valid 5 ⟨7, 41965, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24299. -/
noncomputable def v24299 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41965 group7_41965_valid 6 ⟨7, 41965, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24300. -/
noncomputable def v24300 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41965 group7_41965_valid 7 ⟨7, 41965, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24301. -/
noncomputable def v24301 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41965 group7_41965_valid 8 ⟨7, 41965, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24302. -/
noncomputable def v24302 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41965 group7_41965_valid 9 ⟨7, 41965, 2, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24303. -/
noncomputable def v24303 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41965 group7_41965_valid 10 ⟨7, 41965, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24304. -/
noncomputable def v24304 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41965 group7_41965_valid 11 ⟨7, 41965, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24305. -/
noncomputable def v24305 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41965 group7_41965_valid 12 ⟨7, 41965, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24306. -/
noncomputable def v24306 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41965 group7_41965_valid 13 ⟨7, 41965, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24307. -/
noncomputable def v24307 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41965 group7_41965_valid 14 ⟨7, 41965, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24308. -/
noncomputable def v24308 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41965 group7_41965_valid 15 ⟨7, 41965, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24309. -/
noncomputable def v24309 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41965 group7_41965_valid 16 ⟨7, 41965, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24310. -/
noncomputable def v24310 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41965 group7_41965_valid 17 ⟨7, 41965, 5, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24311. -/
noncomputable def v24311 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41965 group7_41965_valid 18 ⟨7, 41965, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24312. -/
noncomputable def v24312 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41965 group7_41965_valid 19 ⟨7, 41965, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24313. -/
noncomputable def v24313 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41965 group7_41965_valid 20 ⟨7, 41965, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24314. -/
noncomputable def v24314 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41965 group7_41965_valid 21 ⟨7, 41965, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24315. -/
noncomputable def v24315 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41965 group7_41965_valid 22 ⟨7, 41965, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24316. -/
noncomputable def v24316 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41965 group7_41965_valid 23 ⟨7, 41965, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24317. -/
noncomputable def v24317 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41965 group7_41965_valid 24 ⟨7, 41965, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24318. -/
noncomputable def v24318 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41965 group7_41965_valid 25 ⟨7, 41965, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24319. -/
noncomputable def v24319 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41965 group7_41965_valid 26 ⟨7, 41965, 7, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24320. -/
noncomputable def v24320 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41965 group7_41965_valid 27 ⟨7, 41965, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24321. -/
noncomputable def v24321 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41965 group7_41965_valid 28 ⟨7, 41965, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24322. -/
noncomputable def v24322 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41965 group7_41965_valid 29 ⟨7, 41965, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24323. -/
noncomputable def v24323 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41965 group7_41965_valid 30 ⟨7, 41965, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24324. -/
noncomputable def v24324 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41965 group7_41965_valid 31 ⟨7, 41965, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 41966. -/
noncomputable def group7Mask41966 : List PatternKey := [⟨7, 41966, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 41966, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41966, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    41966, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41966, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41966,
    1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41966, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41966, 1, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41966, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41966, 2, 3, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 41966, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41966, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 41966, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41966, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 41966, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41966, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    41966, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41966, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41966,
    5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41966, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41966, 5, 9, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41966, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41966, 5, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 41966, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41966, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 41966, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41966, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 41966, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41966, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    41966, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41966, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41966,
    7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41966, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41966, 9, 9,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41966, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41966, 9, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 41966, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41966, 13, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 41966, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_41966_valid : ∀ k ∈ group7Mask41966, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (41966 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 24325. -/
noncomputable def v24325 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41966 group7_41966_valid 0 ⟨7, 41966, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24326. -/
noncomputable def v24326 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41966 group7_41966_valid 1 ⟨7, 41966, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24327. -/
noncomputable def v24327 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41966 group7_41966_valid 2 ⟨7, 41966, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24328. -/
noncomputable def v24328 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41966 group7_41966_valid 3 ⟨7, 41966, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24329. -/
noncomputable def v24329 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41966 group7_41966_valid 4 ⟨7, 41966, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24330. -/
noncomputable def v24330 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41966 group7_41966_valid 5 ⟨7, 41966, 1, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24331. -/
noncomputable def v24331 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41966 group7_41966_valid 6 ⟨7, 41966, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24332. -/
noncomputable def v24332 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41966 group7_41966_valid 7 ⟨7, 41966, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24333. -/
noncomputable def v24333 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41966 group7_41966_valid 8 ⟨7, 41966, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24334. -/
noncomputable def v24334 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41966 group7_41966_valid 9 ⟨7, 41966, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24335. -/
noncomputable def v24335 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41966 group7_41966_valid 10 ⟨7, 41966, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24336. -/
noncomputable def v24336 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41966 group7_41966_valid 11 ⟨7, 41966, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24337. -/
noncomputable def v24337 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41966 group7_41966_valid 12 ⟨7, 41966, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24338. -/
noncomputable def v24338 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41966 group7_41966_valid 13 ⟨7, 41966, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24339. -/
noncomputable def v24339 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41966 group7_41966_valid 14 ⟨7, 41966, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24340. -/
noncomputable def v24340 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41966 group7_41966_valid 15 ⟨7, 41966, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24341. -/
noncomputable def v24341 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41966 group7_41966_valid 16 ⟨7, 41966, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24342. -/
noncomputable def v24342 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41966 group7_41966_valid 17 ⟨7, 41966, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24343. -/
noncomputable def v24343 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41966 group7_41966_valid 18 ⟨7, 41966, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24344. -/
noncomputable def v24344 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41966 group7_41966_valid 19 ⟨7, 41966, 5, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24345. -/
noncomputable def v24345 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41966 group7_41966_valid 20 ⟨7, 41966, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24346. -/
noncomputable def v24346 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41966 group7_41966_valid 21 ⟨7, 41966, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24347. -/
noncomputable def v24347 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41966 group7_41966_valid 22 ⟨7, 41966, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24348. -/
noncomputable def v24348 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41966 group7_41966_valid 23 ⟨7, 41966, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24349. -/
noncomputable def v24349 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41966 group7_41966_valid 24 ⟨7, 41966, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24350. -/
noncomputable def v24350 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41966 group7_41966_valid 25 ⟨7, 41966, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24351. -/
noncomputable def v24351 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41966 group7_41966_valid 26 ⟨7, 41966, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24352. -/
noncomputable def v24352 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41966 group7_41966_valid 27 ⟨7, 41966, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24353. -/
noncomputable def v24353 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41966 group7_41966_valid 28 ⟨7, 41966, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24354. -/
noncomputable def v24354 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41966 group7_41966_valid 29 ⟨7, 41966, 7, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24355. -/
noncomputable def v24355 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41966 group7_41966_valid 30 ⟨7, 41966, 7, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24356. -/
noncomputable def v24356 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41966 group7_41966_valid 31 ⟨7, 41966, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24357. -/
noncomputable def v24357 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41966 group7_41966_valid 32 ⟨7, 41966, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24358. -/
noncomputable def v24358 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41966 group7_41966_valid 33 ⟨7, 41966, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24359. -/
noncomputable def v24359 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41966 group7_41966_valid 34 ⟨7, 41966, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24360. -/
noncomputable def v24360 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41966 group7_41966_valid 35 ⟨7, 41966, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24361. -/
noncomputable def v24361 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41966 group7_41966_valid 36 ⟨7, 41966, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24362. -/
noncomputable def v24362 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41966 group7_41966_valid 37 ⟨7, 41966, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24363. -/
noncomputable def v24363 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41966 group7_41966_valid 38 ⟨7, 41966, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 41967. -/
noncomputable def group7Mask41967 : List PatternKey := [⟨7, 41967, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 41967, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41967, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    41967, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41967, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41967,
    0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41967, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41967, 0, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41967, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41967, 1, 1, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 41967, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41967, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 41967, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41967, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 41967, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41967, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    41967, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41967, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41967,
    2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41967, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41967, 2, 6, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41967, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41967, 2, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 41967, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41967, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 41967, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41967, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 41967, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41967, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    41967, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41967, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41967,
    5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41967, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41967, 6, 7,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41967, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41967, 6, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 41967, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41967, 7, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 41967, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41967, 7, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 41967, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41967, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    41967, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41967, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41967,
    9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41967, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41967, 13,
    15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41967, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_41967_valid : ∀ k ∈ group7Mask41967, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (41967 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 24364. -/
noncomputable def v24364 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41967 group7_41967_valid 0 ⟨7, 41967, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24365. -/
noncomputable def v24365 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41967 group7_41967_valid 1 ⟨7, 41967, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24366. -/
noncomputable def v24366 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41967 group7_41967_valid 2 ⟨7, 41967, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24367. -/
noncomputable def v24367 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41967 group7_41967_valid 3 ⟨7, 41967, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24368. -/
noncomputable def v24368 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41967 group7_41967_valid 4 ⟨7, 41967, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24369. -/
noncomputable def v24369 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41967 group7_41967_valid 5 ⟨7, 41967, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24370. -/
noncomputable def v24370 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41967 group7_41967_valid 6 ⟨7, 41967, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24371. -/
noncomputable def v24371 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41967 group7_41967_valid 7 ⟨7, 41967, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24372. -/
noncomputable def v24372 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41967 group7_41967_valid 8 ⟨7, 41967, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24373. -/
noncomputable def v24373 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41967 group7_41967_valid 9 ⟨7, 41967, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24374. -/
noncomputable def v24374 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41967 group7_41967_valid 10 ⟨7, 41967, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24375. -/
noncomputable def v24375 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41967 group7_41967_valid 11 ⟨7, 41967, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24376. -/
noncomputable def v24376 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41967 group7_41967_valid 12 ⟨7, 41967, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24377. -/
noncomputable def v24377 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41967 group7_41967_valid 13 ⟨7, 41967, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24378. -/
noncomputable def v24378 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41967 group7_41967_valid 14 ⟨7, 41967, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24379. -/
noncomputable def v24379 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41967 group7_41967_valid 15 ⟨7, 41967, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24380. -/
noncomputable def v24380 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41967 group7_41967_valid 16 ⟨7, 41967, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24381. -/
noncomputable def v24381 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41967 group7_41967_valid 17 ⟨7, 41967, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24382. -/
noncomputable def v24382 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41967 group7_41967_valid 18 ⟨7, 41967, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24383. -/
noncomputable def v24383 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41967 group7_41967_valid 19 ⟨7, 41967, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24384. -/
noncomputable def v24384 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41967 group7_41967_valid 20 ⟨7, 41967, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24385. -/
noncomputable def v24385 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41967 group7_41967_valid 21 ⟨7, 41967, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24386. -/
noncomputable def v24386 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41967 group7_41967_valid 22 ⟨7, 41967, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24387. -/
noncomputable def v24387 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41967 group7_41967_valid 23 ⟨7, 41967, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24388. -/
noncomputable def v24388 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41967 group7_41967_valid 24 ⟨7, 41967, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24389. -/
noncomputable def v24389 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41967 group7_41967_valid 25 ⟨7, 41967, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24390. -/
noncomputable def v24390 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41967 group7_41967_valid 26 ⟨7, 41967, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24391. -/
noncomputable def v24391 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41967 group7_41967_valid 27 ⟨7, 41967, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24392. -/
noncomputable def v24392 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41967 group7_41967_valid 28 ⟨7, 41967, 5, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24393. -/
noncomputable def v24393 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41967 group7_41967_valid 29 ⟨7, 41967, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24394. -/
noncomputable def v24394 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41967 group7_41967_valid 30 ⟨7, 41967, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24395. -/
noncomputable def v24395 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41967 group7_41967_valid 31 ⟨7, 41967, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24396. -/
noncomputable def v24396 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41967 group7_41967_valid 32 ⟨7, 41967, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24397. -/
noncomputable def v24397 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41967 group7_41967_valid 33 ⟨7, 41967, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24398. -/
noncomputable def v24398 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41967 group7_41967_valid 34 ⟨7, 41967, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24399. -/
noncomputable def v24399 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41967 group7_41967_valid 35 ⟨7, 41967, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24400. -/
noncomputable def v24400 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41967 group7_41967_valid 36 ⟨7, 41967, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24401. -/
noncomputable def v24401 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41967 group7_41967_valid 37 ⟨7, 41967, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24402. -/
noncomputable def v24402 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41967 group7_41967_valid 38 ⟨7, 41967, 7, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24403. -/
noncomputable def v24403 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41967 group7_41967_valid 39 ⟨7, 41967, 7, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24404. -/
noncomputable def v24404 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41967 group7_41967_valid 40 ⟨7, 41967, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24405. -/
noncomputable def v24405 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41967 group7_41967_valid 41 ⟨7, 41967, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24406. -/
noncomputable def v24406 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41967 group7_41967_valid 42 ⟨7, 41967, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24407. -/
noncomputable def v24407 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41967 group7_41967_valid 43 ⟨7, 41967, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24408. -/
noncomputable def v24408 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41967 group7_41967_valid 44 ⟨7, 41967, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24409. -/
noncomputable def v24409 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41967 group7_41967_valid 45 ⟨7, 41967, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24410. -/
noncomputable def v24410 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41967 group7_41967_valid 46 ⟨7, 41967, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24411. -/
noncomputable def v24411 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41967 group7_41967_valid 47 ⟨7, 41967, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 41982. -/
noncomputable def group7Mask41982 : List PatternKey := [⟨7, 41982, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 41982, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41982, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    41982, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41982, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41982,
    1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41982, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41982, 1, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41982, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41982, 5, 5, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 41982, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41982, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 41982, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41982, 6, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 41982, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41982, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    41982, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41982, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    41982, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_41982_valid : ∀ k ∈ group7Mask41982, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (41982 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 24412. -/
noncomputable def v24412 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41982 group7_41982_valid 0 ⟨7, 41982, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24413. -/
noncomputable def v24413 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41982 group7_41982_valid 1 ⟨7, 41982, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24414. -/
noncomputable def v24414 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41982 group7_41982_valid 2 ⟨7, 41982, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24415. -/
noncomputable def v24415 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41982 group7_41982_valid 3 ⟨7, 41982, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24416. -/
noncomputable def v24416 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41982 group7_41982_valid 4 ⟨7, 41982, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24417. -/
noncomputable def v24417 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41982 group7_41982_valid 5 ⟨7, 41982, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24418. -/
noncomputable def v24418 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41982 group7_41982_valid 6 ⟨7, 41982, 1, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24419. -/
noncomputable def v24419 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41982 group7_41982_valid 7 ⟨7, 41982, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24420. -/
noncomputable def v24420 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41982 group7_41982_valid 8 ⟨7, 41982, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24421. -/
noncomputable def v24421 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41982 group7_41982_valid 9 ⟨7, 41982, 5, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24422. -/
noncomputable def v24422 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41982 group7_41982_valid 10 ⟨7, 41982, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24423. -/
noncomputable def v24423 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41982 group7_41982_valid 11 ⟨7, 41982, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24424. -/
noncomputable def v24424 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41982 group7_41982_valid 12 ⟨7, 41982, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24425. -/
noncomputable def v24425 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41982 group7_41982_valid 13 ⟨7, 41982, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24426. -/
noncomputable def v24426 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41982 group7_41982_valid 14 ⟨7, 41982, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24427. -/
noncomputable def v24427 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41982 group7_41982_valid 15 ⟨7, 41982, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24428. -/
noncomputable def v24428 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41982 group7_41982_valid 16 ⟨7, 41982, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24429. -/
noncomputable def v24429 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41982 group7_41982_valid 17 ⟨7, 41982, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24430. -/
noncomputable def v24430 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41982 group7_41982_valid 18 ⟨7, 41982, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 41983. -/
noncomputable def group7Mask41983 : List PatternKey := [⟨7, 41983, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 41983, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41983, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    41983, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41983, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41983,
    1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41983, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41983, 1, 4, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41983, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41983, 1, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 41983, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41983, 1, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 41983, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41983, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 41983, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41983, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    41983, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41983, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41983,
    6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41983, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41983, 6, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41983, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41983, 13, 13, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 41983, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_41983_valid : ∀ k ∈ group7Mask41983, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (41983 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 24431. -/
noncomputable def v24431 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41983 group7_41983_valid 0 ⟨7, 41983, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24432. -/
noncomputable def v24432 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41983 group7_41983_valid 1 ⟨7, 41983, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24433. -/
noncomputable def v24433 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41983 group7_41983_valid 2 ⟨7, 41983, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24434. -/
noncomputable def v24434 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41983 group7_41983_valid 3 ⟨7, 41983, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24435. -/
noncomputable def v24435 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41983 group7_41983_valid 4 ⟨7, 41983, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24436. -/
noncomputable def v24436 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41983 group7_41983_valid 5 ⟨7, 41983, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24437. -/
noncomputable def v24437 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41983 group7_41983_valid 6 ⟨7, 41983, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24438. -/
noncomputable def v24438 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41983 group7_41983_valid 7 ⟨7, 41983, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24439. -/
noncomputable def v24439 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41983 group7_41983_valid 8 ⟨7, 41983, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24440. -/
noncomputable def v24440 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41983 group7_41983_valid 9 ⟨7, 41983, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24441. -/
noncomputable def v24441 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41983 group7_41983_valid 10 ⟨7, 41983, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24442. -/
noncomputable def v24442 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41983 group7_41983_valid 11 ⟨7, 41983, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24443. -/
noncomputable def v24443 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41983 group7_41983_valid 12 ⟨7, 41983, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24444. -/
noncomputable def v24444 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41983 group7_41983_valid 13 ⟨7, 41983, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24445. -/
noncomputable def v24445 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41983 group7_41983_valid 14 ⟨7, 41983, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24446. -/
noncomputable def v24446 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41983 group7_41983_valid 15 ⟨7, 41983, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24447. -/
noncomputable def v24447 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41983 group7_41983_valid 16 ⟨7, 41983, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24448. -/
noncomputable def v24448 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41983 group7_41983_valid 17 ⟨7, 41983, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24449. -/
noncomputable def v24449 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41983 group7_41983_valid 18 ⟨7, 41983, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24450. -/
noncomputable def v24450 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41983 group7_41983_valid 19 ⟨7, 41983, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24451. -/
noncomputable def v24451 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41983 group7_41983_valid 20 ⟨7, 41983, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24452. -/
noncomputable def v24452 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41983 group7_41983_valid 21 ⟨7, 41983, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24453. -/
noncomputable def v24453 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41983 group7_41983_valid 22 ⟨7, 41983, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24454. -/
noncomputable def v24454 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask41983 group7_41983_valid 23 ⟨7, 41983, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 42047. -/
noncomputable def group7Mask42047 : List PatternKey := [⟨7, 42047, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 42047, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42047, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42047, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42047, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42047,
    10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42047, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_42047_valid : ∀ k ∈ group7Mask42047, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (42047 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 24455. -/
noncomputable def v24455 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42047 group7_42047_valid 0 ⟨7, 42047, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24456. -/
noncomputable def v24456 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42047 group7_42047_valid 1 ⟨7, 42047, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24457. -/
noncomputable def v24457 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42047 group7_42047_valid 2 ⟨7, 42047, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24458. -/
noncomputable def v24458 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42047 group7_42047_valid 3 ⟨7, 42047, 0, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24459. -/
noncomputable def v24459 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42047 group7_42047_valid 4 ⟨7, 42047, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24460. -/
noncomputable def v24460 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42047 group7_42047_valid 5 ⟨7, 42047, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24461. -/
noncomputable def v24461 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42047 group7_42047_valid 6 ⟨7, 42047, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 42100. -/
noncomputable def group7Mask42100 : List PatternKey := [⟨7, 42100, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 42100, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42100, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42100, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42100, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42100,
    4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42100, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42100, 4, 6, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42100, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42100, 4, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 42100, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42100, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 42100, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42100, 6, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 42100, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42100, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 42100, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42100, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_42100_valid : ∀ k ∈ group7Mask42100, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (42100 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 24462. -/
noncomputable def v24462 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42100 group7_42100_valid 0 ⟨7, 42100, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24463. -/
noncomputable def v24463 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42100 group7_42100_valid 1 ⟨7, 42100, 2, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24464. -/
noncomputable def v24464 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42100 group7_42100_valid 2 ⟨7, 42100, 2, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24465. -/
noncomputable def v24465 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42100 group7_42100_valid 3 ⟨7, 42100, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24466. -/
noncomputable def v24466 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42100 group7_42100_valid 4 ⟨7, 42100, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24467. -/
noncomputable def v24467 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42100 group7_42100_valid 5 ⟨7, 42100, 4, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24468. -/
noncomputable def v24468 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42100 group7_42100_valid 6 ⟨7, 42100, 4, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24469. -/
noncomputable def v24469 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42100 group7_42100_valid 7 ⟨7, 42100, 4, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24470. -/
noncomputable def v24470 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42100 group7_42100_valid 8 ⟨7, 42100, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24471. -/
noncomputable def v24471 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42100 group7_42100_valid 9 ⟨7, 42100, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24472. -/
noncomputable def v24472 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42100 group7_42100_valid 10 ⟨7, 42100, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24473. -/
noncomputable def v24473 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42100 group7_42100_valid 11 ⟨7, 42100, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24474. -/
noncomputable def v24474 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42100 group7_42100_valid 12 ⟨7, 42100, 6, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24475. -/
noncomputable def v24475 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42100 group7_42100_valid 13 ⟨7, 42100, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24476. -/
noncomputable def v24476 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42100 group7_42100_valid 14 ⟨7, 42100, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24477. -/
noncomputable def v24477 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42100 group7_42100_valid 15 ⟨7, 42100, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24478. -/
noncomputable def v24478 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42100 group7_42100_valid 16 ⟨7, 42100, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24479. -/
noncomputable def v24479 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42100 group7_42100_valid 17 ⟨7, 42100, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 42101. -/
noncomputable def group7Mask42101 : List PatternKey := [⟨7, 42101, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 42101, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42101, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42101, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42101, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42101,
    0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42101, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42101, 0, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42101, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42101, 2, 4, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 42101, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42101, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 42101, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42101, 2, 13, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 42101, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42101, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42101, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42101, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42101,
    4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42101, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42101, 4, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42101, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42101, 5, 6, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 42101, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42101, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 42101, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42101, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 42101, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42101, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 42101, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42101, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42101, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42101, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42101, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42101, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42101, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_42101_valid : ∀ k ∈ group7Mask42101, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (42101 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 24480. -/
noncomputable def v24480 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42101 group7_42101_valid 0 ⟨7, 42101, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24481. -/
noncomputable def v24481 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42101 group7_42101_valid 1 ⟨7, 42101, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24482. -/
noncomputable def v24482 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42101 group7_42101_valid 2 ⟨7, 42101, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24483. -/
noncomputable def v24483 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42101 group7_42101_valid 3 ⟨7, 42101, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24484. -/
noncomputable def v24484 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42101 group7_42101_valid 4 ⟨7, 42101, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24485. -/
noncomputable def v24485 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42101 group7_42101_valid 5 ⟨7, 42101, 0, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24486. -/
noncomputable def v24486 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42101 group7_42101_valid 6 ⟨7, 42101, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24487. -/
noncomputable def v24487 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42101 group7_42101_valid 7 ⟨7, 42101, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24488. -/
noncomputable def v24488 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42101 group7_42101_valid 8 ⟨7, 42101, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24489. -/
noncomputable def v24489 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42101 group7_42101_valid 9 ⟨7, 42101, 2, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24490. -/
noncomputable def v24490 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42101 group7_42101_valid 10 ⟨7, 42101, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24491. -/
noncomputable def v24491 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42101 group7_42101_valid 11 ⟨7, 42101, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24492. -/
noncomputable def v24492 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42101 group7_42101_valid 12 ⟨7, 42101, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24493. -/
noncomputable def v24493 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42101 group7_42101_valid 13 ⟨7, 42101, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24494. -/
noncomputable def v24494 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42101 group7_42101_valid 14 ⟨7, 42101, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24495. -/
noncomputable def v24495 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42101 group7_42101_valid 15 ⟨7, 42101, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24496. -/
noncomputable def v24496 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42101 group7_42101_valid 16 ⟨7, 42101, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24497. -/
noncomputable def v24497 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42101 group7_42101_valid 17 ⟨7, 42101, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24498. -/
noncomputable def v24498 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42101 group7_42101_valid 18 ⟨7, 42101, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24499. -/
noncomputable def v24499 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42101 group7_42101_valid 19 ⟨7, 42101, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24500. -/
noncomputable def v24500 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42101 group7_42101_valid 20 ⟨7, 42101, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24501. -/
noncomputable def v24501 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42101 group7_42101_valid 21 ⟨7, 42101, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24502. -/
noncomputable def v24502 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42101 group7_42101_valid 22 ⟨7, 42101, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24503. -/
noncomputable def v24503 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42101 group7_42101_valid 23 ⟨7, 42101, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24504. -/
noncomputable def v24504 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42101 group7_42101_valid 24 ⟨7, 42101, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24505. -/
noncomputable def v24505 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42101 group7_42101_valid 25 ⟨7, 42101, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24506. -/
noncomputable def v24506 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42101 group7_42101_valid 26 ⟨7, 42101, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24507. -/
noncomputable def v24507 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42101 group7_42101_valid 27 ⟨7, 42101, 6, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24508. -/
noncomputable def v24508 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42101 group7_42101_valid 28 ⟨7, 42101, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24509. -/
noncomputable def v24509 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42101 group7_42101_valid 29 ⟨7, 42101, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24510. -/
noncomputable def v24510 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42101 group7_42101_valid 30 ⟨7, 42101, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24511. -/
noncomputable def v24511 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42101 group7_42101_valid 31 ⟨7, 42101, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24512. -/
noncomputable def v24512 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42101 group7_42101_valid 32 ⟨7, 42101, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24513. -/
noncomputable def v24513 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42101 group7_42101_valid 33 ⟨7, 42101, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24514. -/
noncomputable def v24514 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42101 group7_42101_valid 34 ⟨7, 42101, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24515. -/
noncomputable def v24515 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42101 group7_42101_valid 35 ⟨7, 42101, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 42103. -/
noncomputable def group7Mask42103 : List PatternKey := [⟨7, 42103, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 42103, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42103, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42103, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42103, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42103,
    0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42103, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42103, 0, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42103, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42103, 2, 2, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 42103, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42103, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 42103, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42103, 2, 15, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 42103, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42103, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42103, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42103, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42103,
    4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42103, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42103, 6, 6,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42103, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42103, 6, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 42103, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42103, 10, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 42103, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42103, 15, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩]
theorem group7_42103_valid : ∀ k ∈ group7Mask42103, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (42103 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 24516. -/
noncomputable def v24516 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42103 group7_42103_valid 0 ⟨7, 42103, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24517. -/
noncomputable def v24517 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42103 group7_42103_valid 1 ⟨7, 42103, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24518. -/
noncomputable def v24518 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42103 group7_42103_valid 2 ⟨7, 42103, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24519. -/
noncomputable def v24519 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42103 group7_42103_valid 3 ⟨7, 42103, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24520. -/
noncomputable def v24520 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42103 group7_42103_valid 4 ⟨7, 42103, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24521. -/
noncomputable def v24521 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42103 group7_42103_valid 5 ⟨7, 42103, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24522. -/
noncomputable def v24522 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42103 group7_42103_valid 6 ⟨7, 42103, 0, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24523. -/
noncomputable def v24523 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42103 group7_42103_valid 7 ⟨7, 42103, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24524. -/
noncomputable def v24524 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42103 group7_42103_valid 8 ⟨7, 42103, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24525. -/
noncomputable def v24525 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42103 group7_42103_valid 9 ⟨7, 42103, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24526. -/
noncomputable def v24526 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42103 group7_42103_valid 10 ⟨7, 42103, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24527. -/
noncomputable def v24527 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42103 group7_42103_valid 11 ⟨7, 42103, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24528. -/
noncomputable def v24528 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42103 group7_42103_valid 12 ⟨7, 42103, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24529. -/
noncomputable def v24529 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42103 group7_42103_valid 13 ⟨7, 42103, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24530. -/
noncomputable def v24530 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42103 group7_42103_valid 14 ⟨7, 42103, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24531. -/
noncomputable def v24531 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42103 group7_42103_valid 15 ⟨7, 42103, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24532. -/
noncomputable def v24532 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42103 group7_42103_valid 16 ⟨7, 42103, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24533. -/
noncomputable def v24533 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42103 group7_42103_valid 17 ⟨7, 42103, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24534. -/
noncomputable def v24534 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42103 group7_42103_valid 18 ⟨7, 42103, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24535. -/
noncomputable def v24535 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42103 group7_42103_valid 19 ⟨7, 42103, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24536. -/
noncomputable def v24536 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42103 group7_42103_valid 20 ⟨7, 42103, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24537. -/
noncomputable def v24537 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42103 group7_42103_valid 21 ⟨7, 42103, 6, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24538. -/
noncomputable def v24538 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42103 group7_42103_valid 22 ⟨7, 42103, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24539. -/
noncomputable def v24539 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42103 group7_42103_valid 23 ⟨7, 42103, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24540. -/
noncomputable def v24540 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42103 group7_42103_valid 24 ⟨7, 42103, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24541. -/
noncomputable def v24541 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42103 group7_42103_valid 25 ⟨7, 42103, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24542. -/
noncomputable def v24542 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42103 group7_42103_valid 26 ⟨7, 42103, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 42108. -/
noncomputable def group7Mask42108 : List PatternKey := [⟨7, 42108, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 42108, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42108, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42108, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42108, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42108,
    2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42108, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42108, 4, 5,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42108, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42108, 4, 10, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 42108, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42108, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 42108, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42108, 6, 10, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 42108, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42108, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 42108, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42108, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42108, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_42108_valid : ∀ k ∈ group7Mask42108, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (42108 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 24543. -/
noncomputable def v24543 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42108 group7_42108_valid 0 ⟨7, 42108, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24544. -/
noncomputable def v24544 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42108 group7_42108_valid 1 ⟨7, 42108, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24545. -/
noncomputable def v24545 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42108 group7_42108_valid 2 ⟨7, 42108, 2, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24546. -/
noncomputable def v24546 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42108 group7_42108_valid 3 ⟨7, 42108, 2, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24547. -/
noncomputable def v24547 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42108 group7_42108_valid 4 ⟨7, 42108, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24548. -/
noncomputable def v24548 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42108 group7_42108_valid 5 ⟨7, 42108, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24549. -/
noncomputable def v24549 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42108 group7_42108_valid 6 ⟨7, 42108, 4, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24550. -/
noncomputable def v24550 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42108 group7_42108_valid 7 ⟨7, 42108, 4, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24551. -/
noncomputable def v24551 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42108 group7_42108_valid 8 ⟨7, 42108, 4, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24552. -/
noncomputable def v24552 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42108 group7_42108_valid 9 ⟨7, 42108, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24553. -/
noncomputable def v24553 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42108 group7_42108_valid 10 ⟨7, 42108, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24554. -/
noncomputable def v24554 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42108 group7_42108_valid 11 ⟨7, 42108, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24555. -/
noncomputable def v24555 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42108 group7_42108_valid 12 ⟨7, 42108, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24556. -/
noncomputable def v24556 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42108 group7_42108_valid 13 ⟨7, 42108, 6, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24557. -/
noncomputable def v24557 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42108 group7_42108_valid 14 ⟨7, 42108, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24558. -/
noncomputable def v24558 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42108 group7_42108_valid 15 ⟨7, 42108, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24559. -/
noncomputable def v24559 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42108 group7_42108_valid 16 ⟨7, 42108, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24560. -/
noncomputable def v24560 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42108 group7_42108_valid 17 ⟨7, 42108, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24561. -/
noncomputable def v24561 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42108 group7_42108_valid 18 ⟨7, 42108, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
end EN.Certificate.SharedKeys
