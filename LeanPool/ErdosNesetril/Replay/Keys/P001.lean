/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum3
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness

/-! Certify the serialized canonical keys of the patterns used in the replay. -/

@[expose] public section

namespace EN.Certificate.SharedKeys
/-- The canonical keys on 3 active vertices and adjacency mask 3. -/
noncomputable def group3Mask3 : List PatternKey := [⟨3, 3, 0, 0, #[0, 0, 0]⟩, ⟨3, 3, 0, 0, #[0, 0,
    1]⟩, ⟨3, 3, 0, 0, #[0, 0, 2]⟩, ⟨3, 3, 0, 0, #[0, 0, 3]⟩, ⟨3, 3, 0, 0, #[0, 0, 4]⟩, ⟨3, 3, 0,
    0, #[0, 1, 0]⟩, ⟨3, 3, 0, 0, #[0, 1, 1]⟩, ⟨3, 3, 0, 0, #[0, 1, 2]⟩, ⟨3, 3, 0, 0, #[0, 1, 3]
    ⟩, ⟨3, 3, 0, 0, #[0, 2, 0]⟩, ⟨3, 3, 0, 0, #[0, 2, 1]⟩, ⟨3, 3, 0, 0, #[0, 2, 2]⟩, ⟨3, 3, 0,
    0, #[0, 3, 0]⟩, ⟨3, 3, 0, 0, #[0, 3, 1]⟩, ⟨3, 3, 0, 0, #[0, 4, 0]⟩, ⟨3, 3, 0, 0, #[1, 0, 0]
    ⟩, ⟨3, 3, 0, 0, #[1, 0, 1]⟩, ⟨3, 3, 0, 0, #[1, 0, 2]⟩, ⟨3, 3, 0, 0, #[1, 0, 3]⟩, ⟨3, 3, 0,
    0, #[1, 1, 0]⟩, ⟨3, 3, 0, 0, #[1, 1, 1]⟩, ⟨3, 3, 0, 0, #[1, 1, 2]⟩, ⟨3, 3, 0, 0, #[1, 2, 0]
    ⟩, ⟨3, 3, 0, 0, #[1, 2, 1]⟩, ⟨3, 3, 0, 0, #[1, 3, 0]⟩, ⟨3, 3, 0, 0, #[2, 0, 0]⟩, ⟨3, 3, 0,
    0, #[2, 0, 1]⟩, ⟨3, 3, 0, 0, #[2, 0, 2]⟩, ⟨3, 3, 0, 0, #[2, 1, 0]⟩, ⟨3, 3, 0, 0, #[2, 1, 1]
    ⟩, ⟨3, 3, 0, 0, #[2, 2, 0]⟩, ⟨3, 3, 0, 0, #[3, 0, 0]⟩, ⟨3, 3, 0, 0, #[3, 0, 1]⟩, ⟨3, 3, 0,
    0, #[3, 1, 0]⟩, ⟨3, 3, 0, 0, #[4, 0, 0]⟩, ⟨3, 3, 0, 1, #[0, 0, 0]⟩, ⟨3, 3, 0, 1, #[0, 0, 1]
    ⟩, ⟨3, 3, 0, 1, #[0, 0, 2]⟩, ⟨3, 3, 0, 1, #[0, 0, 3]⟩, ⟨3, 3, 0, 1, #[0, 0, 4]⟩, ⟨3, 3, 0,
    1, #[0, 1, 1]⟩, ⟨3, 3, 0, 1, #[0, 1, 2]⟩, ⟨3, 3, 0, 1, #[0, 1, 3]⟩, ⟨3, 3, 0, 1, #[0, 2, 2]
    ⟩, ⟨3, 3, 0, 1, #[1, 0, 0]⟩, ⟨3, 3, 0, 1, #[1, 0, 1]⟩, ⟨3, 3, 0, 1, #[1, 0, 2]⟩, ⟨3, 3, 0,
    1, #[1, 0, 3]⟩, ⟨3, 3, 0, 1, #[1, 1, 1]⟩, ⟨3, 3, 0, 1, #[1, 1, 2]⟩, ⟨3, 3, 0, 1, #[2, 0, 0]
    ⟩, ⟨3, 3, 0, 1, #[2, 0, 1]⟩, ⟨3, 3, 0, 1, #[2, 0, 2]⟩, ⟨3, 3, 0, 1, #[2, 1, 1]⟩, ⟨3, 3, 0,
    1, #[3, 0, 0]⟩, ⟨3, 3, 0, 1, #[3, 0, 1]⟩, ⟨3, 3, 0, 1, #[4, 0, 0]⟩]
theorem group3_3_valid : ∀ k ∈ group3Mask3, ∃ K, serialize K = k :=
  canonicalTargetsOK_sound (3 : ActiveMask 1) (ReplayMin.Minimum3.minimum _ (by decide +kernel))
    _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 00012. -/
noncomputable def v00012 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 0 ⟨3, 3, 0, 0, #[0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00013. -/
noncomputable def v00013 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 1 ⟨3, 3, 0, 0, #[0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00014. -/
noncomputable def v00014 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 2 ⟨3, 3, 0, 0, #[0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00015. -/
noncomputable def v00015 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 3 ⟨3, 3, 0, 0, #[0, 0, 3]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00016. -/
noncomputable def v00016 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 4 ⟨3, 3, 0, 0, #[0, 0, 4]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00017. -/
noncomputable def v00017 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 5 ⟨3, 3, 0, 0, #[0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00018. -/
noncomputable def v00018 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 6 ⟨3, 3, 0, 0, #[0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00019. -/
noncomputable def v00019 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 7 ⟨3, 3, 0, 0, #[0, 1, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00020. -/
noncomputable def v00020 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 8 ⟨3, 3, 0, 0, #[0, 1, 3]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00021. -/
noncomputable def v00021 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 9 ⟨3, 3, 0, 0, #[0, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00022. -/
noncomputable def v00022 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 10 ⟨3, 3, 0, 0, #[0, 2, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00023. -/
noncomputable def v00023 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 11 ⟨3, 3, 0, 0, #[0, 2, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00024. -/
noncomputable def v00024 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 12 ⟨3, 3, 0, 0, #[0, 3, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00025. -/
noncomputable def v00025 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 13 ⟨3, 3, 0, 0, #[0, 3, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00026. -/
noncomputable def v00026 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 14 ⟨3, 3, 0, 0, #[0, 4, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00027. -/
noncomputable def v00027 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 15 ⟨3, 3, 0, 0, #[1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00028. -/
noncomputable def v00028 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 16 ⟨3, 3, 0, 0, #[1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00029. -/
noncomputable def v00029 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 17 ⟨3, 3, 0, 0, #[1, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00030. -/
noncomputable def v00030 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 18 ⟨3, 3, 0, 0, #[1, 0, 3]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00031. -/
noncomputable def v00031 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 19 ⟨3, 3, 0, 0, #[1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00032. -/
noncomputable def v00032 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 20 ⟨3, 3, 0, 0, #[1, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00033. -/
noncomputable def v00033 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 21 ⟨3, 3, 0, 0, #[1, 1, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00034. -/
noncomputable def v00034 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 22 ⟨3, 3, 0, 0, #[1, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00035. -/
noncomputable def v00035 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 23 ⟨3, 3, 0, 0, #[1, 2, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00036. -/
noncomputable def v00036 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 24 ⟨3, 3, 0, 0, #[1, 3, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00037. -/
noncomputable def v00037 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 25 ⟨3, 3, 0, 0, #[2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00038. -/
noncomputable def v00038 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 26 ⟨3, 3, 0, 0, #[2, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00039. -/
noncomputable def v00039 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 27 ⟨3, 3, 0, 0, #[2, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00040. -/
noncomputable def v00040 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 28 ⟨3, 3, 0, 0, #[2, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00041. -/
noncomputable def v00041 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 29 ⟨3, 3, 0, 0, #[2, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00042. -/
noncomputable def v00042 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 30 ⟨3, 3, 0, 0, #[2, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00043. -/
noncomputable def v00043 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 31 ⟨3, 3, 0, 0, #[3, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00044. -/
noncomputable def v00044 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 32 ⟨3, 3, 0, 0, #[3, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00045. -/
noncomputable def v00045 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 33 ⟨3, 3, 0, 0, #[3, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00046. -/
noncomputable def v00046 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 34 ⟨3, 3, 0, 0, #[4, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00047. -/
noncomputable def v00047 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 35 ⟨3, 3, 0, 1, #[0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00048. -/
noncomputable def v00048 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 36 ⟨3, 3, 0, 1, #[0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00049. -/
noncomputable def v00049 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 37 ⟨3, 3, 0, 1, #[0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00050. -/
noncomputable def v00050 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 38 ⟨3, 3, 0, 1, #[0, 0, 3]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00051. -/
noncomputable def v00051 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 39 ⟨3, 3, 0, 1, #[0, 0, 4]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00052. -/
noncomputable def v00052 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 40 ⟨3, 3, 0, 1, #[0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00053. -/
noncomputable def v00053 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 41 ⟨3, 3, 0, 1, #[0, 1, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00054. -/
noncomputable def v00054 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 42 ⟨3, 3, 0, 1, #[0, 1, 3]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00055. -/
noncomputable def v00055 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 43 ⟨3, 3, 0, 1, #[0, 2, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00056. -/
noncomputable def v00056 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 44 ⟨3, 3, 0, 1, #[1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00057. -/
noncomputable def v00057 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 45 ⟨3, 3, 0, 1, #[1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00058. -/
noncomputable def v00058 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 46 ⟨3, 3, 0, 1, #[1, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00059. -/
noncomputable def v00059 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 47 ⟨3, 3, 0, 1, #[1, 0, 3]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00060. -/
noncomputable def v00060 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 48 ⟨3, 3, 0, 1, #[1, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00061. -/
noncomputable def v00061 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 49 ⟨3, 3, 0, 1, #[1, 1, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00062. -/
noncomputable def v00062 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 50 ⟨3, 3, 0, 1, #[2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00063. -/
noncomputable def v00063 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 51 ⟨3, 3, 0, 1, #[2, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00064. -/
noncomputable def v00064 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 52 ⟨3, 3, 0, 1, #[2, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00065. -/
noncomputable def v00065 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 53 ⟨3, 3, 0, 1, #[2, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00066. -/
noncomputable def v00066 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 54 ⟨3, 3, 0, 1, #[3, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00067. -/
noncomputable def v00067 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 55 ⟨3, 3, 0, 1, #[3, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00068. -/
noncomputable def v00068 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask3 group3_3_valid 56 ⟨3, 3, 0, 1, #[4, 0, 0]⟩ rfl
/-- The canonical keys on 3 active vertices and adjacency mask 7. -/
noncomputable def group3Mask7 : List PatternKey := [⟨3, 7, 0, 0, #[0, 0, 0]⟩, ⟨3, 7, 0, 0, #[0, 0,
    1]⟩, ⟨3, 7, 0, 0, #[0, 0, 2]⟩, ⟨3, 7, 0, 0, #[0, 0, 3]⟩, ⟨3, 7, 0, 0, #[0, 0, 4]⟩, ⟨3, 7, 0,
    0, #[0, 1, 0]⟩, ⟨3, 7, 0, 0, #[0, 1, 1]⟩, ⟨3, 7, 0, 0, #[0, 1, 2]⟩, ⟨3, 7, 0, 0, #[0, 1, 3]
    ⟩, ⟨3, 7, 0, 0, #[0, 2, 0]⟩, ⟨3, 7, 0, 0, #[0, 2, 1]⟩, ⟨3, 7, 0, 0, #[0, 2, 2]⟩, ⟨3, 7, 0,
    0, #[0, 3, 0]⟩, ⟨3, 7, 0, 0, #[0, 3, 1]⟩, ⟨3, 7, 0, 0, #[0, 4, 0]⟩, ⟨3, 7, 0, 0, #[1, 1, 0]
    ⟩, ⟨3, 7, 0, 0, #[1, 1, 1]⟩, ⟨3, 7, 0, 0, #[1, 1, 2]⟩, ⟨3, 7, 0, 0, #[1, 2, 0]⟩, ⟨3, 7, 0,
    0, #[1, 2, 1]⟩, ⟨3, 7, 0, 0, #[1, 3, 0]⟩, ⟨3, 7, 0, 0, #[2, 2, 0]⟩, ⟨3, 7, 0, 1, #[0, 0, 0]
    ⟩, ⟨3, 7, 0, 1, #[0, 0, 1]⟩, ⟨3, 7, 0, 1, #[0, 0, 2]⟩, ⟨3, 7, 0, 1, #[0, 0, 3]⟩, ⟨3, 7, 0,
    1, #[0, 0, 4]⟩, ⟨3, 7, 0, 1, #[0, 1, 1]⟩, ⟨3, 7, 0, 1, #[0, 1, 2]⟩, ⟨3, 7, 0, 1, #[0, 1, 3]
    ⟩, ⟨3, 7, 0, 1, #[0, 2, 2]⟩, ⟨3, 7, 0, 1, #[1, 0, 0]⟩, ⟨3, 7, 0, 1, #[1, 0, 1]⟩, ⟨3, 7, 0,
    1, #[1, 0, 2]⟩, ⟨3, 7, 0, 1, #[1, 0, 3]⟩, ⟨3, 7, 0, 1, #[1, 1, 1]⟩, ⟨3, 7, 0, 1, #[1, 1, 2]
    ⟩, ⟨3, 7, 0, 1, #[2, 0, 0]⟩, ⟨3, 7, 0, 1, #[2, 0, 1]⟩, ⟨3, 7, 0, 1, #[2, 0, 2]⟩, ⟨3, 7, 0,
    1, #[2, 1, 1]⟩, ⟨3, 7, 0, 1, #[3, 0, 0]⟩, ⟨3, 7, 0, 1, #[3, 0, 1]⟩, ⟨3, 7, 0, 1, #[4, 0, 0]⟩
    ]
theorem group3_7_valid : ∀ k ∈ group3Mask7, ∃ K, serialize K = k :=
  canonicalTargetsOK_sound (7 : ActiveMask 1) (ReplayMin.Minimum3.minimum _ (by decide +kernel))
    _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 00069. -/
noncomputable def v00069 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask7 group3_7_valid 0 ⟨3, 7, 0, 0, #[0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00070. -/
noncomputable def v00070 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask7 group3_7_valid 1 ⟨3, 7, 0, 0, #[0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00071. -/
noncomputable def v00071 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask7 group3_7_valid 2 ⟨3, 7, 0, 0, #[0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00072. -/
noncomputable def v00072 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask7 group3_7_valid 3 ⟨3, 7, 0, 0, #[0, 0, 3]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00073. -/
noncomputable def v00073 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask7 group3_7_valid 4 ⟨3, 7, 0, 0, #[0, 0, 4]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00074. -/
noncomputable def v00074 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask7 group3_7_valid 5 ⟨3, 7, 0, 0, #[0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00075. -/
noncomputable def v00075 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask7 group3_7_valid 6 ⟨3, 7, 0, 0, #[0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00076. -/
noncomputable def v00076 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask7 group3_7_valid 7 ⟨3, 7, 0, 0, #[0, 1, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00077. -/
noncomputable def v00077 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask7 group3_7_valid 8 ⟨3, 7, 0, 0, #[0, 1, 3]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00078. -/
noncomputable def v00078 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask7 group3_7_valid 9 ⟨3, 7, 0, 0, #[0, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00079. -/
noncomputable def v00079 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask7 group3_7_valid 10 ⟨3, 7, 0, 0, #[0, 2, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00080. -/
noncomputable def v00080 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask7 group3_7_valid 11 ⟨3, 7, 0, 0, #[0, 2, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00081. -/
noncomputable def v00081 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask7 group3_7_valid 12 ⟨3, 7, 0, 0, #[0, 3, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00082. -/
noncomputable def v00082 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask7 group3_7_valid 13 ⟨3, 7, 0, 0, #[0, 3, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00083. -/
noncomputable def v00083 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask7 group3_7_valid 14 ⟨3, 7, 0, 0, #[0, 4, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00084. -/
noncomputable def v00084 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask7 group3_7_valid 15 ⟨3, 7, 0, 0, #[1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00085. -/
noncomputable def v00085 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask7 group3_7_valid 16 ⟨3, 7, 0, 0, #[1, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00086. -/
noncomputable def v00086 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask7 group3_7_valid 17 ⟨3, 7, 0, 0, #[1, 1, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00087. -/
noncomputable def v00087 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask7 group3_7_valid 18 ⟨3, 7, 0, 0, #[1, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00088. -/
noncomputable def v00088 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask7 group3_7_valid 19 ⟨3, 7, 0, 0, #[1, 2, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00089. -/
noncomputable def v00089 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask7 group3_7_valid 20 ⟨3, 7, 0, 0, #[1, 3, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00090. -/
noncomputable def v00090 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask7 group3_7_valid 21 ⟨3, 7, 0, 0, #[2, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00091. -/
noncomputable def v00091 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask7 group3_7_valid 22 ⟨3, 7, 0, 1, #[0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00092. -/
noncomputable def v00092 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask7 group3_7_valid 23 ⟨3, 7, 0, 1, #[0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00093. -/
noncomputable def v00093 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask7 group3_7_valid 24 ⟨3, 7, 0, 1, #[0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00094. -/
noncomputable def v00094 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask7 group3_7_valid 25 ⟨3, 7, 0, 1, #[0, 0, 3]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00095. -/
noncomputable def v00095 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask7 group3_7_valid 26 ⟨3, 7, 0, 1, #[0, 0, 4]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00096. -/
noncomputable def v00096 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask7 group3_7_valid 27 ⟨3, 7, 0, 1, #[0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00097. -/
noncomputable def v00097 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask7 group3_7_valid 28 ⟨3, 7, 0, 1, #[0, 1, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00098. -/
noncomputable def v00098 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask7 group3_7_valid 29 ⟨3, 7, 0, 1, #[0, 1, 3]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00099. -/
noncomputable def v00099 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask7 group3_7_valid 30 ⟨3, 7, 0, 1, #[0, 2, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00100. -/
noncomputable def v00100 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask7 group3_7_valid 31 ⟨3, 7, 0, 1, #[1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00101. -/
noncomputable def v00101 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask7 group3_7_valid 32 ⟨3, 7, 0, 1, #[1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00102. -/
noncomputable def v00102 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask7 group3_7_valid 33 ⟨3, 7, 0, 1, #[1, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00103. -/
noncomputable def v00103 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask7 group3_7_valid 34 ⟨3, 7, 0, 1, #[1, 0, 3]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00104. -/
noncomputable def v00104 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask7 group3_7_valid 35 ⟨3, 7, 0, 1, #[1, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00105. -/
noncomputable def v00105 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask7 group3_7_valid 36 ⟨3, 7, 0, 1, #[1, 1, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00106. -/
noncomputable def v00106 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask7 group3_7_valid 37 ⟨3, 7, 0, 1, #[2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00107. -/
noncomputable def v00107 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask7 group3_7_valid 38 ⟨3, 7, 0, 1, #[2, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00108. -/
noncomputable def v00108 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask7 group3_7_valid 39 ⟨3, 7, 0, 1, #[2, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00109. -/
noncomputable def v00109 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask7 group3_7_valid 40 ⟨3, 7, 0, 1, #[2, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00110. -/
noncomputable def v00110 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask7 group3_7_valid 41 ⟨3, 7, 0, 1, #[3, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00111. -/
noncomputable def v00111 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask7 group3_7_valid 42 ⟨3, 7, 0, 1, #[3, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00112. -/
noncomputable def v00112 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group3Mask7 group3_7_valid 43 ⟨3, 7, 0, 1, #[4, 0, 0]⟩ rfl
end EN.Certificate.SharedKeys
