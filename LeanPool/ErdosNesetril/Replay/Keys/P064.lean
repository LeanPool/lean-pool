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
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0114040

/-! Certify the serialized canonical keys of the patterns used in the replay. -/


@[expose] public section

namespace EN.Certificate.SharedKeys
/-- The canonical keys on 7 active vertices and adjacency mask 114039. -/
noncomputable def group7Mask114039 : List PatternKey := [⟨7, 114039, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 114039, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114039, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114039, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114039, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114039, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114039, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114039, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114039, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114039, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114039, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114039, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114039, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114039, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114039, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114039, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114039, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114039, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114039, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114039, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114039, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114039, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114039, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114039, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114039, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114039, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114039, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114039, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114039, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114039, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114039, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114039, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114039, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114039, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114039, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114039, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114039, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114039, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114039, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114039, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114039, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114039, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114039, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114039, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114039, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114039, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_114039_valid : ∀ k ∈ group7Mask114039, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (114039 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 39032. -/
noncomputable def v39032 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 0 ⟨7, 114039, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39033. -/
noncomputable def v39033 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 1 ⟨7, 114039, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39034. -/
noncomputable def v39034 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 2 ⟨7, 114039, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39035. -/
noncomputable def v39035 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 3 ⟨7, 114039, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39036. -/
noncomputable def v39036 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 4 ⟨7, 114039, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39037. -/
noncomputable def v39037 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 5 ⟨7, 114039, 0, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39038. -/
noncomputable def v39038 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 6 ⟨7, 114039, 0, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39039. -/
noncomputable def v39039 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 7 ⟨7, 114039, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39040. -/
noncomputable def v39040 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 8 ⟨7, 114039, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39041. -/
noncomputable def v39041 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 9 ⟨7, 114039, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39042. -/
noncomputable def v39042 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 10 ⟨7, 114039, 0, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39043. -/
noncomputable def v39043 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 11 ⟨7, 114039, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39044. -/
noncomputable def v39044 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 12 ⟨7, 114039, 0, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39045. -/
noncomputable def v39045 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 13 ⟨7, 114039, 1, 1, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39046. -/
noncomputable def v39046 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 14 ⟨7, 114039, 1, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39047. -/
noncomputable def v39047 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 15 ⟨7, 114039, 1, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39048. -/
noncomputable def v39048 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 16 ⟨7, 114039, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39049. -/
noncomputable def v39049 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 17 ⟨7, 114039, 1, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39050. -/
noncomputable def v39050 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 18 ⟨7, 114039, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39051. -/
noncomputable def v39051 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 19 ⟨7, 114039, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39052. -/
noncomputable def v39052 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 20 ⟨7, 114039, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39053. -/
noncomputable def v39053 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 21 ⟨7, 114039, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39054. -/
noncomputable def v39054 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 22 ⟨7, 114039, 1, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39055. -/
noncomputable def v39055 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 23 ⟨7, 114039, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39056. -/
noncomputable def v39056 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 24 ⟨7, 114039, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39057. -/
noncomputable def v39057 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 25 ⟨7, 114039, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39058. -/
noncomputable def v39058 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 26 ⟨7, 114039, 2, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39059. -/
noncomputable def v39059 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 27 ⟨7, 114039, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39060. -/
noncomputable def v39060 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 28 ⟨7, 114039, 2, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39061. -/
noncomputable def v39061 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 29 ⟨7, 114039, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39062. -/
noncomputable def v39062 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 30 ⟨7, 114039, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39063. -/
noncomputable def v39063 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 31 ⟨7, 114039, 2, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39064. -/
noncomputable def v39064 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 32 ⟨7, 114039, 2, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39065. -/
noncomputable def v39065 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 33 ⟨7, 114039, 2, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39066. -/
noncomputable def v39066 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 34 ⟨7, 114039, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39067. -/
noncomputable def v39067 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 35 ⟨7, 114039, 2, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39068. -/
noncomputable def v39068 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 36 ⟨7, 114039, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39069. -/
noncomputable def v39069 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 37 ⟨7, 114039, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39070. -/
noncomputable def v39070 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 38 ⟨7, 114039, 4, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39071. -/
noncomputable def v39071 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 39 ⟨7, 114039, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39072. -/
noncomputable def v39072 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 40 ⟨7, 114039, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39073. -/
noncomputable def v39073 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 41 ⟨7, 114039, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39074. -/
noncomputable def v39074 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 42 ⟨7, 114039, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39075. -/
noncomputable def v39075 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 43 ⟨7, 114039, 4, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39076. -/
noncomputable def v39076 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 44 ⟨7, 114039, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39077. -/
noncomputable def v39077 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 45 ⟨7, 114039, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39078. -/
noncomputable def v39078 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 46 ⟨7, 114039, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39079. -/
noncomputable def v39079 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 47 ⟨7, 114039, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39080. -/
noncomputable def v39080 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 48 ⟨7, 114039, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39081. -/
noncomputable def v39081 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 49 ⟨7, 114039, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39082. -/
noncomputable def v39082 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 50 ⟨7, 114039, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39083. -/
noncomputable def v39083 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 51 ⟨7, 114039, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39084. -/
noncomputable def v39084 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 52 ⟨7, 114039, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39085. -/
noncomputable def v39085 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 53 ⟨7, 114039, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39086. -/
noncomputable def v39086 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 54 ⟨7, 114039, 5, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39087. -/
noncomputable def v39087 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 55 ⟨7, 114039, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39088. -/
noncomputable def v39088 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 56 ⟨7, 114039, 6, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39089. -/
noncomputable def v39089 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 57 ⟨7, 114039, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39090. -/
noncomputable def v39090 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 58 ⟨7, 114039, 6, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39091. -/
noncomputable def v39091 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 59 ⟨7, 114039, 6, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39092. -/
noncomputable def v39092 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 60 ⟨7, 114039, 6, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39093. -/
noncomputable def v39093 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 61 ⟨7, 114039, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39094. -/
noncomputable def v39094 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 62 ⟨7, 114039, 6, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39095. -/
noncomputable def v39095 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 63 ⟨7, 114039, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39096. -/
noncomputable def v39096 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 64 ⟨7, 114039, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39097. -/
noncomputable def v39097 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 65 ⟨7, 114039, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39098. -/
noncomputable def v39098 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 66 ⟨7, 114039, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39099. -/
noncomputable def v39099 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 67 ⟨7, 114039, 8, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39100. -/
noncomputable def v39100 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 68 ⟨7, 114039, 8, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39101. -/
noncomputable def v39101 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 69 ⟨7, 114039, 8, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39102. -/
noncomputable def v39102 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 70 ⟨7, 114039, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39103. -/
noncomputable def v39103 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 71 ⟨7, 114039, 10, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39104. -/
noncomputable def v39104 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 72 ⟨7, 114039, 10, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39105. -/
noncomputable def v39105 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 73 ⟨7, 114039, 10, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39106. -/
noncomputable def v39106 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 74 ⟨7, 114039, 10, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39107. -/
noncomputable def v39107 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 75 ⟨7, 114039, 10, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39108. -/
noncomputable def v39108 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 76 ⟨7, 114039, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39109. -/
noncomputable def v39109 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 77 ⟨7, 114039, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39110. -/
noncomputable def v39110 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 78 ⟨7, 114039, 11, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39111. -/
noncomputable def v39111 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 79 ⟨7, 114039, 11, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39112. -/
noncomputable def v39112 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 80 ⟨7, 114039, 11, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39113. -/
noncomputable def v39113 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 81 ⟨7, 114039, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39114. -/
noncomputable def v39114 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 82 ⟨7, 114039, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39115. -/
noncomputable def v39115 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 83 ⟨7, 114039, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39116. -/
noncomputable def v39116 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 84 ⟨7, 114039, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39117. -/
noncomputable def v39117 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 85 ⟨7, 114039, 13, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39118. -/
noncomputable def v39118 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 86 ⟨7, 114039, 13, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39119. -/
noncomputable def v39119 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 87 ⟨7, 114039, 13, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39120. -/
noncomputable def v39120 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 88 ⟨7, 114039, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39121. -/
noncomputable def v39121 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 89 ⟨7, 114039, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39122. -/
noncomputable def v39122 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114039 group7_114039_valid 90 ⟨7, 114039, 16, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39123. -/
noncomputable def v39123 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 0 ⟨7, 114040, 3, 3, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39124. -/
noncomputable def v39124 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 1 ⟨7, 114040, 3, 4, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39125. -/
noncomputable def v39125 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 2 ⟨7, 114040, 3, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39126. -/
noncomputable def v39126 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 3 ⟨7, 114040, 3, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39127. -/
noncomputable def v39127 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 4 ⟨7, 114040, 3, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39128. -/
noncomputable def v39128 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 5 ⟨7, 114040, 3, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39129. -/
noncomputable def v39129 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 6 ⟨7, 114040, 3, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39130. -/
noncomputable def v39130 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 7 ⟨7, 114040, 3, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39131. -/
noncomputable def v39131 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 8 ⟨7, 114040, 3, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39132. -/
noncomputable def v39132 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 9 ⟨7, 114040, 3, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39133. -/
noncomputable def v39133 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 10 ⟨7, 114040, 3, 16, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39134. -/
noncomputable def v39134 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 11 ⟨7, 114040, 4, 4, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39135. -/
noncomputable def v39135 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 12 ⟨7, 114040, 4, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39136. -/
noncomputable def v39136 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 13 ⟨7, 114040, 4, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39137. -/
noncomputable def v39137 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 14 ⟨7, 114040, 4, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39138. -/
noncomputable def v39138 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 15 ⟨7, 114040, 4, 10, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39139. -/
noncomputable def v39139 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 16 ⟨7, 114040, 4, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39140. -/
noncomputable def v39140 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 17 ⟨7, 114040, 4, 12, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39141. -/
noncomputable def v39141 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 18 ⟨7, 114040, 4, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39142. -/
noncomputable def v39142 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 19 ⟨7, 114040, 4, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39143. -/
noncomputable def v39143 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 20 ⟨7, 114040, 4, 16, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39144. -/
noncomputable def v39144 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 21 ⟨7, 114040, 5, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39145. -/
noncomputable def v39145 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 22 ⟨7, 114040, 5, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39146. -/
noncomputable def v39146 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 23 ⟨7, 114040, 5, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39147. -/
noncomputable def v39147 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 24 ⟨7, 114040, 5, 10, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39148. -/
noncomputable def v39148 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 25 ⟨7, 114040, 5, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39149. -/
noncomputable def v39149 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 26 ⟨7, 114040, 5, 12, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39150. -/
noncomputable def v39150 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 27 ⟨7, 114040, 5, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39151. -/
noncomputable def v39151 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 28 ⟨7, 114040, 5, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39152. -/
noncomputable def v39152 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 29 ⟨7, 114040, 5, 16, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39153. -/
noncomputable def v39153 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 30 ⟨7, 114040, 6, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39154. -/
noncomputable def v39154 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 31 ⟨7, 114040, 6, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39155. -/
noncomputable def v39155 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 32 ⟨7, 114040, 6, 10, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39156. -/
noncomputable def v39156 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 33 ⟨7, 114040, 6, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39157. -/
noncomputable def v39157 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 34 ⟨7, 114040, 6, 12, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39158. -/
noncomputable def v39158 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 35 ⟨7, 114040, 6, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39159. -/
noncomputable def v39159 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 36 ⟨7, 114040, 6, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39160. -/
noncomputable def v39160 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 37 ⟨7, 114040, 6, 16, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39161. -/
noncomputable def v39161 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 38 ⟨7, 114040, 8, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39162. -/
noncomputable def v39162 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 39 ⟨7, 114040, 8, 10, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39163. -/
noncomputable def v39163 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 40 ⟨7, 114040, 8, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39164. -/
noncomputable def v39164 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 41 ⟨7, 114040, 8, 12, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39165. -/
noncomputable def v39165 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 42 ⟨7, 114040, 8, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39166. -/
noncomputable def v39166 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 43 ⟨7, 114040, 8, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39167. -/
noncomputable def v39167 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 44 ⟨7, 114040, 8, 16, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39168. -/
noncomputable def v39168 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 45 ⟨7, 114040, 10, 10, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39169. -/
noncomputable def v39169 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 46 ⟨7, 114040, 10, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39170. -/
noncomputable def v39170 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 47 ⟨7, 114040, 10, 12, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39171. -/
noncomputable def v39171 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 48 ⟨7, 114040, 10, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39172. -/
noncomputable def v39172 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 49 ⟨7, 114040, 10, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39173. -/
noncomputable def v39173 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 50 ⟨7, 114040, 10, 16, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39174. -/
noncomputable def v39174 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 51 ⟨7, 114040, 11, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39175. -/
noncomputable def v39175 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 52 ⟨7, 114040, 11, 12, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39176. -/
noncomputable def v39176 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 53 ⟨7, 114040, 11, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39177. -/
noncomputable def v39177 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 54 ⟨7, 114040, 11, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39178. -/
noncomputable def v39178 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 55 ⟨7, 114040, 11, 16, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39179. -/
noncomputable def v39179 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 56 ⟨7, 114040, 12, 12, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39180. -/
noncomputable def v39180 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 57 ⟨7, 114040, 12, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39181. -/
noncomputable def v39181 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 58 ⟨7, 114040, 12, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39182. -/
noncomputable def v39182 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 59 ⟨7, 114040, 12, 16, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39183. -/
noncomputable def v39183 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 60 ⟨7, 114040, 13, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39184. -/
noncomputable def v39184 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 61 ⟨7, 114040, 13, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39185. -/
noncomputable def v39185 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 62 ⟨7, 114040, 13, 16, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39186. -/
noncomputable def v39186 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 63 ⟨7, 114040, 15, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39187. -/
noncomputable def v39187 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 64 ⟨7, 114040, 15, 16, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39188. -/
noncomputable def v39188 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040
    EN.Certificate.ReplayTargetKeys.Mask0114040.keys114040_valid 65 ⟨7, 114040, 16, 16, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39189. -/
noncomputable def v39189 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 0 ⟨7, 114041, 0, 0, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39190. -/
noncomputable def v39190 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 1 ⟨7, 114041, 0, 3, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39191. -/
noncomputable def v39191 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 2 ⟨7, 114041, 0, 4, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39192. -/
noncomputable def v39192 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 3 ⟨7, 114041, 0, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39193. -/
noncomputable def v39193 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 4 ⟨7, 114041, 0, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39194. -/
noncomputable def v39194 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 5 ⟨7, 114041, 0, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39195. -/
noncomputable def v39195 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 6 ⟨7, 114041, 0, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39196. -/
noncomputable def v39196 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 7 ⟨7, 114041, 0, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39197. -/
noncomputable def v39197 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 8 ⟨7, 114041, 0, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39198. -/
noncomputable def v39198 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 9 ⟨7, 114041, 0, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39199. -/
noncomputable def v39199 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 10 ⟨7, 114041, 0, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39200. -/
noncomputable def v39200 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 11 ⟨7, 114041, 0, 16, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39201. -/
noncomputable def v39201 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 12 ⟨7, 114041, 3, 3, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39202. -/
noncomputable def v39202 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 13 ⟨7, 114041, 3, 4, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39203. -/
noncomputable def v39203 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 14 ⟨7, 114041, 3, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39204. -/
noncomputable def v39204 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 15 ⟨7, 114041, 3, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39205. -/
noncomputable def v39205 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 16 ⟨7, 114041, 3, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39206. -/
noncomputable def v39206 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 17 ⟨7, 114041, 3, 10, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39207. -/
noncomputable def v39207 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 18 ⟨7, 114041, 3, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39208. -/
noncomputable def v39208 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 19 ⟨7, 114041, 3, 12, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39209. -/
noncomputable def v39209 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 20 ⟨7, 114041, 3, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39210. -/
noncomputable def v39210 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 21 ⟨7, 114041, 3, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39211. -/
noncomputable def v39211 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 22 ⟨7, 114041, 3, 16, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39212. -/
noncomputable def v39212 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 23 ⟨7, 114041, 4, 4, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39213. -/
noncomputable def v39213 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 24 ⟨7, 114041, 4, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39214. -/
noncomputable def v39214 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 25 ⟨7, 114041, 4, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39215. -/
noncomputable def v39215 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 26 ⟨7, 114041, 4, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39216. -/
noncomputable def v39216 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 27 ⟨7, 114041, 4, 10, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39217. -/
noncomputable def v39217 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 28 ⟨7, 114041, 4, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39218. -/
noncomputable def v39218 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 29 ⟨7, 114041, 4, 12, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39219. -/
noncomputable def v39219 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 30 ⟨7, 114041, 4, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39220. -/
noncomputable def v39220 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 31 ⟨7, 114041, 4, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39221. -/
noncomputable def v39221 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 32 ⟨7, 114041, 4, 16, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39222. -/
noncomputable def v39222 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 33 ⟨7, 114041, 5, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39223. -/
noncomputable def v39223 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 34 ⟨7, 114041, 5, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39224. -/
noncomputable def v39224 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 35 ⟨7, 114041, 5, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39225. -/
noncomputable def v39225 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 36 ⟨7, 114041, 5, 10, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39226. -/
noncomputable def v39226 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 37 ⟨7, 114041, 5, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39227. -/
noncomputable def v39227 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 38 ⟨7, 114041, 5, 12, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39228. -/
noncomputable def v39228 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 39 ⟨7, 114041, 5, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39229. -/
noncomputable def v39229 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 40 ⟨7, 114041, 5, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39230. -/
noncomputable def v39230 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 41 ⟨7, 114041, 5, 16, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39231. -/
noncomputable def v39231 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 42 ⟨7, 114041, 6, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39232. -/
noncomputable def v39232 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 43 ⟨7, 114041, 6, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39233. -/
noncomputable def v39233 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 44 ⟨7, 114041, 6, 10, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39234. -/
noncomputable def v39234 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 45 ⟨7, 114041, 6, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39235. -/
noncomputable def v39235 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 46 ⟨7, 114041, 6, 12, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39236. -/
noncomputable def v39236 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 47 ⟨7, 114041, 6, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39237. -/
noncomputable def v39237 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 48 ⟨7, 114041, 6, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39238. -/
noncomputable def v39238 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 49 ⟨7, 114041, 6, 16, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39239. -/
noncomputable def v39239 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 50 ⟨7, 114041, 8, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39240. -/
noncomputable def v39240 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 51 ⟨7, 114041, 8, 10, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39241. -/
noncomputable def v39241 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 52 ⟨7, 114041, 8, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39242. -/
noncomputable def v39242 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 53 ⟨7, 114041, 8, 12, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39243. -/
noncomputable def v39243 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 54 ⟨7, 114041, 8, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39244. -/
noncomputable def v39244 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 55 ⟨7, 114041, 8, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39245. -/
noncomputable def v39245 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 56 ⟨7, 114041, 8, 16, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39246. -/
noncomputable def v39246 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 57 ⟨7, 114041, 10, 10, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39247. -/
noncomputable def v39247 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 58 ⟨7, 114041, 10, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39248. -/
noncomputable def v39248 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 59 ⟨7, 114041, 10, 12, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39249. -/
noncomputable def v39249 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 60 ⟨7, 114041, 10, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39250. -/
noncomputable def v39250 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 61 ⟨7, 114041, 10, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39251. -/
noncomputable def v39251 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 62 ⟨7, 114041, 10, 16, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39252. -/
noncomputable def v39252 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 63 ⟨7, 114041, 11, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39253. -/
noncomputable def v39253 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 64 ⟨7, 114041, 11, 12, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39254. -/
noncomputable def v39254 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 65 ⟨7, 114041, 11, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39255. -/
noncomputable def v39255 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 66 ⟨7, 114041, 11, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39256. -/
noncomputable def v39256 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 67 ⟨7, 114041, 11, 16, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39257. -/
noncomputable def v39257 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 68 ⟨7, 114041, 12, 12, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39258. -/
noncomputable def v39258 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 69 ⟨7, 114041, 12, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39259. -/
noncomputable def v39259 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 70 ⟨7, 114041, 12, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39260. -/
noncomputable def v39260 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 71 ⟨7, 114041, 12, 16, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39261. -/
noncomputable def v39261 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 72 ⟨7, 114041, 13, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39262. -/
noncomputable def v39262 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 73 ⟨7, 114041, 13, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39263. -/
noncomputable def v39263 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 74 ⟨7, 114041, 13, 16, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39264. -/
noncomputable def v39264 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 75 ⟨7, 114041, 15, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39265. -/
noncomputable def v39265 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 76 ⟨7, 114041, 15, 16, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39266. -/
noncomputable def v39266 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041
    EN.Certificate.ReplayTargetKeys.Mask0114041.keys114041_valid 77 ⟨7, 114041, 16, 16, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 114042. -/
noncomputable def group7Mask114042 : List PatternKey := [⟨7, 114042, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 114042, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114042, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114042, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114042, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114042, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114042, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114042, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114042, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114042, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114042, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114042, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114042, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114042, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114042, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114042, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114042, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114042, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114042, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114042, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114042, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114042, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114042, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114042, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114042, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114042, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114042, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114042, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114042, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114042, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114042, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114042, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114042, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114042, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114042, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114042, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114042, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114042, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114042, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114042, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_114042_valid : ∀ k ∈ group7Mask114042, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (114042 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 39267. -/
noncomputable def v39267 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 0 ⟨7, 114042, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39268. -/
noncomputable def v39268 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 1 ⟨7, 114042, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39269. -/
noncomputable def v39269 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 2 ⟨7, 114042, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39270. -/
noncomputable def v39270 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 3 ⟨7, 114042, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39271. -/
noncomputable def v39271 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 4 ⟨7, 114042, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39272. -/
noncomputable def v39272 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 5 ⟨7, 114042, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39273. -/
noncomputable def v39273 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 6 ⟨7, 114042, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39274. -/
noncomputable def v39274 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 7 ⟨7, 114042, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39275. -/
noncomputable def v39275 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 8 ⟨7, 114042, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39276. -/
noncomputable def v39276 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 9 ⟨7, 114042, 1, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39277. -/
noncomputable def v39277 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 10 ⟨7, 114042, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39278. -/
noncomputable def v39278 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 11 ⟨7, 114042, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39279. -/
noncomputable def v39279 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 12 ⟨7, 114042, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39280. -/
noncomputable def v39280 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 13 ⟨7, 114042, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39281. -/
noncomputable def v39281 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 14 ⟨7, 114042, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39282. -/
noncomputable def v39282 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 15 ⟨7, 114042, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39283. -/
noncomputable def v39283 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 16 ⟨7, 114042, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39284. -/
noncomputable def v39284 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 17 ⟨7, 114042, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39285. -/
noncomputable def v39285 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 18 ⟨7, 114042, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39286. -/
noncomputable def v39286 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 19 ⟨7, 114042, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39287. -/
noncomputable def v39287 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 20 ⟨7, 114042, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39288. -/
noncomputable def v39288 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 21 ⟨7, 114042, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39289. -/
noncomputable def v39289 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 22 ⟨7, 114042, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39290. -/
noncomputable def v39290 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 23 ⟨7, 114042, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39291. -/
noncomputable def v39291 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 24 ⟨7, 114042, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39292. -/
noncomputable def v39292 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 25 ⟨7, 114042, 4, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39293. -/
noncomputable def v39293 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 26 ⟨7, 114042, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39294. -/
noncomputable def v39294 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 27 ⟨7, 114042, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39295. -/
noncomputable def v39295 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 28 ⟨7, 114042, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39296. -/
noncomputable def v39296 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 29 ⟨7, 114042, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39297. -/
noncomputable def v39297 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 30 ⟨7, 114042, 4, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39298. -/
noncomputable def v39298 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 31 ⟨7, 114042, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39299. -/
noncomputable def v39299 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 32 ⟨7, 114042, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39300. -/
noncomputable def v39300 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 33 ⟨7, 114042, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39301. -/
noncomputable def v39301 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 34 ⟨7, 114042, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39302. -/
noncomputable def v39302 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 35 ⟨7, 114042, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39303. -/
noncomputable def v39303 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 36 ⟨7, 114042, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39304. -/
noncomputable def v39304 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 37 ⟨7, 114042, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39305. -/
noncomputable def v39305 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 38 ⟨7, 114042, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39306. -/
noncomputable def v39306 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 39 ⟨7, 114042, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39307. -/
noncomputable def v39307 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 40 ⟨7, 114042, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39308. -/
noncomputable def v39308 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 41 ⟨7, 114042, 5, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39309. -/
noncomputable def v39309 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 42 ⟨7, 114042, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39310. -/
noncomputable def v39310 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 43 ⟨7, 114042, 6, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39311. -/
noncomputable def v39311 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 44 ⟨7, 114042, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39312. -/
noncomputable def v39312 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 45 ⟨7, 114042, 6, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39313. -/
noncomputable def v39313 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 46 ⟨7, 114042, 6, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39314. -/
noncomputable def v39314 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 47 ⟨7, 114042, 6, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39315. -/
noncomputable def v39315 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 48 ⟨7, 114042, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39316. -/
noncomputable def v39316 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 49 ⟨7, 114042, 6, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39317. -/
noncomputable def v39317 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 50 ⟨7, 114042, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39318. -/
noncomputable def v39318 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 51 ⟨7, 114042, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39319. -/
noncomputable def v39319 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 52 ⟨7, 114042, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39320. -/
noncomputable def v39320 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 53 ⟨7, 114042, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39321. -/
noncomputable def v39321 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 54 ⟨7, 114042, 8, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39322. -/
noncomputable def v39322 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 55 ⟨7, 114042, 8, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39323. -/
noncomputable def v39323 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 56 ⟨7, 114042, 8, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39324. -/
noncomputable def v39324 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 57 ⟨7, 114042, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39325. -/
noncomputable def v39325 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 58 ⟨7, 114042, 10, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39326. -/
noncomputable def v39326 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 59 ⟨7, 114042, 10, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39327. -/
noncomputable def v39327 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 60 ⟨7, 114042, 10, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39328. -/
noncomputable def v39328 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 61 ⟨7, 114042, 10, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39329. -/
noncomputable def v39329 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 62 ⟨7, 114042, 10, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39330. -/
noncomputable def v39330 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 63 ⟨7, 114042, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39331. -/
noncomputable def v39331 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 64 ⟨7, 114042, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39332. -/
noncomputable def v39332 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 65 ⟨7, 114042, 11, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39333. -/
noncomputable def v39333 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 66 ⟨7, 114042, 11, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39334. -/
noncomputable def v39334 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 67 ⟨7, 114042, 11, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39335. -/
noncomputable def v39335 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 68 ⟨7, 114042, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39336. -/
noncomputable def v39336 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 69 ⟨7, 114042, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39337. -/
noncomputable def v39337 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 70 ⟨7, 114042, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39338. -/
noncomputable def v39338 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 71 ⟨7, 114042, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39339. -/
noncomputable def v39339 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 72 ⟨7, 114042, 13, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39340. -/
noncomputable def v39340 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 73 ⟨7, 114042, 13, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39341. -/
noncomputable def v39341 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 74 ⟨7, 114042, 13, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39342. -/
noncomputable def v39342 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 75 ⟨7, 114042, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39343. -/
noncomputable def v39343 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 76 ⟨7, 114042, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39344. -/
noncomputable def v39344 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114042 group7_114042_valid 77 ⟨7, 114042, 16, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 114043. -/
noncomputable def group7Mask114043 : List PatternKey := [⟨7, 114043, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 114043, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114043, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114043, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114043, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114043, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114043, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114043, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114043, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114043, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114043, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114043, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114043, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114043, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114043, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114043, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114043, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114043, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114043, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114043, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114043, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114043, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114043, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114043, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114043, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114043, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114043, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114043, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114043, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114043, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114043, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114043, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114043, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114043, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114043, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114043, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114043, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114043, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114043, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114043, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114043, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114043, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114043, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114043, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114043, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114043, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_114043_valid : ∀ k ∈ group7Mask114043, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (114043 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 39345. -/
noncomputable def v39345 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 0 ⟨7, 114043, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39346. -/
noncomputable def v39346 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 1 ⟨7, 114043, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39347. -/
noncomputable def v39347 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 2 ⟨7, 114043, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39348. -/
noncomputable def v39348 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 3 ⟨7, 114043, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39349. -/
noncomputable def v39349 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 4 ⟨7, 114043, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39350. -/
noncomputable def v39350 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 5 ⟨7, 114043, 0, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39351. -/
noncomputable def v39351 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 6 ⟨7, 114043, 0, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39352. -/
noncomputable def v39352 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 7 ⟨7, 114043, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39353. -/
noncomputable def v39353 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 8 ⟨7, 114043, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39354. -/
noncomputable def v39354 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 9 ⟨7, 114043, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39355. -/
noncomputable def v39355 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 10 ⟨7, 114043, 0, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39356. -/
noncomputable def v39356 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 11 ⟨7, 114043, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39357. -/
noncomputable def v39357 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 12 ⟨7, 114043, 0, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39358. -/
noncomputable def v39358 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 13 ⟨7, 114043, 1, 1, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39359. -/
noncomputable def v39359 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 14 ⟨7, 114043, 1, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39360. -/
noncomputable def v39360 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 15 ⟨7, 114043, 1, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39361. -/
noncomputable def v39361 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 16 ⟨7, 114043, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39362. -/
noncomputable def v39362 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 17 ⟨7, 114043, 1, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39363. -/
noncomputable def v39363 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 18 ⟨7, 114043, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39364. -/
noncomputable def v39364 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 19 ⟨7, 114043, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39365. -/
noncomputable def v39365 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 20 ⟨7, 114043, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39366. -/
noncomputable def v39366 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 21 ⟨7, 114043, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39367. -/
noncomputable def v39367 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 22 ⟨7, 114043, 1, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39368. -/
noncomputable def v39368 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 23 ⟨7, 114043, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39369. -/
noncomputable def v39369 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 24 ⟨7, 114043, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39370. -/
noncomputable def v39370 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 25 ⟨7, 114043, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39371. -/
noncomputable def v39371 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 26 ⟨7, 114043, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39372. -/
noncomputable def v39372 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 27 ⟨7, 114043, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39373. -/
noncomputable def v39373 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 28 ⟨7, 114043, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39374. -/
noncomputable def v39374 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 29 ⟨7, 114043, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39375. -/
noncomputable def v39375 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 30 ⟨7, 114043, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39376. -/
noncomputable def v39376 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 31 ⟨7, 114043, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39377. -/
noncomputable def v39377 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 32 ⟨7, 114043, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39378. -/
noncomputable def v39378 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 33 ⟨7, 114043, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39379. -/
noncomputable def v39379 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 34 ⟨7, 114043, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39380. -/
noncomputable def v39380 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 35 ⟨7, 114043, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39381. -/
noncomputable def v39381 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 36 ⟨7, 114043, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39382. -/
noncomputable def v39382 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 37 ⟨7, 114043, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39383. -/
noncomputable def v39383 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 38 ⟨7, 114043, 4, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39384. -/
noncomputable def v39384 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 39 ⟨7, 114043, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39385. -/
noncomputable def v39385 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 40 ⟨7, 114043, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39386. -/
noncomputable def v39386 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 41 ⟨7, 114043, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39387. -/
noncomputable def v39387 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 42 ⟨7, 114043, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39388. -/
noncomputable def v39388 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 43 ⟨7, 114043, 4, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39389. -/
noncomputable def v39389 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 44 ⟨7, 114043, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39390. -/
noncomputable def v39390 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 45 ⟨7, 114043, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39391. -/
noncomputable def v39391 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 46 ⟨7, 114043, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39392. -/
noncomputable def v39392 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 47 ⟨7, 114043, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39393. -/
noncomputable def v39393 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 48 ⟨7, 114043, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39394. -/
noncomputable def v39394 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 49 ⟨7, 114043, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39395. -/
noncomputable def v39395 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 50 ⟨7, 114043, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39396. -/
noncomputable def v39396 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 51 ⟨7, 114043, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39397. -/
noncomputable def v39397 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 52 ⟨7, 114043, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39398. -/
noncomputable def v39398 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 53 ⟨7, 114043, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39399. -/
noncomputable def v39399 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 54 ⟨7, 114043, 5, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39400. -/
noncomputable def v39400 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 55 ⟨7, 114043, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39401. -/
noncomputable def v39401 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 56 ⟨7, 114043, 6, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39402. -/
noncomputable def v39402 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 57 ⟨7, 114043, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39403. -/
noncomputable def v39403 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 58 ⟨7, 114043, 6, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39404. -/
noncomputable def v39404 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 59 ⟨7, 114043, 6, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39405. -/
noncomputable def v39405 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 60 ⟨7, 114043, 6, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39406. -/
noncomputable def v39406 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 61 ⟨7, 114043, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39407. -/
noncomputable def v39407 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 62 ⟨7, 114043, 6, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39408. -/
noncomputable def v39408 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 63 ⟨7, 114043, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39409. -/
noncomputable def v39409 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 64 ⟨7, 114043, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39410. -/
noncomputable def v39410 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 65 ⟨7, 114043, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39411. -/
noncomputable def v39411 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 66 ⟨7, 114043, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39412. -/
noncomputable def v39412 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 67 ⟨7, 114043, 8, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39413. -/
noncomputable def v39413 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 68 ⟨7, 114043, 8, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39414. -/
noncomputable def v39414 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 69 ⟨7, 114043, 8, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39415. -/
noncomputable def v39415 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 70 ⟨7, 114043, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39416. -/
noncomputable def v39416 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 71 ⟨7, 114043, 10, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39417. -/
noncomputable def v39417 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 72 ⟨7, 114043, 10, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39418. -/
noncomputable def v39418 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 73 ⟨7, 114043, 10, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39419. -/
noncomputable def v39419 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 74 ⟨7, 114043, 10, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39420. -/
noncomputable def v39420 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 75 ⟨7, 114043, 10, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39421. -/
noncomputable def v39421 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 76 ⟨7, 114043, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39422. -/
noncomputable def v39422 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 77 ⟨7, 114043, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39423. -/
noncomputable def v39423 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 78 ⟨7, 114043, 11, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39424. -/
noncomputable def v39424 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 79 ⟨7, 114043, 11, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39425. -/
noncomputable def v39425 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 80 ⟨7, 114043, 11, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39426. -/
noncomputable def v39426 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 81 ⟨7, 114043, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39427. -/
noncomputable def v39427 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 82 ⟨7, 114043, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39428. -/
noncomputable def v39428 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 83 ⟨7, 114043, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39429. -/
noncomputable def v39429 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 84 ⟨7, 114043, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39430. -/
noncomputable def v39430 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 85 ⟨7, 114043, 13, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39431. -/
noncomputable def v39431 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 86 ⟨7, 114043, 13, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39432. -/
noncomputable def v39432 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 87 ⟨7, 114043, 13, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39433. -/
noncomputable def v39433 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 88 ⟨7, 114043, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39434. -/
noncomputable def v39434 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 89 ⟨7, 114043, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39435. -/
noncomputable def v39435 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114043 group7_114043_valid 90 ⟨7, 114043, 16, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 114044. -/
noncomputable def group7Mask114044 : List PatternKey := [⟨7, 114044, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 114044, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114044, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114044, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114044, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114044, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114044, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114044, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114044, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114044, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114044, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114044, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114044, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114044, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114044, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114044, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114044, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114044, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114044, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114044, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114044, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114044, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114044, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114044, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114044, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114044, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114044, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114044, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114044, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114044, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114044, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114044, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114044, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114044, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114044, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114044, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114044, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114044, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114044, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114044, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_114044_valid : ∀ k ∈ group7Mask114044, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (114044 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 39436. -/
noncomputable def v39436 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 0 ⟨7, 114044, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39437. -/
noncomputable def v39437 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 1 ⟨7, 114044, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39438. -/
noncomputable def v39438 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 2 ⟨7, 114044, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39439. -/
noncomputable def v39439 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 3 ⟨7, 114044, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39440. -/
noncomputable def v39440 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 4 ⟨7, 114044, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39441. -/
noncomputable def v39441 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 5 ⟨7, 114044, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39442. -/
noncomputable def v39442 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 6 ⟨7, 114044, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39443. -/
noncomputable def v39443 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 7 ⟨7, 114044, 2, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39444. -/
noncomputable def v39444 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 8 ⟨7, 114044, 2, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39445. -/
noncomputable def v39445 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 9 ⟨7, 114044, 2, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39446. -/
noncomputable def v39446 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 10 ⟨7, 114044, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39447. -/
noncomputable def v39447 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 11 ⟨7, 114044, 2, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39448. -/
noncomputable def v39448 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 12 ⟨7, 114044, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39449. -/
noncomputable def v39449 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 13 ⟨7, 114044, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39450. -/
noncomputable def v39450 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 14 ⟨7, 114044, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39451. -/
noncomputable def v39451 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 15 ⟨7, 114044, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39452. -/
noncomputable def v39452 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 16 ⟨7, 114044, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39453. -/
noncomputable def v39453 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 17 ⟨7, 114044, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39454. -/
noncomputable def v39454 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 18 ⟨7, 114044, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39455. -/
noncomputable def v39455 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 19 ⟨7, 114044, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39456. -/
noncomputable def v39456 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 20 ⟨7, 114044, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39457. -/
noncomputable def v39457 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 21 ⟨7, 114044, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39458. -/
noncomputable def v39458 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 22 ⟨7, 114044, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39459. -/
noncomputable def v39459 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 23 ⟨7, 114044, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39460. -/
noncomputable def v39460 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 24 ⟨7, 114044, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39461. -/
noncomputable def v39461 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 25 ⟨7, 114044, 4, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39462. -/
noncomputable def v39462 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 26 ⟨7, 114044, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39463. -/
noncomputable def v39463 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 27 ⟨7, 114044, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39464. -/
noncomputable def v39464 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 28 ⟨7, 114044, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39465. -/
noncomputable def v39465 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 29 ⟨7, 114044, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39466. -/
noncomputable def v39466 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 30 ⟨7, 114044, 4, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39467. -/
noncomputable def v39467 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 31 ⟨7, 114044, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39468. -/
noncomputable def v39468 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 32 ⟨7, 114044, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39469. -/
noncomputable def v39469 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 33 ⟨7, 114044, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39470. -/
noncomputable def v39470 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 34 ⟨7, 114044, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39471. -/
noncomputable def v39471 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 35 ⟨7, 114044, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39472. -/
noncomputable def v39472 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 36 ⟨7, 114044, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39473. -/
noncomputable def v39473 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 37 ⟨7, 114044, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39474. -/
noncomputable def v39474 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 38 ⟨7, 114044, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39475. -/
noncomputable def v39475 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 39 ⟨7, 114044, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39476. -/
noncomputable def v39476 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 40 ⟨7, 114044, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39477. -/
noncomputable def v39477 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 41 ⟨7, 114044, 5, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39478. -/
noncomputable def v39478 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 42 ⟨7, 114044, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39479. -/
noncomputable def v39479 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 43 ⟨7, 114044, 6, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39480. -/
noncomputable def v39480 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 44 ⟨7, 114044, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39481. -/
noncomputable def v39481 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 45 ⟨7, 114044, 6, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39482. -/
noncomputable def v39482 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 46 ⟨7, 114044, 6, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39483. -/
noncomputable def v39483 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 47 ⟨7, 114044, 6, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39484. -/
noncomputable def v39484 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 48 ⟨7, 114044, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39485. -/
noncomputable def v39485 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 49 ⟨7, 114044, 6, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39486. -/
noncomputable def v39486 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 50 ⟨7, 114044, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39487. -/
noncomputable def v39487 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 51 ⟨7, 114044, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39488. -/
noncomputable def v39488 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 52 ⟨7, 114044, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39489. -/
noncomputable def v39489 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 53 ⟨7, 114044, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39490. -/
noncomputable def v39490 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 54 ⟨7, 114044, 8, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39491. -/
noncomputable def v39491 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 55 ⟨7, 114044, 8, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39492. -/
noncomputable def v39492 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 56 ⟨7, 114044, 8, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39493. -/
noncomputable def v39493 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 57 ⟨7, 114044, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39494. -/
noncomputable def v39494 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 58 ⟨7, 114044, 10, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39495. -/
noncomputable def v39495 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 59 ⟨7, 114044, 10, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39496. -/
noncomputable def v39496 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 60 ⟨7, 114044, 10, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39497. -/
noncomputable def v39497 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 61 ⟨7, 114044, 10, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39498. -/
noncomputable def v39498 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 62 ⟨7, 114044, 10, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39499. -/
noncomputable def v39499 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 63 ⟨7, 114044, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39500. -/
noncomputable def v39500 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 64 ⟨7, 114044, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39501. -/
noncomputable def v39501 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 65 ⟨7, 114044, 11, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39502. -/
noncomputable def v39502 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 66 ⟨7, 114044, 11, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39503. -/
noncomputable def v39503 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 67 ⟨7, 114044, 11, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39504. -/
noncomputable def v39504 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 68 ⟨7, 114044, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39505. -/
noncomputable def v39505 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 69 ⟨7, 114044, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39506. -/
noncomputable def v39506 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 70 ⟨7, 114044, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39507. -/
noncomputable def v39507 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 71 ⟨7, 114044, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39508. -/
noncomputable def v39508 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 72 ⟨7, 114044, 13, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39509. -/
noncomputable def v39509 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 73 ⟨7, 114044, 13, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39510. -/
noncomputable def v39510 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 74 ⟨7, 114044, 13, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39511. -/
noncomputable def v39511 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 75 ⟨7, 114044, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39512. -/
noncomputable def v39512 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 76 ⟨7, 114044, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39513. -/
noncomputable def v39513 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114044 group7_114044_valid 77 ⟨7, 114044, 16, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 114045. -/
noncomputable def group7Mask114045 : List PatternKey := [⟨7, 114045, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 114045, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114045, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114045, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114045, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114045, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114045, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114045, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114045, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114045, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114045, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114045, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114045, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114045, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114045, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114045, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114045, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114045, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114045, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114045, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114045, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114045, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114045, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114045, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114045, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114045, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114045, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114045, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114045, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114045, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114045, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114045, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114045, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114045, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114045, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114045, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114045, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114045, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114045, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114045, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114045, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114045, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114045, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114045, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114045, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114045, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_114045_valid : ∀ k ∈ group7Mask114045, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (114045 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 39514. -/
noncomputable def v39514 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 0 ⟨7, 114045, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39515. -/
noncomputable def v39515 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 1 ⟨7, 114045, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39516. -/
noncomputable def v39516 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 2 ⟨7, 114045, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39517. -/
noncomputable def v39517 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 3 ⟨7, 114045, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39518. -/
noncomputable def v39518 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 4 ⟨7, 114045, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39519. -/
noncomputable def v39519 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 5 ⟨7, 114045, 0, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39520. -/
noncomputable def v39520 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 6 ⟨7, 114045, 0, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39521. -/
noncomputable def v39521 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 7 ⟨7, 114045, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39522. -/
noncomputable def v39522 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 8 ⟨7, 114045, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39523. -/
noncomputable def v39523 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 9 ⟨7, 114045, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39524. -/
noncomputable def v39524 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 10 ⟨7, 114045, 0, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39525. -/
noncomputable def v39525 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 11 ⟨7, 114045, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39526. -/
noncomputable def v39526 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 12 ⟨7, 114045, 0, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39527. -/
noncomputable def v39527 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 13 ⟨7, 114045, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39528. -/
noncomputable def v39528 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 14 ⟨7, 114045, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39529. -/
noncomputable def v39529 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 15 ⟨7, 114045, 2, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39530. -/
noncomputable def v39530 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 16 ⟨7, 114045, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39531. -/
noncomputable def v39531 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 17 ⟨7, 114045, 2, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39532. -/
noncomputable def v39532 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 18 ⟨7, 114045, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39533. -/
noncomputable def v39533 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 19 ⟨7, 114045, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39534. -/
noncomputable def v39534 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 20 ⟨7, 114045, 2, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39535. -/
noncomputable def v39535 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 21 ⟨7, 114045, 2, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39536. -/
noncomputable def v39536 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 22 ⟨7, 114045, 2, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39537. -/
noncomputable def v39537 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 23 ⟨7, 114045, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39538. -/
noncomputable def v39538 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 24 ⟨7, 114045, 2, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39539. -/
noncomputable def v39539 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 25 ⟨7, 114045, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39540. -/
noncomputable def v39540 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 26 ⟨7, 114045, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39541. -/
noncomputable def v39541 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 27 ⟨7, 114045, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39542. -/
noncomputable def v39542 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 28 ⟨7, 114045, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39543. -/
noncomputable def v39543 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 29 ⟨7, 114045, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39544. -/
noncomputable def v39544 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 30 ⟨7, 114045, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39545. -/
noncomputable def v39545 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 31 ⟨7, 114045, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39546. -/
noncomputable def v39546 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 32 ⟨7, 114045, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39547. -/
noncomputable def v39547 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 33 ⟨7, 114045, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39548. -/
noncomputable def v39548 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 34 ⟨7, 114045, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39549. -/
noncomputable def v39549 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 35 ⟨7, 114045, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39550. -/
noncomputable def v39550 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 36 ⟨7, 114045, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39551. -/
noncomputable def v39551 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 37 ⟨7, 114045, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39552. -/
noncomputable def v39552 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 38 ⟨7, 114045, 4, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39553. -/
noncomputable def v39553 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 39 ⟨7, 114045, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39554. -/
noncomputable def v39554 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 40 ⟨7, 114045, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39555. -/
noncomputable def v39555 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 41 ⟨7, 114045, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39556. -/
noncomputable def v39556 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 42 ⟨7, 114045, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39557. -/
noncomputable def v39557 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 43 ⟨7, 114045, 4, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39558. -/
noncomputable def v39558 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 44 ⟨7, 114045, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39559. -/
noncomputable def v39559 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 45 ⟨7, 114045, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39560. -/
noncomputable def v39560 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 46 ⟨7, 114045, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39561. -/
noncomputable def v39561 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 47 ⟨7, 114045, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39562. -/
noncomputable def v39562 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 48 ⟨7, 114045, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39563. -/
noncomputable def v39563 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 49 ⟨7, 114045, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39564. -/
noncomputable def v39564 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 50 ⟨7, 114045, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39565. -/
noncomputable def v39565 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 51 ⟨7, 114045, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39566. -/
noncomputable def v39566 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 52 ⟨7, 114045, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39567. -/
noncomputable def v39567 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 53 ⟨7, 114045, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39568. -/
noncomputable def v39568 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 54 ⟨7, 114045, 5, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39569. -/
noncomputable def v39569 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 55 ⟨7, 114045, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39570. -/
noncomputable def v39570 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 56 ⟨7, 114045, 6, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39571. -/
noncomputable def v39571 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 57 ⟨7, 114045, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39572. -/
noncomputable def v39572 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 58 ⟨7, 114045, 6, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39573. -/
noncomputable def v39573 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 59 ⟨7, 114045, 6, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39574. -/
noncomputable def v39574 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 60 ⟨7, 114045, 6, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39575. -/
noncomputable def v39575 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 61 ⟨7, 114045, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39576. -/
noncomputable def v39576 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 62 ⟨7, 114045, 6, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39577. -/
noncomputable def v39577 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 63 ⟨7, 114045, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39578. -/
noncomputable def v39578 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 64 ⟨7, 114045, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39579. -/
noncomputable def v39579 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 65 ⟨7, 114045, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39580. -/
noncomputable def v39580 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 66 ⟨7, 114045, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39581. -/
noncomputable def v39581 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 67 ⟨7, 114045, 8, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39582. -/
noncomputable def v39582 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 68 ⟨7, 114045, 8, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39583. -/
noncomputable def v39583 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 69 ⟨7, 114045, 8, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39584. -/
noncomputable def v39584 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 70 ⟨7, 114045, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39585. -/
noncomputable def v39585 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 71 ⟨7, 114045, 10, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39586. -/
noncomputable def v39586 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 72 ⟨7, 114045, 10, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39587. -/
noncomputable def v39587 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 73 ⟨7, 114045, 10, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39588. -/
noncomputable def v39588 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 74 ⟨7, 114045, 10, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39589. -/
noncomputable def v39589 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 75 ⟨7, 114045, 10, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39590. -/
noncomputable def v39590 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 76 ⟨7, 114045, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39591. -/
noncomputable def v39591 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 77 ⟨7, 114045, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39592. -/
noncomputable def v39592 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 78 ⟨7, 114045, 11, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39593. -/
noncomputable def v39593 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 79 ⟨7, 114045, 11, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39594. -/
noncomputable def v39594 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 80 ⟨7, 114045, 11, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39595. -/
noncomputable def v39595 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 81 ⟨7, 114045, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39596. -/
noncomputable def v39596 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 82 ⟨7, 114045, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39597. -/
noncomputable def v39597 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 83 ⟨7, 114045, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39598. -/
noncomputable def v39598 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 84 ⟨7, 114045, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39599. -/
noncomputable def v39599 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 85 ⟨7, 114045, 13, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39600. -/
noncomputable def v39600 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 86 ⟨7, 114045, 13, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39601. -/
noncomputable def v39601 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 87 ⟨7, 114045, 13, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39602. -/
noncomputable def v39602 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 88 ⟨7, 114045, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39603. -/
noncomputable def v39603 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 89 ⟨7, 114045, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39604. -/
noncomputable def v39604 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114045 group7_114045_valid 90 ⟨7, 114045, 16, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 114046. -/
noncomputable def group7Mask114046 : List PatternKey := [⟨7, 114046, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 114046, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114046, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114046, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114046, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114046, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114046, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114046, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114046, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114046, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114046, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114046, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114046, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114046, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114046, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114046, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114046, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114046, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114046, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114046, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114046, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114046, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114046, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114046, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114046, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114046, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114046, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114046, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114046, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114046, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114046, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114046, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114046, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114046, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114046, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114046, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114046, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114046, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114046, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114046, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114046, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114046, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114046, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114046, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114046, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114046, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_114046_valid : ∀ k ∈ group7Mask114046, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (114046 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 39605. -/
noncomputable def v39605 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 0 ⟨7, 114046, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39606. -/
noncomputable def v39606 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 1 ⟨7, 114046, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39607. -/
noncomputable def v39607 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 2 ⟨7, 114046, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39608. -/
noncomputable def v39608 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 3 ⟨7, 114046, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39609. -/
noncomputable def v39609 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 4 ⟨7, 114046, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39610. -/
noncomputable def v39610 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 5 ⟨7, 114046, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39611. -/
noncomputable def v39611 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 6 ⟨7, 114046, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39612. -/
noncomputable def v39612 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 7 ⟨7, 114046, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39613. -/
noncomputable def v39613 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 8 ⟨7, 114046, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39614. -/
noncomputable def v39614 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 9 ⟨7, 114046, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39615. -/
noncomputable def v39615 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 10 ⟨7, 114046, 1, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39616. -/
noncomputable def v39616 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 11 ⟨7, 114046, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39617. -/
noncomputable def v39617 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 12 ⟨7, 114046, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39618. -/
noncomputable def v39618 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 13 ⟨7, 114046, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39619. -/
noncomputable def v39619 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 14 ⟨7, 114046, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39620. -/
noncomputable def v39620 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 15 ⟨7, 114046, 2, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39621. -/
noncomputable def v39621 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 16 ⟨7, 114046, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39622. -/
noncomputable def v39622 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 17 ⟨7, 114046, 2, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39623. -/
noncomputable def v39623 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 18 ⟨7, 114046, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39624. -/
noncomputable def v39624 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 19 ⟨7, 114046, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39625. -/
noncomputable def v39625 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 20 ⟨7, 114046, 2, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39626. -/
noncomputable def v39626 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 21 ⟨7, 114046, 2, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39627. -/
noncomputable def v39627 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 22 ⟨7, 114046, 2, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39628. -/
noncomputable def v39628 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 23 ⟨7, 114046, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39629. -/
noncomputable def v39629 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 24 ⟨7, 114046, 2, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39630. -/
noncomputable def v39630 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 25 ⟨7, 114046, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39631. -/
noncomputable def v39631 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 26 ⟨7, 114046, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39632. -/
noncomputable def v39632 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 27 ⟨7, 114046, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39633. -/
noncomputable def v39633 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 28 ⟨7, 114046, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39634. -/
noncomputable def v39634 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 29 ⟨7, 114046, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39635. -/
noncomputable def v39635 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 30 ⟨7, 114046, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39636. -/
noncomputable def v39636 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 31 ⟨7, 114046, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39637. -/
noncomputable def v39637 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 32 ⟨7, 114046, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39638. -/
noncomputable def v39638 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 33 ⟨7, 114046, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39639. -/
noncomputable def v39639 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 34 ⟨7, 114046, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39640. -/
noncomputable def v39640 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 35 ⟨7, 114046, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39641. -/
noncomputable def v39641 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 36 ⟨7, 114046, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39642. -/
noncomputable def v39642 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 37 ⟨7, 114046, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39643. -/
noncomputable def v39643 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 38 ⟨7, 114046, 4, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39644. -/
noncomputable def v39644 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 39 ⟨7, 114046, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39645. -/
noncomputable def v39645 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 40 ⟨7, 114046, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39646. -/
noncomputable def v39646 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 41 ⟨7, 114046, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39647. -/
noncomputable def v39647 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 42 ⟨7, 114046, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39648. -/
noncomputable def v39648 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 43 ⟨7, 114046, 4, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39649. -/
noncomputable def v39649 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 44 ⟨7, 114046, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39650. -/
noncomputable def v39650 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 45 ⟨7, 114046, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39651. -/
noncomputable def v39651 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 46 ⟨7, 114046, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39652. -/
noncomputable def v39652 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 47 ⟨7, 114046, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39653. -/
noncomputable def v39653 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 48 ⟨7, 114046, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39654. -/
noncomputable def v39654 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 49 ⟨7, 114046, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39655. -/
noncomputable def v39655 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 50 ⟨7, 114046, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39656. -/
noncomputable def v39656 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 51 ⟨7, 114046, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39657. -/
noncomputable def v39657 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 52 ⟨7, 114046, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39658. -/
noncomputable def v39658 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 53 ⟨7, 114046, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39659. -/
noncomputable def v39659 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 54 ⟨7, 114046, 5, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39660. -/
noncomputable def v39660 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 55 ⟨7, 114046, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39661. -/
noncomputable def v39661 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 56 ⟨7, 114046, 6, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39662. -/
noncomputable def v39662 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 57 ⟨7, 114046, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39663. -/
noncomputable def v39663 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 58 ⟨7, 114046, 6, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39664. -/
noncomputable def v39664 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 59 ⟨7, 114046, 6, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39665. -/
noncomputable def v39665 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 60 ⟨7, 114046, 6, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39666. -/
noncomputable def v39666 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 61 ⟨7, 114046, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39667. -/
noncomputable def v39667 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 62 ⟨7, 114046, 6, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39668. -/
noncomputable def v39668 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 63 ⟨7, 114046, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39669. -/
noncomputable def v39669 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 64 ⟨7, 114046, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39670. -/
noncomputable def v39670 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 65 ⟨7, 114046, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39671. -/
noncomputable def v39671 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 66 ⟨7, 114046, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39672. -/
noncomputable def v39672 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 67 ⟨7, 114046, 8, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39673. -/
noncomputable def v39673 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 68 ⟨7, 114046, 8, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39674. -/
noncomputable def v39674 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 69 ⟨7, 114046, 8, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39675. -/
noncomputable def v39675 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 70 ⟨7, 114046, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39676. -/
noncomputable def v39676 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 71 ⟨7, 114046, 10, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39677. -/
noncomputable def v39677 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 72 ⟨7, 114046, 10, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39678. -/
noncomputable def v39678 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 73 ⟨7, 114046, 10, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39679. -/
noncomputable def v39679 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 74 ⟨7, 114046, 10, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39680. -/
noncomputable def v39680 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 75 ⟨7, 114046, 10, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39681. -/
noncomputable def v39681 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 76 ⟨7, 114046, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39682. -/
noncomputable def v39682 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 77 ⟨7, 114046, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39683. -/
noncomputable def v39683 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 78 ⟨7, 114046, 11, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39684. -/
noncomputable def v39684 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 79 ⟨7, 114046, 11, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39685. -/
noncomputable def v39685 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 80 ⟨7, 114046, 11, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39686. -/
noncomputable def v39686 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 81 ⟨7, 114046, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39687. -/
noncomputable def v39687 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 82 ⟨7, 114046, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39688. -/
noncomputable def v39688 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 83 ⟨7, 114046, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39689. -/
noncomputable def v39689 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 84 ⟨7, 114046, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39690. -/
noncomputable def v39690 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 85 ⟨7, 114046, 13, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39691. -/
noncomputable def v39691 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 86 ⟨7, 114046, 13, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39692. -/
noncomputable def v39692 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 87 ⟨7, 114046, 13, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39693. -/
noncomputable def v39693 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 88 ⟨7, 114046, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39694. -/
noncomputable def v39694 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 89 ⟨7, 114046, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39695. -/
noncomputable def v39695 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114046 group7_114046_valid 90 ⟨7, 114046, 16, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
end EN.Certificate.SharedKeys
