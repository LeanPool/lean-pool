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
/-- The canonical keys on 7 active vertices and adjacency mask 128893. -/
noncomputable def group7Mask128893 : List PatternKey := [⟨7, 128893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 128893, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128893, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128893, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128893, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128893, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128893, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128893, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128893, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128893, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128893, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128893, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128893, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128893, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128893, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128893, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128893, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128893, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128893, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128893, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128893, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128893, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128893, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128893, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128893, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128893, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128893, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128893, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128893, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128893, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128893, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128893, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128893, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_128893_valid : ∀ k ∈ group7Mask128893, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (128893 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 42953. -/
noncomputable def v42953 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 0 ⟨7, 128893, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42954. -/
noncomputable def v42954 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 1 ⟨7, 128893, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42955. -/
noncomputable def v42955 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 2 ⟨7, 128893, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42956. -/
noncomputable def v42956 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 3 ⟨7, 128893, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42957. -/
noncomputable def v42957 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 4 ⟨7, 128893, 0, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42958. -/
noncomputable def v42958 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 5 ⟨7, 128893, 0, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42959. -/
noncomputable def v42959 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 6 ⟨7, 128893, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42960. -/
noncomputable def v42960 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 7 ⟨7, 128893, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42961. -/
noncomputable def v42961 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 8 ⟨7, 128893, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42962. -/
noncomputable def v42962 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 9 ⟨7, 128893, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42963. -/
noncomputable def v42963 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 10 ⟨7, 128893, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42964. -/
noncomputable def v42964 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 11 ⟨7, 128893, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42965. -/
noncomputable def v42965 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 12 ⟨7, 128893, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42966. -/
noncomputable def v42966 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 13 ⟨7, 128893, 2, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42967. -/
noncomputable def v42967 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 14 ⟨7, 128893, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42968. -/
noncomputable def v42968 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 15 ⟨7, 128893, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42969. -/
noncomputable def v42969 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 16 ⟨7, 128893, 2, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42970. -/
noncomputable def v42970 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 17 ⟨7, 128893, 2, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42971. -/
noncomputable def v42971 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 18 ⟨7, 128893, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42972. -/
noncomputable def v42972 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 19 ⟨7, 128893, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42973. -/
noncomputable def v42973 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 20 ⟨7, 128893, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42974. -/
noncomputable def v42974 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 21 ⟨7, 128893, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42975. -/
noncomputable def v42975 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 22 ⟨7, 128893, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42976. -/
noncomputable def v42976 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 23 ⟨7, 128893, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42977. -/
noncomputable def v42977 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 24 ⟨7, 128893, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42978. -/
noncomputable def v42978 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 25 ⟨7, 128893, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42979. -/
noncomputable def v42979 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 26 ⟨7, 128893, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42980. -/
noncomputable def v42980 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 27 ⟨7, 128893, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42981. -/
noncomputable def v42981 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 28 ⟨7, 128893, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42982. -/
noncomputable def v42982 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 29 ⟨7, 128893, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42983. -/
noncomputable def v42983 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 30 ⟨7, 128893, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42984. -/
noncomputable def v42984 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 31 ⟨7, 128893, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42985. -/
noncomputable def v42985 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 32 ⟨7, 128893, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42986. -/
noncomputable def v42986 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 33 ⟨7, 128893, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42987. -/
noncomputable def v42987 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 34 ⟨7, 128893, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42988. -/
noncomputable def v42988 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 35 ⟨7, 128893, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42989. -/
noncomputable def v42989 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 36 ⟨7, 128893, 5, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42990. -/
noncomputable def v42990 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 37 ⟨7, 128893, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42991. -/
noncomputable def v42991 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 38 ⟨7, 128893, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42992. -/
noncomputable def v42992 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 39 ⟨7, 128893, 6, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42993. -/
noncomputable def v42993 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 40 ⟨7, 128893, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42994. -/
noncomputable def v42994 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 41 ⟨7, 128893, 6, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42995. -/
noncomputable def v42995 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 42 ⟨7, 128893, 6, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42996. -/
noncomputable def v42996 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 43 ⟨7, 128893, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42997. -/
noncomputable def v42997 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 44 ⟨7, 128893, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42998. -/
noncomputable def v42998 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 45 ⟨7, 128893, 8, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42999. -/
noncomputable def v42999 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 46 ⟨7, 128893, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43000. -/
noncomputable def v43000 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 47 ⟨7, 128893, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43001. -/
noncomputable def v43001 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 48 ⟨7, 128893, 8, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43002. -/
noncomputable def v43002 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 49 ⟨7, 128893, 8, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43003. -/
noncomputable def v43003 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 50 ⟨7, 128893, 8, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43004. -/
noncomputable def v43004 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 51 ⟨7, 128893, 8, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43005. -/
noncomputable def v43005 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 52 ⟨7, 128893, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43006. -/
noncomputable def v43006 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 53 ⟨7, 128893, 10, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43007. -/
noncomputable def v43007 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 54 ⟨7, 128893, 10, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43008. -/
noncomputable def v43008 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 55 ⟨7, 128893, 10, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43009. -/
noncomputable def v43009 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 56 ⟨7, 128893, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43010. -/
noncomputable def v43010 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 57 ⟨7, 128893, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43011. -/
noncomputable def v43011 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 58 ⟨7, 128893, 12, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43012. -/
noncomputable def v43012 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 59 ⟨7, 128893, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43013. -/
noncomputable def v43013 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 60 ⟨7, 128893, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43014. -/
noncomputable def v43014 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 61 ⟨7, 128893, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43015. -/
noncomputable def v43015 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 62 ⟨7, 128893, 14, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43016. -/
noncomputable def v43016 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 63 ⟨7, 128893, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43017. -/
noncomputable def v43017 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128893 group7_128893_valid 64 ⟨7, 128893, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 128895. -/
noncomputable def group7Mask128895 : List PatternKey := [⟨7, 128895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 128895, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128895, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128895, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128895, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128895, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128895, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128895, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128895, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128895, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128895, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128895, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128895, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128895, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128895, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128895, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128895, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128895, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128895, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128895, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128895, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128895, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128895, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128895, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128895, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_128895_valid : ∀ k ∈ group7Mask128895, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (128895 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 43018. -/
noncomputable def v43018 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128895 group7_128895_valid 0 ⟨7, 128895, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43019. -/
noncomputable def v43019 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128895 group7_128895_valid 1 ⟨7, 128895, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43020. -/
noncomputable def v43020 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128895 group7_128895_valid 2 ⟨7, 128895, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43021. -/
noncomputable def v43021 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128895 group7_128895_valid 3 ⟨7, 128895, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43022. -/
noncomputable def v43022 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128895 group7_128895_valid 4 ⟨7, 128895, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43023. -/
noncomputable def v43023 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128895 group7_128895_valid 5 ⟨7, 128895, 0, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43024. -/
noncomputable def v43024 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128895 group7_128895_valid 6 ⟨7, 128895, 0, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43025. -/
noncomputable def v43025 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128895 group7_128895_valid 7 ⟨7, 128895, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43026. -/
noncomputable def v43026 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128895 group7_128895_valid 8 ⟨7, 128895, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43027. -/
noncomputable def v43027 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128895 group7_128895_valid 9 ⟨7, 128895, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43028. -/
noncomputable def v43028 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128895 group7_128895_valid 10 ⟨7, 128895, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43029. -/
noncomputable def v43029 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128895 group7_128895_valid 11 ⟨7, 128895, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43030. -/
noncomputable def v43030 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128895 group7_128895_valid 12 ⟨7, 128895, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43031. -/
noncomputable def v43031 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128895 group7_128895_valid 13 ⟨7, 128895, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43032. -/
noncomputable def v43032 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128895 group7_128895_valid 14 ⟨7, 128895, 2, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43033. -/
noncomputable def v43033 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128895 group7_128895_valid 15 ⟨7, 128895, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43034. -/
noncomputable def v43034 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128895 group7_128895_valid 16 ⟨7, 128895, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43035. -/
noncomputable def v43035 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128895 group7_128895_valid 17 ⟨7, 128895, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43036. -/
noncomputable def v43036 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128895 group7_128895_valid 18 ⟨7, 128895, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43037. -/
noncomputable def v43037 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128895 group7_128895_valid 19 ⟨7, 128895, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43038. -/
noncomputable def v43038 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128895 group7_128895_valid 20 ⟨7, 128895, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43039. -/
noncomputable def v43039 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128895 group7_128895_valid 21 ⟨7, 128895, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43040. -/
noncomputable def v43040 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128895 group7_128895_valid 22 ⟨7, 128895, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43041. -/
noncomputable def v43041 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128895 group7_128895_valid 23 ⟨7, 128895, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43042. -/
noncomputable def v43042 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128895 group7_128895_valid 24 ⟨7, 128895, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43043. -/
noncomputable def v43043 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128895 group7_128895_valid 25 ⟨7, 128895, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43044. -/
noncomputable def v43044 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128895 group7_128895_valid 26 ⟨7, 128895, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43045. -/
noncomputable def v43045 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128895 group7_128895_valid 27 ⟨7, 128895, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43046. -/
noncomputable def v43046 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128895 group7_128895_valid 28 ⟨7, 128895, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43047. -/
noncomputable def v43047 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128895 group7_128895_valid 29 ⟨7, 128895, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43048. -/
noncomputable def v43048 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128895 group7_128895_valid 30 ⟨7, 128895, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43049. -/
noncomputable def v43049 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128895 group7_128895_valid 31 ⟨7, 128895, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43050. -/
noncomputable def v43050 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128895 group7_128895_valid 32 ⟨7, 128895, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43051. -/
noncomputable def v43051 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128895 group7_128895_valid 33 ⟨7, 128895, 6, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43052. -/
noncomputable def v43052 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128895 group7_128895_valid 34 ⟨7, 128895, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43053. -/
noncomputable def v43053 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128895 group7_128895_valid 35 ⟨7, 128895, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43054. -/
noncomputable def v43054 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128895 group7_128895_valid 36 ⟨7, 128895, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43055. -/
noncomputable def v43055 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128895 group7_128895_valid 37 ⟨7, 128895, 8, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43056. -/
noncomputable def v43056 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128895 group7_128895_valid 38 ⟨7, 128895, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43057. -/
noncomputable def v43057 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128895 group7_128895_valid 39 ⟨7, 128895, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43058. -/
noncomputable def v43058 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128895 group7_128895_valid 40 ⟨7, 128895, 8, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43059. -/
noncomputable def v43059 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128895 group7_128895_valid 41 ⟨7, 128895, 8, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43060. -/
noncomputable def v43060 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128895 group7_128895_valid 42 ⟨7, 128895, 8, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43061. -/
noncomputable def v43061 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128895 group7_128895_valid 43 ⟨7, 128895, 8, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43062. -/
noncomputable def v43062 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128895 group7_128895_valid 44 ⟨7, 128895, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43063. -/
noncomputable def v43063 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128895 group7_128895_valid 45 ⟨7, 128895, 10, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43064. -/
noncomputable def v43064 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128895 group7_128895_valid 46 ⟨7, 128895, 10, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43065. -/
noncomputable def v43065 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128895 group7_128895_valid 47 ⟨7, 128895, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43066. -/
noncomputable def v43066 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128895 group7_128895_valid 48 ⟨7, 128895, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 128956. -/
noncomputable def group7Mask128956 : List PatternKey := [⟨7, 128956, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 128956, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128956, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128956, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128956, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128956, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128956, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128956, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128956, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128956, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128956, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128956, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128956, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128956, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128956, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128956, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128956, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128956, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128956, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128956, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_128956_valid : ∀ k ∈ group7Mask128956, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (128956 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 43067. -/
noncomputable def v43067 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128956 group7_128956_valid 0 ⟨7, 128956, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43068. -/
noncomputable def v43068 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128956 group7_128956_valid 1 ⟨7, 128956, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43069. -/
noncomputable def v43069 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128956 group7_128956_valid 2 ⟨7, 128956, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43070. -/
noncomputable def v43070 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128956 group7_128956_valid 3 ⟨7, 128956, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43071. -/
noncomputable def v43071 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128956 group7_128956_valid 4 ⟨7, 128956, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43072. -/
noncomputable def v43072 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128956 group7_128956_valid 5 ⟨7, 128956, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43073. -/
noncomputable def v43073 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128956 group7_128956_valid 6 ⟨7, 128956, 2, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43074. -/
noncomputable def v43074 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128956 group7_128956_valid 7 ⟨7, 128956, 2, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43075. -/
noncomputable def v43075 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128956 group7_128956_valid 8 ⟨7, 128956, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43076. -/
noncomputable def v43076 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128956 group7_128956_valid 9 ⟨7, 128956, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43077. -/
noncomputable def v43077 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128956 group7_128956_valid 10 ⟨7, 128956, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43078. -/
noncomputable def v43078 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128956 group7_128956_valid 11 ⟨7, 128956, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43079. -/
noncomputable def v43079 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128956 group7_128956_valid 12 ⟨7, 128956, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43080. -/
noncomputable def v43080 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128956 group7_128956_valid 13 ⟨7, 128956, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43081. -/
noncomputable def v43081 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128956 group7_128956_valid 14 ⟨7, 128956, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43082. -/
noncomputable def v43082 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128956 group7_128956_valid 15 ⟨7, 128956, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43083. -/
noncomputable def v43083 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128956 group7_128956_valid 16 ⟨7, 128956, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43084. -/
noncomputable def v43084 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128956 group7_128956_valid 17 ⟨7, 128956, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43085. -/
noncomputable def v43085 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128956 group7_128956_valid 18 ⟨7, 128956, 5, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43086. -/
noncomputable def v43086 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128956 group7_128956_valid 19 ⟨7, 128956, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 128957. -/
noncomputable def group7Mask128957 : List PatternKey := [⟨7, 128957, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 128957, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128957, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128957, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128957, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128957, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128957, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128957, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128957, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128957, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128957, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128957, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128957, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128957, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128957, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128957, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128957, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128957, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128957, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128957, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128957, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128957, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128957, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128957, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128957, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128957, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128957, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128957, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128957, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128957, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128957, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128957, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128957, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128957, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128957, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128957, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128957, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128957, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128957, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128957, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128957, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_128957_valid : ∀ k ∈ group7Mask128957, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (128957 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 43087. -/
noncomputable def v43087 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128957 group7_128957_valid 0 ⟨7, 128957, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43088. -/
noncomputable def v43088 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128957 group7_128957_valid 1 ⟨7, 128957, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43089. -/
noncomputable def v43089 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128957 group7_128957_valid 2 ⟨7, 128957, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43090. -/
noncomputable def v43090 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128957 group7_128957_valid 3 ⟨7, 128957, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43091. -/
noncomputable def v43091 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128957 group7_128957_valid 4 ⟨7, 128957, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43092. -/
noncomputable def v43092 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128957 group7_128957_valid 5 ⟨7, 128957, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43093. -/
noncomputable def v43093 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128957 group7_128957_valid 6 ⟨7, 128957, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43094. -/
noncomputable def v43094 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128957 group7_128957_valid 7 ⟨7, 128957, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43095. -/
noncomputable def v43095 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128957 group7_128957_valid 8 ⟨7, 128957, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43096. -/
noncomputable def v43096 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128957 group7_128957_valid 9 ⟨7, 128957, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43097. -/
noncomputable def v43097 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128957 group7_128957_valid 10 ⟨7, 128957, 2, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43098. -/
noncomputable def v43098 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128957 group7_128957_valid 11 ⟨7, 128957, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43099. -/
noncomputable def v43099 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128957 group7_128957_valid 12 ⟨7, 128957, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43100. -/
noncomputable def v43100 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128957 group7_128957_valid 13 ⟨7, 128957, 2, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43101. -/
noncomputable def v43101 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128957 group7_128957_valid 14 ⟨7, 128957, 2, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43102. -/
noncomputable def v43102 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128957 group7_128957_valid 15 ⟨7, 128957, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43103. -/
noncomputable def v43103 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128957 group7_128957_valid 16 ⟨7, 128957, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43104. -/
noncomputable def v43104 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128957 group7_128957_valid 17 ⟨7, 128957, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43105. -/
noncomputable def v43105 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128957 group7_128957_valid 18 ⟨7, 128957, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43106. -/
noncomputable def v43106 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128957 group7_128957_valid 19 ⟨7, 128957, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43107. -/
noncomputable def v43107 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128957 group7_128957_valid 20 ⟨7, 128957, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43108. -/
noncomputable def v43108 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128957 group7_128957_valid 21 ⟨7, 128957, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43109. -/
noncomputable def v43109 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128957 group7_128957_valid 22 ⟨7, 128957, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43110. -/
noncomputable def v43110 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128957 group7_128957_valid 23 ⟨7, 128957, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43111. -/
noncomputable def v43111 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128957 group7_128957_valid 24 ⟨7, 128957, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43112. -/
noncomputable def v43112 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128957 group7_128957_valid 25 ⟨7, 128957, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43113. -/
noncomputable def v43113 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128957 group7_128957_valid 26 ⟨7, 128957, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43114. -/
noncomputable def v43114 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128957 group7_128957_valid 27 ⟨7, 128957, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43115. -/
noncomputable def v43115 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128957 group7_128957_valid 28 ⟨7, 128957, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43116. -/
noncomputable def v43116 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128957 group7_128957_valid 29 ⟨7, 128957, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43117. -/
noncomputable def v43117 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128957 group7_128957_valid 30 ⟨7, 128957, 5, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43118. -/
noncomputable def v43118 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128957 group7_128957_valid 31 ⟨7, 128957, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43119. -/
noncomputable def v43119 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128957 group7_128957_valid 32 ⟨7, 128957, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43120. -/
noncomputable def v43120 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128957 group7_128957_valid 33 ⟨7, 128957, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43121. -/
noncomputable def v43121 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128957 group7_128957_valid 34 ⟨7, 128957, 12, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43122. -/
noncomputable def v43122 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128957 group7_128957_valid 35 ⟨7, 128957, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43123. -/
noncomputable def v43123 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128957 group7_128957_valid 36 ⟨7, 128957, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43124. -/
noncomputable def v43124 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128957 group7_128957_valid 37 ⟨7, 128957, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43125. -/
noncomputable def v43125 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128957 group7_128957_valid 38 ⟨7, 128957, 14, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43126. -/
noncomputable def v43126 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128957 group7_128957_valid 39 ⟨7, 128957, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43127. -/
noncomputable def v43127 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128957 group7_128957_valid 40 ⟨7, 128957, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 128958. -/
noncomputable def group7Mask128958 : List PatternKey := [⟨7, 128958, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 128958, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128958, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128958, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128958, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128958, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128958, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128958, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128958, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128958, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128958, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128958, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128958, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128958, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128958, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128958, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128958, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128958, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128958, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128958, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128958, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128958, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128958, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128958, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128958, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128958, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128958, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128958, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128958, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128958, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128958, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128958, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128958, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_128958_valid : ∀ k ∈ group7Mask128958, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (128958 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 43128. -/
noncomputable def v43128 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 0 ⟨7, 128958, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43129. -/
noncomputable def v43129 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 1 ⟨7, 128958, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43130. -/
noncomputable def v43130 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 2 ⟨7, 128958, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43131. -/
noncomputable def v43131 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 3 ⟨7, 128958, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43132. -/
noncomputable def v43132 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 4 ⟨7, 128958, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43133. -/
noncomputable def v43133 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 5 ⟨7, 128958, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43134. -/
noncomputable def v43134 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 6 ⟨7, 128958, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43135. -/
noncomputable def v43135 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 7 ⟨7, 128958, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43136. -/
noncomputable def v43136 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 8 ⟨7, 128958, 1, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43137. -/
noncomputable def v43137 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 9 ⟨7, 128958, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43138. -/
noncomputable def v43138 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 10 ⟨7, 128958, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43139. -/
noncomputable def v43139 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 11 ⟨7, 128958, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43140. -/
noncomputable def v43140 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 12 ⟨7, 128958, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43141. -/
noncomputable def v43141 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 13 ⟨7, 128958, 2, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43142. -/
noncomputable def v43142 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 14 ⟨7, 128958, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43143. -/
noncomputable def v43143 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 15 ⟨7, 128958, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43144. -/
noncomputable def v43144 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 16 ⟨7, 128958, 2, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43145. -/
noncomputable def v43145 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 17 ⟨7, 128958, 2, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43146. -/
noncomputable def v43146 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 18 ⟨7, 128958, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43147. -/
noncomputable def v43147 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 19 ⟨7, 128958, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43148. -/
noncomputable def v43148 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 20 ⟨7, 128958, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43149. -/
noncomputable def v43149 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 21 ⟨7, 128958, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43150. -/
noncomputable def v43150 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 22 ⟨7, 128958, 3, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43151. -/
noncomputable def v43151 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 23 ⟨7, 128958, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43152. -/
noncomputable def v43152 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 24 ⟨7, 128958, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43153. -/
noncomputable def v43153 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 25 ⟨7, 128958, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43154. -/
noncomputable def v43154 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 26 ⟨7, 128958, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43155. -/
noncomputable def v43155 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 27 ⟨7, 128958, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43156. -/
noncomputable def v43156 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 28 ⟨7, 128958, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43157. -/
noncomputable def v43157 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 29 ⟨7, 128958, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43158. -/
noncomputable def v43158 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 30 ⟨7, 128958, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43159. -/
noncomputable def v43159 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 31 ⟨7, 128958, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43160. -/
noncomputable def v43160 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 32 ⟨7, 128958, 5, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43161. -/
noncomputable def v43161 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 33 ⟨7, 128958, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43162. -/
noncomputable def v43162 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 34 ⟨7, 128958, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43163. -/
noncomputable def v43163 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 35 ⟨7, 128958, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43164. -/
noncomputable def v43164 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 36 ⟨7, 128958, 5, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43165. -/
noncomputable def v43165 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 37 ⟨7, 128958, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43166. -/
noncomputable def v43166 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 38 ⟨7, 128958, 7, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43167. -/
noncomputable def v43167 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 39 ⟨7, 128958, 7, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43168. -/
noncomputable def v43168 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 40 ⟨7, 128958, 7, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43169. -/
noncomputable def v43169 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 41 ⟨7, 128958, 7, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43170. -/
noncomputable def v43170 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 42 ⟨7, 128958, 7, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43171. -/
noncomputable def v43171 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 43 ⟨7, 128958, 7, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43172. -/
noncomputable def v43172 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 44 ⟨7, 128958, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43173. -/
noncomputable def v43173 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 45 ⟨7, 128958, 8, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43174. -/
noncomputable def v43174 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 46 ⟨7, 128958, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43175. -/
noncomputable def v43175 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 47 ⟨7, 128958, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43176. -/
noncomputable def v43176 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 48 ⟨7, 128958, 8, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43177. -/
noncomputable def v43177 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 49 ⟨7, 128958, 8, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43178. -/
noncomputable def v43178 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 50 ⟨7, 128958, 8, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43179. -/
noncomputable def v43179 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 51 ⟨7, 128958, 8, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43180. -/
noncomputable def v43180 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 52 ⟨7, 128958, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43181. -/
noncomputable def v43181 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 53 ⟨7, 128958, 10, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43182. -/
noncomputable def v43182 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 54 ⟨7, 128958, 10, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43183. -/
noncomputable def v43183 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 55 ⟨7, 128958, 10, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43184. -/
noncomputable def v43184 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 56 ⟨7, 128958, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43185. -/
noncomputable def v43185 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 57 ⟨7, 128958, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43186. -/
noncomputable def v43186 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 58 ⟨7, 128958, 12, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43187. -/
noncomputable def v43187 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 59 ⟨7, 128958, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43188. -/
noncomputable def v43188 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 60 ⟨7, 128958, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43189. -/
noncomputable def v43189 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 61 ⟨7, 128958, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43190. -/
noncomputable def v43190 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 62 ⟨7, 128958, 14, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43191. -/
noncomputable def v43191 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 63 ⟨7, 128958, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43192. -/
noncomputable def v43192 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128958 group7_128958_valid 64 ⟨7, 128958, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 128959. -/
noncomputable def group7Mask128959 : List PatternKey := [⟨7, 128959, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 128959, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128959, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128959, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128959, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128959, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128959, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128959, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128959, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128959, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128959, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128959, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128959, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128959, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128959, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128959, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128959, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128959, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128959, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128959, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128959, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128959, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128959, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128959, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128959, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128959, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128959, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128959, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128959, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128959, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128959, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128959, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128959, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128959, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128959, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128959, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128959, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128959, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128959, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_128959_valid : ∀ k ∈ group7Mask128959, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (128959 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 43193. -/
noncomputable def v43193 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 0 ⟨7, 128959, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43194. -/
noncomputable def v43194 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 1 ⟨7, 128959, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43195. -/
noncomputable def v43195 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 2 ⟨7, 128959, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43196. -/
noncomputable def v43196 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 3 ⟨7, 128959, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43197. -/
noncomputable def v43197 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 4 ⟨7, 128959, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43198. -/
noncomputable def v43198 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 5 ⟨7, 128959, 0, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43199. -/
noncomputable def v43199 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 6 ⟨7, 128959, 0, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43200. -/
noncomputable def v43200 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 7 ⟨7, 128959, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43201. -/
noncomputable def v43201 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 8 ⟨7, 128959, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43202. -/
noncomputable def v43202 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 9 ⟨7, 128959, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43203. -/
noncomputable def v43203 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 10 ⟨7, 128959, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43204. -/
noncomputable def v43204 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 11 ⟨7, 128959, 1, 1, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43205. -/
noncomputable def v43205 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 12 ⟨7, 128959, 1, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43206. -/
noncomputable def v43206 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 13 ⟨7, 128959, 1, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43207. -/
noncomputable def v43207 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 14 ⟨7, 128959, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43208. -/
noncomputable def v43208 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 15 ⟨7, 128959, 1, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43209. -/
noncomputable def v43209 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 16 ⟨7, 128959, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43210. -/
noncomputable def v43210 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 17 ⟨7, 128959, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43211. -/
noncomputable def v43211 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 18 ⟨7, 128959, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43212. -/
noncomputable def v43212 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 19 ⟨7, 128959, 1, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43213. -/
noncomputable def v43213 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 20 ⟨7, 128959, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43214. -/
noncomputable def v43214 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 21 ⟨7, 128959, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43215. -/
noncomputable def v43215 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 22 ⟨7, 128959, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43216. -/
noncomputable def v43216 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 23 ⟨7, 128959, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43217. -/
noncomputable def v43217 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 24 ⟨7, 128959, 2, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43218. -/
noncomputable def v43218 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 25 ⟨7, 128959, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43219. -/
noncomputable def v43219 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 26 ⟨7, 128959, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43220. -/
noncomputable def v43220 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 27 ⟨7, 128959, 2, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43221. -/
noncomputable def v43221 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 28 ⟨7, 128959, 2, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43222. -/
noncomputable def v43222 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 29 ⟨7, 128959, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43223. -/
noncomputable def v43223 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 30 ⟨7, 128959, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43224. -/
noncomputable def v43224 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 31 ⟨7, 128959, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43225. -/
noncomputable def v43225 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 32 ⟨7, 128959, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43226. -/
noncomputable def v43226 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 33 ⟨7, 128959, 3, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43227. -/
noncomputable def v43227 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 34 ⟨7, 128959, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43228. -/
noncomputable def v43228 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 35 ⟨7, 128959, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43229. -/
noncomputable def v43229 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 36 ⟨7, 128959, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43230. -/
noncomputable def v43230 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 37 ⟨7, 128959, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43231. -/
noncomputable def v43231 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 38 ⟨7, 128959, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43232. -/
noncomputable def v43232 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 39 ⟨7, 128959, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43233. -/
noncomputable def v43233 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 40 ⟨7, 128959, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43234. -/
noncomputable def v43234 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 41 ⟨7, 128959, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43235. -/
noncomputable def v43235 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 42 ⟨7, 128959, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43236. -/
noncomputable def v43236 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 43 ⟨7, 128959, 5, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43237. -/
noncomputable def v43237 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 44 ⟨7, 128959, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43238. -/
noncomputable def v43238 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 45 ⟨7, 128959, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43239. -/
noncomputable def v43239 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 46 ⟨7, 128959, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43240. -/
noncomputable def v43240 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 47 ⟨7, 128959, 5, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43241. -/
noncomputable def v43241 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 48 ⟨7, 128959, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43242. -/
noncomputable def v43242 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 49 ⟨7, 128959, 7, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43243. -/
noncomputable def v43243 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 50 ⟨7, 128959, 7, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43244. -/
noncomputable def v43244 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 51 ⟨7, 128959, 7, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43245. -/
noncomputable def v43245 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 52 ⟨7, 128959, 7, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43246. -/
noncomputable def v43246 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 53 ⟨7, 128959, 7, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43247. -/
noncomputable def v43247 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 54 ⟨7, 128959, 7, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43248. -/
noncomputable def v43248 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 55 ⟨7, 128959, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43249. -/
noncomputable def v43249 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 56 ⟨7, 128959, 8, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43250. -/
noncomputable def v43250 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 57 ⟨7, 128959, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43251. -/
noncomputable def v43251 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 58 ⟨7, 128959, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43252. -/
noncomputable def v43252 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 59 ⟨7, 128959, 8, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43253. -/
noncomputable def v43253 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 60 ⟨7, 128959, 8, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43254. -/
noncomputable def v43254 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 61 ⟨7, 128959, 8, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43255. -/
noncomputable def v43255 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 62 ⟨7, 128959, 8, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43256. -/
noncomputable def v43256 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 63 ⟨7, 128959, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43257. -/
noncomputable def v43257 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 64 ⟨7, 128959, 10, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43258. -/
noncomputable def v43258 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 65 ⟨7, 128959, 10, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43259. -/
noncomputable def v43259 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 66 ⟨7, 128959, 10, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43260. -/
noncomputable def v43260 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 67 ⟨7, 128959, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43261. -/
noncomputable def v43261 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 68 ⟨7, 128959, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43262. -/
noncomputable def v43262 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 69 ⟨7, 128959, 12, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43263. -/
noncomputable def v43263 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 70 ⟨7, 128959, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43264. -/
noncomputable def v43264 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 71 ⟨7, 128959, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43265. -/
noncomputable def v43265 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 72 ⟨7, 128959, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43266. -/
noncomputable def v43266 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 73 ⟨7, 128959, 14, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43267. -/
noncomputable def v43267 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 74 ⟨7, 128959, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43268. -/
noncomputable def v43268 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128959 group7_128959_valid 75 ⟨7, 128959, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 129022. -/
noncomputable def group7Mask129022 : List PatternKey := [⟨7, 129022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 129022, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    129022, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    129022, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    129022, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    129022, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    129022, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    129022, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    129022, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    129022, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    129022, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    129022, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    129022, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    129022, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    129022, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    129022, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    129022, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    129022, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    129022, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    129022, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    129022, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    129022, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    129022, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_129022_valid : ∀ k ∈ group7Mask129022, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (129022 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 43269. -/
noncomputable def v43269 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129022 group7_129022_valid 0 ⟨7, 129022, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43270. -/
noncomputable def v43270 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129022 group7_129022_valid 1 ⟨7, 129022, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43271. -/
noncomputable def v43271 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129022 group7_129022_valid 2 ⟨7, 129022, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43272. -/
noncomputable def v43272 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129022 group7_129022_valid 3 ⟨7, 129022, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43273. -/
noncomputable def v43273 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129022 group7_129022_valid 4 ⟨7, 129022, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43274. -/
noncomputable def v43274 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129022 group7_129022_valid 5 ⟨7, 129022, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43275. -/
noncomputable def v43275 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129022 group7_129022_valid 6 ⟨7, 129022, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43276. -/
noncomputable def v43276 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129022 group7_129022_valid 7 ⟨7, 129022, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43277. -/
noncomputable def v43277 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129022 group7_129022_valid 8 ⟨7, 129022, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43278. -/
noncomputable def v43278 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129022 group7_129022_valid 9 ⟨7, 129022, 1, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43279. -/
noncomputable def v43279 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129022 group7_129022_valid 10 ⟨7, 129022, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43280. -/
noncomputable def v43280 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129022 group7_129022_valid 11 ⟨7, 129022, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43281. -/
noncomputable def v43281 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129022 group7_129022_valid 12 ⟨7, 129022, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43282. -/
noncomputable def v43282 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129022 group7_129022_valid 13 ⟨7, 129022, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43283. -/
noncomputable def v43283 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129022 group7_129022_valid 14 ⟨7, 129022, 2, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43284. -/
noncomputable def v43284 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129022 group7_129022_valid 15 ⟨7, 129022, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43285. -/
noncomputable def v43285 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129022 group7_129022_valid 16 ⟨7, 129022, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43286. -/
noncomputable def v43286 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129022 group7_129022_valid 17 ⟨7, 129022, 2, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43287. -/
noncomputable def v43287 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129022 group7_129022_valid 18 ⟨7, 129022, 2, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43288. -/
noncomputable def v43288 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129022 group7_129022_valid 19 ⟨7, 129022, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43289. -/
noncomputable def v43289 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129022 group7_129022_valid 20 ⟨7, 129022, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43290. -/
noncomputable def v43290 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129022 group7_129022_valid 21 ⟨7, 129022, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43291. -/
noncomputable def v43291 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129022 group7_129022_valid 22 ⟨7, 129022, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43292. -/
noncomputable def v43292 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129022 group7_129022_valid 23 ⟨7, 129022, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43293. -/
noncomputable def v43293 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129022 group7_129022_valid 24 ⟨7, 129022, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43294. -/
noncomputable def v43294 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129022 group7_129022_valid 25 ⟨7, 129022, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43295. -/
noncomputable def v43295 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129022 group7_129022_valid 26 ⟨7, 129022, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43296. -/
noncomputable def v43296 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129022 group7_129022_valid 27 ⟨7, 129022, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43297. -/
noncomputable def v43297 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129022 group7_129022_valid 28 ⟨7, 129022, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43298. -/
noncomputable def v43298 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129022 group7_129022_valid 29 ⟨7, 129022, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43299. -/
noncomputable def v43299 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129022 group7_129022_valid 30 ⟨7, 129022, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43300. -/
noncomputable def v43300 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129022 group7_129022_valid 31 ⟨7, 129022, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43301. -/
noncomputable def v43301 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129022 group7_129022_valid 32 ⟨7, 129022, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43302. -/
noncomputable def v43302 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129022 group7_129022_valid 33 ⟨7, 129022, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43303. -/
noncomputable def v43303 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129022 group7_129022_valid 34 ⟨7, 129022, 5, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43304. -/
noncomputable def v43304 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129022 group7_129022_valid 35 ⟨7, 129022, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43305. -/
noncomputable def v43305 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129022 group7_129022_valid 36 ⟨7, 129022, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43306. -/
noncomputable def v43306 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129022 group7_129022_valid 37 ⟨7, 129022, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43307. -/
noncomputable def v43307 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129022 group7_129022_valid 38 ⟨7, 129022, 12, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43308. -/
noncomputable def v43308 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129022 group7_129022_valid 39 ⟨7, 129022, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43309. -/
noncomputable def v43309 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129022 group7_129022_valid 40 ⟨7, 129022, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43310. -/
noncomputable def v43310 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129022 group7_129022_valid 41 ⟨7, 129022, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43311. -/
noncomputable def v43311 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129022 group7_129022_valid 42 ⟨7, 129022, 14, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43312. -/
noncomputable def v43312 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129022 group7_129022_valid 43 ⟨7, 129022, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43313. -/
noncomputable def v43313 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129022 group7_129022_valid 44 ⟨7, 129022, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 129023. -/
noncomputable def group7Mask129023 : List PatternKey := [⟨7, 129023, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 129023, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    129023, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    129023, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    129023, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    129023, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    129023, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    129023, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    129023, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    129023, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    129023, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    129023, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    129023, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    129023, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    129023, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    129023, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    129023, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    129023, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    129023, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    129023, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    129023, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    129023, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    129023, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    129023, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    129023, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    129023, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    129023, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_129023_valid : ∀ k ∈ group7Mask129023, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (129023 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 43314. -/
noncomputable def v43314 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129023 group7_129023_valid 0 ⟨7, 129023, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43315. -/
noncomputable def v43315 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129023 group7_129023_valid 1 ⟨7, 129023, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43316. -/
noncomputable def v43316 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129023 group7_129023_valid 2 ⟨7, 129023, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43317. -/
noncomputable def v43317 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129023 group7_129023_valid 3 ⟨7, 129023, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43318. -/
noncomputable def v43318 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129023 group7_129023_valid 4 ⟨7, 129023, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43319. -/
noncomputable def v43319 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129023 group7_129023_valid 5 ⟨7, 129023, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43320. -/
noncomputable def v43320 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129023 group7_129023_valid 6 ⟨7, 129023, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43321. -/
noncomputable def v43321 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129023 group7_129023_valid 7 ⟨7, 129023, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43322. -/
noncomputable def v43322 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129023 group7_129023_valid 8 ⟨7, 129023, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43323. -/
noncomputable def v43323 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129023 group7_129023_valid 9 ⟨7, 129023, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43324. -/
noncomputable def v43324 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129023 group7_129023_valid 10 ⟨7, 129023, 1, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43325. -/
noncomputable def v43325 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129023 group7_129023_valid 11 ⟨7, 129023, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43326. -/
noncomputable def v43326 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129023 group7_129023_valid 12 ⟨7, 129023, 1, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43327. -/
noncomputable def v43327 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129023 group7_129023_valid 13 ⟨7, 129023, 1, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43328. -/
noncomputable def v43328 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129023 group7_129023_valid 14 ⟨7, 129023, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43329. -/
noncomputable def v43329 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129023 group7_129023_valid 15 ⟨7, 129023, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43330. -/
noncomputable def v43330 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129023 group7_129023_valid 16 ⟨7, 129023, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43331. -/
noncomputable def v43331 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129023 group7_129023_valid 17 ⟨7, 129023, 1, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43332. -/
noncomputable def v43332 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129023 group7_129023_valid 18 ⟨7, 129023, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43333. -/
noncomputable def v43333 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129023 group7_129023_valid 19 ⟨7, 129023, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43334. -/
noncomputable def v43334 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129023 group7_129023_valid 20 ⟨7, 129023, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43335. -/
noncomputable def v43335 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129023 group7_129023_valid 21 ⟨7, 129023, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43336. -/
noncomputable def v43336 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129023 group7_129023_valid 22 ⟨7, 129023, 2, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43337. -/
noncomputable def v43337 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129023 group7_129023_valid 23 ⟨7, 129023, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43338. -/
noncomputable def v43338 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129023 group7_129023_valid 24 ⟨7, 129023, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43339. -/
noncomputable def v43339 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129023 group7_129023_valid 25 ⟨7, 129023, 2, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43340. -/
noncomputable def v43340 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129023 group7_129023_valid 26 ⟨7, 129023, 2, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43341. -/
noncomputable def v43341 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129023 group7_129023_valid 27 ⟨7, 129023, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43342. -/
noncomputable def v43342 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129023 group7_129023_valid 28 ⟨7, 129023, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43343. -/
noncomputable def v43343 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129023 group7_129023_valid 29 ⟨7, 129023, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43344. -/
noncomputable def v43344 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129023 group7_129023_valid 30 ⟨7, 129023, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43345. -/
noncomputable def v43345 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129023 group7_129023_valid 31 ⟨7, 129023, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43346. -/
noncomputable def v43346 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129023 group7_129023_valid 32 ⟨7, 129023, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43347. -/
noncomputable def v43347 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129023 group7_129023_valid 33 ⟨7, 129023, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43348. -/
noncomputable def v43348 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129023 group7_129023_valid 34 ⟨7, 129023, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43349. -/
noncomputable def v43349 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129023 group7_129023_valid 35 ⟨7, 129023, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43350. -/
noncomputable def v43350 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129023 group7_129023_valid 36 ⟨7, 129023, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43351. -/
noncomputable def v43351 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129023 group7_129023_valid 37 ⟨7, 129023, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43352. -/
noncomputable def v43352 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129023 group7_129023_valid 38 ⟨7, 129023, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43353. -/
noncomputable def v43353 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129023 group7_129023_valid 39 ⟨7, 129023, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43354. -/
noncomputable def v43354 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129023 group7_129023_valid 40 ⟨7, 129023, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43355. -/
noncomputable def v43355 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129023 group7_129023_valid 41 ⟨7, 129023, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43356. -/
noncomputable def v43356 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129023 group7_129023_valid 42 ⟨7, 129023, 5, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43357. -/
noncomputable def v43357 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129023 group7_129023_valid 43 ⟨7, 129023, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43358. -/
noncomputable def v43358 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129023 group7_129023_valid 44 ⟨7, 129023, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43359. -/
noncomputable def v43359 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129023 group7_129023_valid 45 ⟨7, 129023, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43360. -/
noncomputable def v43360 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129023 group7_129023_valid 46 ⟨7, 129023, 12, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43361. -/
noncomputable def v43361 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129023 group7_129023_valid 47 ⟨7, 129023, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43362. -/
noncomputable def v43362 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129023 group7_129023_valid 48 ⟨7, 129023, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43363. -/
noncomputable def v43363 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129023 group7_129023_valid 49 ⟨7, 129023, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43364. -/
noncomputable def v43364 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129023 group7_129023_valid 50 ⟨7, 129023, 14, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43365. -/
noncomputable def v43365 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129023 group7_129023_valid 51 ⟨7, 129023, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43366. -/
noncomputable def v43366 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask129023 group7_129023_valid 52 ⟨7, 129023, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 131004. -/
noncomputable def group7Mask131004 : List PatternKey := [⟨7, 131004, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 131004, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131004, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131004, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131004, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131004, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131004, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131004, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131004, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131004, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131004, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131004, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131004, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131004, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131004, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131004, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131004, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131004, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131004, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131004, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_131004_valid : ∀ k ∈ group7Mask131004, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (131004 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 43367. -/
noncomputable def v43367 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131004 group7_131004_valid 0 ⟨7, 131004, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43368. -/
noncomputable def v43368 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131004 group7_131004_valid 1 ⟨7, 131004, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43369. -/
noncomputable def v43369 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131004 group7_131004_valid 2 ⟨7, 131004, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43370. -/
noncomputable def v43370 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131004 group7_131004_valid 3 ⟨7, 131004, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43371. -/
noncomputable def v43371 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131004 group7_131004_valid 4 ⟨7, 131004, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43372. -/
noncomputable def v43372 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131004 group7_131004_valid 5 ⟨7, 131004, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43373. -/
noncomputable def v43373 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131004 group7_131004_valid 6 ⟨7, 131004, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43374. -/
noncomputable def v43374 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131004 group7_131004_valid 7 ⟨7, 131004, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43375. -/
noncomputable def v43375 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131004 group7_131004_valid 8 ⟨7, 131004, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43376. -/
noncomputable def v43376 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131004 group7_131004_valid 9 ⟨7, 131004, 3, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43377. -/
noncomputable def v43377 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131004 group7_131004_valid 10 ⟨7, 131004, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43378. -/
noncomputable def v43378 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131004 group7_131004_valid 11 ⟨7, 131004, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43379. -/
noncomputable def v43379 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131004 group7_131004_valid 12 ⟨7, 131004, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43380. -/
noncomputable def v43380 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131004 group7_131004_valid 13 ⟨7, 131004, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43381. -/
noncomputable def v43381 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131004 group7_131004_valid 14 ⟨7, 131004, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43382. -/
noncomputable def v43382 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131004 group7_131004_valid 15 ⟨7, 131004, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43383. -/
noncomputable def v43383 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131004 group7_131004_valid 16 ⟨7, 131004, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43384. -/
noncomputable def v43384 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131004 group7_131004_valid 17 ⟨7, 131004, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43385. -/
noncomputable def v43385 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131004 group7_131004_valid 18 ⟨7, 131004, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43386. -/
noncomputable def v43386 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131004 group7_131004_valid 19 ⟨7, 131004, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 131005. -/
noncomputable def group7Mask131005 : List PatternKey := [⟨7, 131005, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 131005, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131005, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131005, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131005, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131005, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131005, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131005, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131005, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131005, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131005, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131005, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131005, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131005, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131005, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131005, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131005, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131005, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131005, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131005, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131005, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131005, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131005, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131005, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131005, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_131005_valid : ∀ k ∈ group7Mask131005, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (131005 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 43387. -/
noncomputable def v43387 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131005 group7_131005_valid 0 ⟨7, 131005, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43388. -/
noncomputable def v43388 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131005 group7_131005_valid 1 ⟨7, 131005, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43389. -/
noncomputable def v43389 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131005 group7_131005_valid 2 ⟨7, 131005, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43390. -/
noncomputable def v43390 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131005 group7_131005_valid 3 ⟨7, 131005, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43391. -/
noncomputable def v43391 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131005 group7_131005_valid 4 ⟨7, 131005, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43392. -/
noncomputable def v43392 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131005 group7_131005_valid 5 ⟨7, 131005, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43393. -/
noncomputable def v43393 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131005 group7_131005_valid 6 ⟨7, 131005, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43394. -/
noncomputable def v43394 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131005 group7_131005_valid 7 ⟨7, 131005, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43395. -/
noncomputable def v43395 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131005 group7_131005_valid 8 ⟨7, 131005, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43396. -/
noncomputable def v43396 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131005 group7_131005_valid 9 ⟨7, 131005, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43397. -/
noncomputable def v43397 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131005 group7_131005_valid 10 ⟨7, 131005, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43398. -/
noncomputable def v43398 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131005 group7_131005_valid 11 ⟨7, 131005, 2, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43399. -/
noncomputable def v43399 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131005 group7_131005_valid 12 ⟨7, 131005, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43400. -/
noncomputable def v43400 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131005 group7_131005_valid 13 ⟨7, 131005, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43401. -/
noncomputable def v43401 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131005 group7_131005_valid 14 ⟨7, 131005, 2, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43402. -/
noncomputable def v43402 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131005 group7_131005_valid 15 ⟨7, 131005, 2, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43403. -/
noncomputable def v43403 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131005 group7_131005_valid 16 ⟨7, 131005, 2, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43404. -/
noncomputable def v43404 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131005 group7_131005_valid 17 ⟨7, 131005, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43405. -/
noncomputable def v43405 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131005 group7_131005_valid 18 ⟨7, 131005, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43406. -/
noncomputable def v43406 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131005 group7_131005_valid 19 ⟨7, 131005, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43407. -/
noncomputable def v43407 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131005 group7_131005_valid 20 ⟨7, 131005, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43408. -/
noncomputable def v43408 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131005 group7_131005_valid 21 ⟨7, 131005, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43409. -/
noncomputable def v43409 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131005 group7_131005_valid 22 ⟨7, 131005, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43410. -/
noncomputable def v43410 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131005 group7_131005_valid 23 ⟨7, 131005, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43411. -/
noncomputable def v43411 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131005 group7_131005_valid 24 ⟨7, 131005, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43412. -/
noncomputable def v43412 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131005 group7_131005_valid 25 ⟨7, 131005, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43413. -/
noncomputable def v43413 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131005 group7_131005_valid 26 ⟨7, 131005, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43414. -/
noncomputable def v43414 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131005 group7_131005_valid 27 ⟨7, 131005, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43415. -/
noncomputable def v43415 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131005 group7_131005_valid 28 ⟨7, 131005, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43416. -/
noncomputable def v43416 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131005 group7_131005_valid 29 ⟨7, 131005, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43417. -/
noncomputable def v43417 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131005 group7_131005_valid 30 ⟨7, 131005, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43418. -/
noncomputable def v43418 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131005 group7_131005_valid 31 ⟨7, 131005, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43419. -/
noncomputable def v43419 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131005 group7_131005_valid 32 ⟨7, 131005, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43420. -/
noncomputable def v43420 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131005 group7_131005_valid 33 ⟨7, 131005, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43421. -/
noncomputable def v43421 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131005 group7_131005_valid 34 ⟨7, 131005, 5, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43422. -/
noncomputable def v43422 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131005 group7_131005_valid 35 ⟨7, 131005, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43423. -/
noncomputable def v43423 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131005 group7_131005_valid 36 ⟨7, 131005, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43424. -/
noncomputable def v43424 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131005 group7_131005_valid 37 ⟨7, 131005, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43425. -/
noncomputable def v43425 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131005 group7_131005_valid 38 ⟨7, 131005, 11, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43426. -/
noncomputable def v43426 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131005 group7_131005_valid 39 ⟨7, 131005, 11, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43427. -/
noncomputable def v43427 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131005 group7_131005_valid 40 ⟨7, 131005, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43428. -/
noncomputable def v43428 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131005 group7_131005_valid 41 ⟨7, 131005, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43429. -/
noncomputable def v43429 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131005 group7_131005_valid 42 ⟨7, 131005, 12, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43430. -/
noncomputable def v43430 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131005 group7_131005_valid 43 ⟨7, 131005, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43431. -/
noncomputable def v43431 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131005 group7_131005_valid 44 ⟨7, 131005, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43432. -/
noncomputable def v43432 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131005 group7_131005_valid 45 ⟨7, 131005, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43433. -/
noncomputable def v43433 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131005 group7_131005_valid 46 ⟨7, 131005, 14, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43434. -/
noncomputable def v43434 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131005 group7_131005_valid 47 ⟨7, 131005, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43435. -/
noncomputable def v43435 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131005 group7_131005_valid 48 ⟨7, 131005, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 131007. -/
noncomputable def group7Mask131007 : List PatternKey := [⟨7, 131007, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 131007, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131007, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131007, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131007, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131007, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131007, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131007, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131007, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131007, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131007, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131007, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131007, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131007, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131007, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131007, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131007, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131007, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131007, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131007, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131007, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131007, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131007, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131007, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131007, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131007, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131007, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_131007_valid : ∀ k ∈ group7Mask131007, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (131007 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 43436. -/
noncomputable def v43436 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131007 group7_131007_valid 0 ⟨7, 131007, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43437. -/
noncomputable def v43437 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131007 group7_131007_valid 1 ⟨7, 131007, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43438. -/
noncomputable def v43438 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131007 group7_131007_valid 2 ⟨7, 131007, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43439. -/
noncomputable def v43439 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131007 group7_131007_valid 3 ⟨7, 131007, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43440. -/
noncomputable def v43440 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131007 group7_131007_valid 4 ⟨7, 131007, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43441. -/
noncomputable def v43441 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131007 group7_131007_valid 5 ⟨7, 131007, 0, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43442. -/
noncomputable def v43442 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131007 group7_131007_valid 6 ⟨7, 131007, 0, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43443. -/
noncomputable def v43443 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131007 group7_131007_valid 7 ⟨7, 131007, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43444. -/
noncomputable def v43444 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131007 group7_131007_valid 8 ⟨7, 131007, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43445. -/
noncomputable def v43445 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131007 group7_131007_valid 9 ⟨7, 131007, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43446. -/
noncomputable def v43446 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131007 group7_131007_valid 10 ⟨7, 131007, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43447. -/
noncomputable def v43447 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131007 group7_131007_valid 11 ⟨7, 131007, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43448. -/
noncomputable def v43448 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131007 group7_131007_valid 12 ⟨7, 131007, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43449. -/
noncomputable def v43449 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131007 group7_131007_valid 13 ⟨7, 131007, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43450. -/
noncomputable def v43450 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131007 group7_131007_valid 14 ⟨7, 131007, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43451. -/
noncomputable def v43451 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131007 group7_131007_valid 15 ⟨7, 131007, 2, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43452. -/
noncomputable def v43452 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131007 group7_131007_valid 16 ⟨7, 131007, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43453. -/
noncomputable def v43453 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131007 group7_131007_valid 17 ⟨7, 131007, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43454. -/
noncomputable def v43454 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131007 group7_131007_valid 18 ⟨7, 131007, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43455. -/
noncomputable def v43455 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131007 group7_131007_valid 19 ⟨7, 131007, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43456. -/
noncomputable def v43456 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131007 group7_131007_valid 20 ⟨7, 131007, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43457. -/
noncomputable def v43457 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131007 group7_131007_valid 21 ⟨7, 131007, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43458. -/
noncomputable def v43458 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131007 group7_131007_valid 22 ⟨7, 131007, 3, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43459. -/
noncomputable def v43459 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131007 group7_131007_valid 23 ⟨7, 131007, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43460. -/
noncomputable def v43460 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131007 group7_131007_valid 24 ⟨7, 131007, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43461. -/
noncomputable def v43461 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131007 group7_131007_valid 25 ⟨7, 131007, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43462. -/
noncomputable def v43462 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131007 group7_131007_valid 26 ⟨7, 131007, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43463. -/
noncomputable def v43463 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131007 group7_131007_valid 27 ⟨7, 131007, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43464. -/
noncomputable def v43464 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131007 group7_131007_valid 28 ⟨7, 131007, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43465. -/
noncomputable def v43465 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131007 group7_131007_valid 29 ⟨7, 131007, 5, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43466. -/
noncomputable def v43466 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131007 group7_131007_valid 30 ⟨7, 131007, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43467. -/
noncomputable def v43467 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131007 group7_131007_valid 31 ⟨7, 131007, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43468. -/
noncomputable def v43468 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131007 group7_131007_valid 32 ⟨7, 131007, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43469. -/
noncomputable def v43469 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131007 group7_131007_valid 33 ⟨7, 131007, 7, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43470. -/
noncomputable def v43470 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131007 group7_131007_valid 34 ⟨7, 131007, 7, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43471. -/
noncomputable def v43471 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131007 group7_131007_valid 35 ⟨7, 131007, 7, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43472. -/
noncomputable def v43472 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131007 group7_131007_valid 36 ⟨7, 131007, 7, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43473. -/
noncomputable def v43473 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131007 group7_131007_valid 37 ⟨7, 131007, 7, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43474. -/
noncomputable def v43474 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131007 group7_131007_valid 38 ⟨7, 131007, 7, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43475. -/
noncomputable def v43475 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131007 group7_131007_valid 39 ⟨7, 131007, 7, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43476. -/
noncomputable def v43476 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131007 group7_131007_valid 40 ⟨7, 131007, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43477. -/
noncomputable def v43477 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131007 group7_131007_valid 41 ⟨7, 131007, 8, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43478. -/
noncomputable def v43478 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131007 group7_131007_valid 42 ⟨7, 131007, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43479. -/
noncomputable def v43479 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131007 group7_131007_valid 43 ⟨7, 131007, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43480. -/
noncomputable def v43480 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131007 group7_131007_valid 44 ⟨7, 131007, 8, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43481. -/
noncomputable def v43481 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131007 group7_131007_valid 45 ⟨7, 131007, 8, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43482. -/
noncomputable def v43482 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131007 group7_131007_valid 46 ⟨7, 131007, 8, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43483. -/
noncomputable def v43483 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131007 group7_131007_valid 47 ⟨7, 131007, 8, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43484. -/
noncomputable def v43484 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131007 group7_131007_valid 48 ⟨7, 131007, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43485. -/
noncomputable def v43485 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131007 group7_131007_valid 49 ⟨7, 131007, 10, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43486. -/
noncomputable def v43486 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131007 group7_131007_valid 50 ⟨7, 131007, 10, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43487. -/
noncomputable def v43487 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131007 group7_131007_valid 51 ⟨7, 131007, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43488. -/
noncomputable def v43488 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131007 group7_131007_valid 52 ⟨7, 131007, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 131071. -/
noncomputable def group7Mask131071 : List PatternKey := [⟨7, 131071, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 131071, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131071, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131071, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131071, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131071, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131071, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131071, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131071, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131071, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131071, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131071, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131071, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131071, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131071, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131071, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131071, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131071, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131071, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131071, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131071, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131071, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131071, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131071, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131071, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131071, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    131071, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131071, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_131071_valid : ∀ k ∈ group7Mask131071, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (131071 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 43489. -/
noncomputable def v43489 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131071 group7_131071_valid 0 ⟨7, 131071, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43490. -/
noncomputable def v43490 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131071 group7_131071_valid 1 ⟨7, 131071, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43491. -/
noncomputable def v43491 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131071 group7_131071_valid 2 ⟨7, 131071, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43492. -/
noncomputable def v43492 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131071 group7_131071_valid 3 ⟨7, 131071, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43493. -/
noncomputable def v43493 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131071 group7_131071_valid 4 ⟨7, 131071, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43494. -/
noncomputable def v43494 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131071 group7_131071_valid 5 ⟨7, 131071, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43495. -/
noncomputable def v43495 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131071 group7_131071_valid 6 ⟨7, 131071, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43496. -/
noncomputable def v43496 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131071 group7_131071_valid 7 ⟨7, 131071, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43497. -/
noncomputable def v43497 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131071 group7_131071_valid 8 ⟨7, 131071, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43498. -/
noncomputable def v43498 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131071 group7_131071_valid 9 ⟨7, 131071, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43499. -/
noncomputable def v43499 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131071 group7_131071_valid 10 ⟨7, 131071, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43500. -/
noncomputable def v43500 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131071 group7_131071_valid 11 ⟨7, 131071, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43501. -/
noncomputable def v43501 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131071 group7_131071_valid 12 ⟨7, 131071, 2, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43502. -/
noncomputable def v43502 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131071 group7_131071_valid 13 ⟨7, 131071, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43503. -/
noncomputable def v43503 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131071 group7_131071_valid 14 ⟨7, 131071, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43504. -/
noncomputable def v43504 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131071 group7_131071_valid 15 ⟨7, 131071, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43505. -/
noncomputable def v43505 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131071 group7_131071_valid 16 ⟨7, 131071, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43506. -/
noncomputable def v43506 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131071 group7_131071_valid 17 ⟨7, 131071, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43507. -/
noncomputable def v43507 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131071 group7_131071_valid 18 ⟨7, 131071, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43508. -/
noncomputable def v43508 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131071 group7_131071_valid 19 ⟨7, 131071, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43509. -/
noncomputable def v43509 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131071 group7_131071_valid 20 ⟨7, 131071, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43510. -/
noncomputable def v43510 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131071 group7_131071_valid 21 ⟨7, 131071, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43511. -/
noncomputable def v43511 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131071 group7_131071_valid 22 ⟨7, 131071, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43512. -/
noncomputable def v43512 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131071 group7_131071_valid 23 ⟨7, 131071, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43513. -/
noncomputable def v43513 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131071 group7_131071_valid 24 ⟨7, 131071, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43514. -/
noncomputable def v43514 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131071 group7_131071_valid 25 ⟨7, 131071, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43515. -/
noncomputable def v43515 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131071 group7_131071_valid 26 ⟨7, 131071, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43516. -/
noncomputable def v43516 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131071 group7_131071_valid 27 ⟨7, 131071, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43517. -/
noncomputable def v43517 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask131071 group7_131071_valid 28 ⟨7, 131071, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 259903. -/
noncomputable def group7Mask259903 : List PatternKey := [⟨7, 259903, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 259903, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259903, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    259903, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259903, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    259903, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259903, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    259903, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_259903_valid : ∀ k ∈ group7Mask259903, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (259903 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 43518. -/
noncomputable def v43518 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259903 group7_259903_valid 0 ⟨7, 259903, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43519. -/
noncomputable def v43519 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259903 group7_259903_valid 1 ⟨7, 259903, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43520. -/
noncomputable def v43520 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259903 group7_259903_valid 2 ⟨7, 259903, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43521. -/
noncomputable def v43521 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259903 group7_259903_valid 3 ⟨7, 259903, 0, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43522. -/
noncomputable def v43522 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259903 group7_259903_valid 4 ⟨7, 259903, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43523. -/
noncomputable def v43523 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259903 group7_259903_valid 5 ⟨7, 259903, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43524. -/
noncomputable def v43524 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259903 group7_259903_valid 6 ⟨7, 259903, 8, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43525. -/
noncomputable def v43525 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259903 group7_259903_valid 7 ⟨7, 259903, 8, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 259963. -/
noncomputable def group7Mask259963 : List PatternKey := [⟨7, 259963, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 259963, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259963, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    259963, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259963, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    259963, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259963, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    259963, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259963, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    259963, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259963, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    259963, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259963, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_259963_valid : ∀ k ∈ group7Mask259963, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (259963 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 43526. -/
noncomputable def v43526 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259963 group7_259963_valid 0 ⟨7, 259963, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43527. -/
noncomputable def v43527 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259963 group7_259963_valid 1 ⟨7, 259963, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43528. -/
noncomputable def v43528 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259963 group7_259963_valid 2 ⟨7, 259963, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43529. -/
noncomputable def v43529 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259963 group7_259963_valid 3 ⟨7, 259963, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43530. -/
noncomputable def v43530 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259963 group7_259963_valid 4 ⟨7, 259963, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43531. -/
noncomputable def v43531 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259963 group7_259963_valid 5 ⟨7, 259963, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43532. -/
noncomputable def v43532 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259963 group7_259963_valid 6 ⟨7, 259963, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43533. -/
noncomputable def v43533 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259963 group7_259963_valid 7 ⟨7, 259963, 3, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43534. -/
noncomputable def v43534 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259963 group7_259963_valid 8 ⟨7, 259963, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43535. -/
noncomputable def v43535 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259963 group7_259963_valid 9 ⟨7, 259963, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43536. -/
noncomputable def v43536 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259963 group7_259963_valid 10 ⟨7, 259963, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43537. -/
noncomputable def v43537 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259963 group7_259963_valid 11 ⟨7, 259963, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43538. -/
noncomputable def v43538 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259963 group7_259963_valid 12 ⟨7, 259963, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 259964. -/
noncomputable def group7Mask259964 : List PatternKey := [⟨7, 259964, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 259964, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259964, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    259964, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259964, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    259964, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259964, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    259964, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259964, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    259964, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_259964_valid : ∀ k ∈ group7Mask259964, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (259964 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 43539. -/
noncomputable def v43539 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259964 group7_259964_valid 0 ⟨7, 259964, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43540. -/
noncomputable def v43540 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259964 group7_259964_valid 1 ⟨7, 259964, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43541. -/
noncomputable def v43541 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259964 group7_259964_valid 2 ⟨7, 259964, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43542. -/
noncomputable def v43542 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259964 group7_259964_valid 3 ⟨7, 259964, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43543. -/
noncomputable def v43543 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259964 group7_259964_valid 4 ⟨7, 259964, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43544. -/
noncomputable def v43544 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259964 group7_259964_valid 5 ⟨7, 259964, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43545. -/
noncomputable def v43545 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259964 group7_259964_valid 6 ⟨7, 259964, 3, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43546. -/
noncomputable def v43546 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259964 group7_259964_valid 7 ⟨7, 259964, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43547. -/
noncomputable def v43547 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259964 group7_259964_valid 8 ⟨7, 259964, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43548. -/
noncomputable def v43548 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259964 group7_259964_valid 9 ⟨7, 259964, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 259965. -/
noncomputable def group7Mask259965 : List PatternKey := [⟨7, 259965, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 259965, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259965, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    259965, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259965, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    259965, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259965, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    259965, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259965, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    259965, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259965, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    259965, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259965, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    259965, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259965, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    259965, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259965, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    259965, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259965, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    259965, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259965, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    259965, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_259965_valid : ∀ k ∈ group7Mask259965, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (259965 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 43549. -/
noncomputable def v43549 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259965 group7_259965_valid 0 ⟨7, 259965, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43550. -/
noncomputable def v43550 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259965 group7_259965_valid 1 ⟨7, 259965, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43551. -/
noncomputable def v43551 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259965 group7_259965_valid 2 ⟨7, 259965, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43552. -/
noncomputable def v43552 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259965 group7_259965_valid 3 ⟨7, 259965, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43553. -/
noncomputable def v43553 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259965 group7_259965_valid 4 ⟨7, 259965, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43554. -/
noncomputable def v43554 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259965 group7_259965_valid 5 ⟨7, 259965, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43555. -/
noncomputable def v43555 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259965 group7_259965_valid 6 ⟨7, 259965, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43556. -/
noncomputable def v43556 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259965 group7_259965_valid 7 ⟨7, 259965, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43557. -/
noncomputable def v43557 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259965 group7_259965_valid 8 ⟨7, 259965, 2, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43558. -/
noncomputable def v43558 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259965 group7_259965_valid 9 ⟨7, 259965, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43559. -/
noncomputable def v43559 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259965 group7_259965_valid 10 ⟨7, 259965, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43560. -/
noncomputable def v43560 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259965 group7_259965_valid 11 ⟨7, 259965, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43561. -/
noncomputable def v43561 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259965 group7_259965_valid 12 ⟨7, 259965, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43562. -/
noncomputable def v43562 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259965 group7_259965_valid 13 ⟨7, 259965, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43563. -/
noncomputable def v43563 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259965 group7_259965_valid 14 ⟨7, 259965, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43564. -/
noncomputable def v43564 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259965 group7_259965_valid 15 ⟨7, 259965, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43565. -/
noncomputable def v43565 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259965 group7_259965_valid 16 ⟨7, 259965, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43566. -/
noncomputable def v43566 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259965 group7_259965_valid 17 ⟨7, 259965, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43567. -/
noncomputable def v43567 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259965 group7_259965_valid 18 ⟨7, 259965, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43568. -/
noncomputable def v43568 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259965 group7_259965_valid 19 ⟨7, 259965, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43569. -/
noncomputable def v43569 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259965 group7_259965_valid 20 ⟨7, 259965, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43570. -/
noncomputable def v43570 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259965 group7_259965_valid 21 ⟨7, 259965, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 259967. -/
noncomputable def group7Mask259967 : List PatternKey := [⟨7, 259967, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 259967, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259967, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    259967, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259967, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    259967, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259967, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    259967, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259967, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    259967, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259967, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    259967, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259967, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    259967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259967, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    259967, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259967, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    259967, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259967, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    259967, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259967, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    259967, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259967, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    259967, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259967, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    259967, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259967, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    259967, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259967, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    259967, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259967, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_259967_valid : ∀ k ∈ group7Mask259967, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (259967 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 43571. -/
noncomputable def v43571 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259967 group7_259967_valid 0 ⟨7, 259967, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43572. -/
noncomputable def v43572 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259967 group7_259967_valid 1 ⟨7, 259967, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43573. -/
noncomputable def v43573 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259967 group7_259967_valid 2 ⟨7, 259967, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43574. -/
noncomputable def v43574 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259967 group7_259967_valid 3 ⟨7, 259967, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43575. -/
noncomputable def v43575 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259967 group7_259967_valid 4 ⟨7, 259967, 0, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43576. -/
noncomputable def v43576 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259967 group7_259967_valid 5 ⟨7, 259967, 0, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43577. -/
noncomputable def v43577 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259967 group7_259967_valid 6 ⟨7, 259967, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43578. -/
noncomputable def v43578 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259967 group7_259967_valid 7 ⟨7, 259967, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43579. -/
noncomputable def v43579 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259967 group7_259967_valid 8 ⟨7, 259967, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43580. -/
noncomputable def v43580 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259967 group7_259967_valid 9 ⟨7, 259967, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43581. -/
noncomputable def v43581 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259967 group7_259967_valid 10 ⟨7, 259967, 2, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43582. -/
noncomputable def v43582 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259967 group7_259967_valid 11 ⟨7, 259967, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43583. -/
noncomputable def v43583 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259967 group7_259967_valid 12 ⟨7, 259967, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43584. -/
noncomputable def v43584 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259967 group7_259967_valid 13 ⟨7, 259967, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43585. -/
noncomputable def v43585 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259967 group7_259967_valid 14 ⟨7, 259967, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43586. -/
noncomputable def v43586 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259967 group7_259967_valid 15 ⟨7, 259967, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43587. -/
noncomputable def v43587 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259967 group7_259967_valid 16 ⟨7, 259967, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43588. -/
noncomputable def v43588 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259967 group7_259967_valid 17 ⟨7, 259967, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43589. -/
noncomputable def v43589 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259967 group7_259967_valid 18 ⟨7, 259967, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43590. -/
noncomputable def v43590 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259967 group7_259967_valid 19 ⟨7, 259967, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43591. -/
noncomputable def v43591 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259967 group7_259967_valid 20 ⟨7, 259967, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43592. -/
noncomputable def v43592 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259967 group7_259967_valid 21 ⟨7, 259967, 6, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43593. -/
noncomputable def v43593 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259967 group7_259967_valid 22 ⟨7, 259967, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43594. -/
noncomputable def v43594 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259967 group7_259967_valid 23 ⟨7, 259967, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43595. -/
noncomputable def v43595 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259967 group7_259967_valid 24 ⟨7, 259967, 8, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43596. -/
noncomputable def v43596 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259967 group7_259967_valid 25 ⟨7, 259967, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43597. -/
noncomputable def v43597 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259967 group7_259967_valid 26 ⟨7, 259967, 8, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43598. -/
noncomputable def v43598 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259967 group7_259967_valid 27 ⟨7, 259967, 8, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43599. -/
noncomputable def v43599 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259967 group7_259967_valid 28 ⟨7, 259967, 8, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43600. -/
noncomputable def v43600 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259967 group7_259967_valid 29 ⟨7, 259967, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43601. -/
noncomputable def v43601 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask259967 group7_259967_valid 30 ⟨7, 259967, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 260094. -/
noncomputable def group7Mask260094 : List PatternKey := [⟨7, 260094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 260094, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 260094, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    260094, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 260094, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    260094, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 260094, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    260094, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 260094, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    260094, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 260094, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_260094_valid : ∀ k ∈ group7Mask260094, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (260094 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 43602. -/
noncomputable def v43602 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask260094 group7_260094_valid 0 ⟨7, 260094, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43603. -/
noncomputable def v43603 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask260094 group7_260094_valid 1 ⟨7, 260094, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43604. -/
noncomputable def v43604 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask260094 group7_260094_valid 2 ⟨7, 260094, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43605. -/
noncomputable def v43605 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask260094 group7_260094_valid 3 ⟨7, 260094, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43606. -/
noncomputable def v43606 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask260094 group7_260094_valid 4 ⟨7, 260094, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43607. -/
noncomputable def v43607 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask260094 group7_260094_valid 5 ⟨7, 260094, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43608. -/
noncomputable def v43608 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask260094 group7_260094_valid 6 ⟨7, 260094, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43609. -/
noncomputable def v43609 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask260094 group7_260094_valid 7 ⟨7, 260094, 3, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43610. -/
noncomputable def v43610 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask260094 group7_260094_valid 8 ⟨7, 260094, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43611. -/
noncomputable def v43611 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask260094 group7_260094_valid 9 ⟨7, 260094, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 43612. -/
noncomputable def v43612 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask260094 group7_260094_valid 10 ⟨7, 260094, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
end EN.Certificate.SharedKeys
