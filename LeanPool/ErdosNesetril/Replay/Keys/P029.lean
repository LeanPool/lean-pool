/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size7Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplaySevenTargets

/-! Certify the serialized canonical keys of the patterns used in the replay. -/

@[expose] public section

namespace EN.Certificate.SharedKeys
/-- The verified pattern and serialization equality for canonical key entry 15939. -/
noncomputable def v15939 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size7.keys63
    EN.Certificate.ReplayCatalogueKeys.Size7.keys63_valid 0 ⟨7, 63, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15940. -/
noncomputable def v15940 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size7.keys63
    EN.Certificate.ReplayCatalogueKeys.Size7.keys63_valid 1 ⟨7, 63, 0, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 125. -/
noncomputable def group7Mask125 : List PatternKey := [⟨7, 125, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    125, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 125, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 125, 2, 2,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 125, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 125, 2, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 125, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_125_valid : ∀ k ∈ group7Mask125, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (125 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 15941. -/
noncomputable def v15941 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask125 group7_125_valid 0 ⟨7, 125, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15942. -/
noncomputable def v15942 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask125 group7_125_valid 1 ⟨7, 125, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15943. -/
noncomputable def v15943 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask125 group7_125_valid 2 ⟨7, 125, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15944. -/
noncomputable def v15944 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask125 group7_125_valid 3 ⟨7, 125, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15945. -/
noncomputable def v15945 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask125 group7_125_valid 4 ⟨7, 125, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15946. -/
noncomputable def v15946 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask125 group7_125_valid 5 ⟨7, 125, 2, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15947. -/
noncomputable def v15947 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask125 group7_125_valid 6 ⟨7, 125, 6, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 127. -/
noncomputable def group7Mask127 : List PatternKey := [⟨7, 127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    127, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 127, 0, 6,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 127, 2, 3, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 127, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 127, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩
    ]
theorem group7_127_valid : ∀ k ∈ group7Mask127, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (127 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 15948. -/
noncomputable def v15948 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask127 group7_127_valid 0 ⟨7, 127, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15949. -/
noncomputable def v15949 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask127 group7_127_valid 1 ⟨7, 127, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15950. -/
noncomputable def v15950 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask127 group7_127_valid 2 ⟨7, 127, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15951. -/
noncomputable def v15951 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask127 group7_127_valid 3 ⟨7, 127, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15952. -/
noncomputable def v15952 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask127 group7_127_valid 4 ⟨7, 127, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15953. -/
noncomputable def v15953 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask127 group7_127_valid 5 ⟨7, 127, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15954. -/
noncomputable def v15954 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask127 group7_127_valid 6 ⟨7, 127, 2, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15955. -/
noncomputable def v15955 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask127 group7_127_valid 7 ⟨7, 127, 6, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 249. -/
noncomputable def group7Mask249 : List PatternKey := [⟨7, 249, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    249, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 249, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 249, 3, 3,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 249, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 249, 3, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 249, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 249, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩
    ]
theorem group7_249_valid : ∀ k ∈ group7Mask249, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (249 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 15956. -/
noncomputable def v15956 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask249 group7_249_valid 0 ⟨7, 249, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15957. -/
noncomputable def v15957 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask249 group7_249_valid 1 ⟨7, 249, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15958. -/
noncomputable def v15958 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask249 group7_249_valid 2 ⟨7, 249, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15959. -/
noncomputable def v15959 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask249 group7_249_valid 3 ⟨7, 249, 3, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15960. -/
noncomputable def v15960 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask249 group7_249_valid 4 ⟨7, 249, 3, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15961. -/
noncomputable def v15961 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask249 group7_249_valid 5 ⟨7, 249, 3, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15962. -/
noncomputable def v15962 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask249 group7_249_valid 6 ⟨7, 249, 6, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15963. -/
noncomputable def v15963 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask249 group7_249_valid 7 ⟨7, 249, 6, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 250. -/
noncomputable def group7Mask250 : List PatternKey := [⟨7, 250, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    250, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 250, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 250, 1, 7,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 250, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 250, 3, 4, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 250, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 250, 3, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 250, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 250, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 250,
    7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_250_valid : ∀ k ∈ group7Mask250, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (250 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 15964. -/
noncomputable def v15964 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask250 group7_250_valid 0 ⟨7, 250, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15965. -/
noncomputable def v15965 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask250 group7_250_valid 1 ⟨7, 250, 1, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15966. -/
noncomputable def v15966 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask250 group7_250_valid 2 ⟨7, 250, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15967. -/
noncomputable def v15967 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask250 group7_250_valid 3 ⟨7, 250, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15968. -/
noncomputable def v15968 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask250 group7_250_valid 4 ⟨7, 250, 3, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15969. -/
noncomputable def v15969 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask250 group7_250_valid 5 ⟨7, 250, 3, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15970. -/
noncomputable def v15970 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask250 group7_250_valid 6 ⟨7, 250, 3, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15971. -/
noncomputable def v15971 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask250 group7_250_valid 7 ⟨7, 250, 3, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15972. -/
noncomputable def v15972 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask250 group7_250_valid 8 ⟨7, 250, 6, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15973. -/
noncomputable def v15973 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask250 group7_250_valid 9 ⟨7, 250, 6, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15974. -/
noncomputable def v15974 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask250 group7_250_valid 10 ⟨7, 250, 7, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 251. -/
noncomputable def group7Mask251 : List PatternKey := [⟨7, 251, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    251, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 251, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 251, 0, 6,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 251, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 251, 1, 1, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 251, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 251, 1, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 251, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 251, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 251,
    3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 251, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 251, 3, 7, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 251, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 251, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 251, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_251_valid : ∀ k ∈ group7Mask251, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (251 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 15975. -/
noncomputable def v15975 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask251 group7_251_valid 0 ⟨7, 251, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15976. -/
noncomputable def v15976 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask251 group7_251_valid 1 ⟨7, 251, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15977. -/
noncomputable def v15977 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask251 group7_251_valid 2 ⟨7, 251, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15978. -/
noncomputable def v15978 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask251 group7_251_valid 3 ⟨7, 251, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15979. -/
noncomputable def v15979 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask251 group7_251_valid 4 ⟨7, 251, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15980. -/
noncomputable def v15980 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask251 group7_251_valid 5 ⟨7, 251, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15981. -/
noncomputable def v15981 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask251 group7_251_valid 6 ⟨7, 251, 1, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15982. -/
noncomputable def v15982 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask251 group7_251_valid 7 ⟨7, 251, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15983. -/
noncomputable def v15983 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask251 group7_251_valid 8 ⟨7, 251, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15984. -/
noncomputable def v15984 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask251 group7_251_valid 9 ⟨7, 251, 3, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15985. -/
noncomputable def v15985 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask251 group7_251_valid 10 ⟨7, 251, 3, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15986. -/
noncomputable def v15986 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask251 group7_251_valid 11 ⟨7, 251, 3, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15987. -/
noncomputable def v15987 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask251 group7_251_valid 12 ⟨7, 251, 3, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15988. -/
noncomputable def v15988 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask251 group7_251_valid 13 ⟨7, 251, 6, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15989. -/
noncomputable def v15989 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask251 group7_251_valid 14 ⟨7, 251, 6, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15990. -/
noncomputable def v15990 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask251 group7_251_valid 15 ⟨7, 251, 7, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 254. -/
noncomputable def group7Mask254 : List PatternKey := [⟨7, 254, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    254, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 254, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 254, 1, 6,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 254, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 254, 3, 3, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 254, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 254, 3, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 254, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 254, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_254_valid : ∀ k ∈ group7Mask254, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (254 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 15991. -/
noncomputable def v15991 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask254 group7_254_valid 0 ⟨7, 254, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15992. -/
noncomputable def v15992 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask254 group7_254_valid 1 ⟨7, 254, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15993. -/
noncomputable def v15993 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask254 group7_254_valid 2 ⟨7, 254, 1, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15994. -/
noncomputable def v15994 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask254 group7_254_valid 3 ⟨7, 254, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15995. -/
noncomputable def v15995 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask254 group7_254_valid 4 ⟨7, 254, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15996. -/
noncomputable def v15996 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask254 group7_254_valid 5 ⟨7, 254, 3, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15997. -/
noncomputable def v15997 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask254 group7_254_valid 6 ⟨7, 254, 3, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15998. -/
noncomputable def v15998 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask254 group7_254_valid 7 ⟨7, 254, 3, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15999. -/
noncomputable def v15999 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask254 group7_254_valid 8 ⟨7, 254, 6, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16000. -/
noncomputable def v16000 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask254 group7_254_valid 9 ⟨7, 254, 6, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 255. -/
noncomputable def group7Mask255 : List PatternKey := [⟨7, 255, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    255, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 255, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 255, 0, 6,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 255, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 255, 1, 2, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 255, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 255, 1, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 255, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 255, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 255,
    3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 255, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 255, 6, 6, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 255, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_255_valid : ∀ k ∈ group7Mask255, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (255 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 16001. -/
noncomputable def v16001 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask255 group7_255_valid 0 ⟨7, 255, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16002. -/
noncomputable def v16002 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask255 group7_255_valid 1 ⟨7, 255, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16003. -/
noncomputable def v16003 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask255 group7_255_valid 2 ⟨7, 255, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16004. -/
noncomputable def v16004 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask255 group7_255_valid 3 ⟨7, 255, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16005. -/
noncomputable def v16005 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask255 group7_255_valid 4 ⟨7, 255, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16006. -/
noncomputable def v16006 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask255 group7_255_valid 5 ⟨7, 255, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16007. -/
noncomputable def v16007 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask255 group7_255_valid 6 ⟨7, 255, 1, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16008. -/
noncomputable def v16008 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask255 group7_255_valid 7 ⟨7, 255, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16009. -/
noncomputable def v16009 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask255 group7_255_valid 8 ⟨7, 255, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16010. -/
noncomputable def v16010 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask255 group7_255_valid 9 ⟨7, 255, 3, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16011. -/
noncomputable def v16011 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask255 group7_255_valid 10 ⟨7, 255, 3, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16012. -/
noncomputable def v16012 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask255 group7_255_valid 11 ⟨7, 255, 3, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16013. -/
noncomputable def v16013 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask255 group7_255_valid 12 ⟨7, 255, 6, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16014. -/
noncomputable def v16014 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask255 group7_255_valid 13 ⟨7, 255, 6, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 498. -/
noncomputable def group7Mask498 : List PatternKey := [⟨7, 498, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    498, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 498, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 498, 1, 7,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 498, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 498, 4, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 498, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_498_valid : ∀ k ∈ group7Mask498, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (498 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 16015. -/
noncomputable def v16015 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask498 group7_498_valid 0 ⟨7, 498, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16016. -/
noncomputable def v16016 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask498 group7_498_valid 1 ⟨7, 498, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16017. -/
noncomputable def v16017 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask498 group7_498_valid 2 ⟨7, 498, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16018. -/
noncomputable def v16018 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask498 group7_498_valid 3 ⟨7, 498, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16019. -/
noncomputable def v16019 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask498 group7_498_valid 4 ⟨7, 498, 4, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16020. -/
noncomputable def v16020 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask498 group7_498_valid 5 ⟨7, 498, 4, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16021. -/
noncomputable def v16021 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask498 group7_498_valid 6 ⟨7, 498, 4, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 499. -/
noncomputable def group7Mask499 : List PatternKey := [⟨7, 499, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    499, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 499, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 499, 1, 1,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 499, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 499, 1, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 499, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 499, 4, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 499, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 499, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_499_valid : ∀ k ∈ group7Mask499, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (499 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 16022. -/
noncomputable def v16022 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask499 group7_499_valid 0 ⟨7, 499, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16023. -/
noncomputable def v16023 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask499 group7_499_valid 1 ⟨7, 499, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16024. -/
noncomputable def v16024 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask499 group7_499_valid 2 ⟨7, 499, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16025. -/
noncomputable def v16025 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask499 group7_499_valid 3 ⟨7, 499, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16026. -/
noncomputable def v16026 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask499 group7_499_valid 4 ⟨7, 499, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16027. -/
noncomputable def v16027 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask499 group7_499_valid 5 ⟨7, 499, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16028. -/
noncomputable def v16028 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask499 group7_499_valid 6 ⟨7, 499, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16029. -/
noncomputable def v16029 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask499 group7_499_valid 7 ⟨7, 499, 4, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16030. -/
noncomputable def v16030 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask499 group7_499_valid 8 ⟨7, 499, 4, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16031. -/
noncomputable def v16031 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask499 group7_499_valid 9 ⟨7, 499, 4, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 502. -/
noncomputable def group7Mask502 : List PatternKey := [⟨7, 502, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    502, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 502, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 502, 1, 6,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 502, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 502, 1, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 502, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 502, 4, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 502, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 502, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 502,
    6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 502, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 502, 6, 8, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 502, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_502_valid : ∀ k ∈ group7Mask502, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (502 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 16032. -/
noncomputable def v16032 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask502 group7_502_valid 0 ⟨7, 502, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16033. -/
noncomputable def v16033 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask502 group7_502_valid 1 ⟨7, 502, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16034. -/
noncomputable def v16034 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask502 group7_502_valid 2 ⟨7, 502, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16035. -/
noncomputable def v16035 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask502 group7_502_valid 3 ⟨7, 502, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16036. -/
noncomputable def v16036 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask502 group7_502_valid 4 ⟨7, 502, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16037. -/
noncomputable def v16037 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask502 group7_502_valid 5 ⟨7, 502, 1, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16038. -/
noncomputable def v16038 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask502 group7_502_valid 6 ⟨7, 502, 4, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16039. -/
noncomputable def v16039 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask502 group7_502_valid 7 ⟨7, 502, 4, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16040. -/
noncomputable def v16040 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask502 group7_502_valid 8 ⟨7, 502, 4, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16041. -/
noncomputable def v16041 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask502 group7_502_valid 9 ⟨7, 502, 4, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16042. -/
noncomputable def v16042 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask502 group7_502_valid 10 ⟨7, 502, 6, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16043. -/
noncomputable def v16043 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask502 group7_502_valid 11 ⟨7, 502, 6, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16044. -/
noncomputable def v16044 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask502 group7_502_valid 12 ⟨7, 502, 6, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16045. -/
noncomputable def v16045 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask502 group7_502_valid 13 ⟨7, 502, 8, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 503. -/
noncomputable def group7Mask503 : List PatternKey := [⟨7, 503, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    503, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 503, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 503, 0, 6,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 503, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 503, 1, 1, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 503, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 503, 1, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 503, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 503, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 503,
    1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 503, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 503, 4, 5, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 503, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 503, 4, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 503, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 503, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    503, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 503, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_503_valid : ∀ k ∈ group7Mask503, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (503 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 16046. -/
noncomputable def v16046 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask503 group7_503_valid 0 ⟨7, 503, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16047. -/
noncomputable def v16047 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask503 group7_503_valid 1 ⟨7, 503, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16048. -/
noncomputable def v16048 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask503 group7_503_valid 2 ⟨7, 503, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16049. -/
noncomputable def v16049 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask503 group7_503_valid 3 ⟨7, 503, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16050. -/
noncomputable def v16050 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask503 group7_503_valid 4 ⟨7, 503, 0, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16051. -/
noncomputable def v16051 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask503 group7_503_valid 5 ⟨7, 503, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16052. -/
noncomputable def v16052 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask503 group7_503_valid 6 ⟨7, 503, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16053. -/
noncomputable def v16053 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask503 group7_503_valid 7 ⟨7, 503, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16054. -/
noncomputable def v16054 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask503 group7_503_valid 8 ⟨7, 503, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16055. -/
noncomputable def v16055 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask503 group7_503_valid 9 ⟨7, 503, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16056. -/
noncomputable def v16056 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask503 group7_503_valid 10 ⟨7, 503, 1, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16057. -/
noncomputable def v16057 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask503 group7_503_valid 11 ⟨7, 503, 4, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16058. -/
noncomputable def v16058 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask503 group7_503_valid 12 ⟨7, 503, 4, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16059. -/
noncomputable def v16059 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask503 group7_503_valid 13 ⟨7, 503, 4, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16060. -/
noncomputable def v16060 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask503 group7_503_valid 14 ⟨7, 503, 4, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16061. -/
noncomputable def v16061 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask503 group7_503_valid 15 ⟨7, 503, 6, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16062. -/
noncomputable def v16062 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask503 group7_503_valid 16 ⟨7, 503, 6, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16063. -/
noncomputable def v16063 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask503 group7_503_valid 17 ⟨7, 503, 6, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16064. -/
noncomputable def v16064 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask503 group7_503_valid 18 ⟨7, 503, 8, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 510. -/
noncomputable def group7Mask510 : List PatternKey := [⟨7, 510, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    510, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 510, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 510, 1, 6,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 510, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 510, 4, 4, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 510, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 510, 4, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 510, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 510, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_510_valid : ∀ k ∈ group7Mask510, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (510 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 16065. -/
noncomputable def v16065 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask510 group7_510_valid 0 ⟨7, 510, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16066. -/
noncomputable def v16066 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask510 group7_510_valid 1 ⟨7, 510, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16067. -/
noncomputable def v16067 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask510 group7_510_valid 2 ⟨7, 510, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16068. -/
noncomputable def v16068 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask510 group7_510_valid 3 ⟨7, 510, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16069. -/
noncomputable def v16069 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask510 group7_510_valid 4 ⟨7, 510, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16070. -/
noncomputable def v16070 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask510 group7_510_valid 5 ⟨7, 510, 4, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16071. -/
noncomputable def v16071 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask510 group7_510_valid 6 ⟨7, 510, 4, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16072. -/
noncomputable def v16072 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask510 group7_510_valid 7 ⟨7, 510, 4, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16073. -/
noncomputable def v16073 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask510 group7_510_valid 8 ⟨7, 510, 6, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16074. -/
noncomputable def v16074 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask510 group7_510_valid 9 ⟨7, 510, 6, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 511. -/
noncomputable def group7Mask511 : List PatternKey := [⟨7, 511, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    511, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 511, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 511, 0, 6,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 511, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 511, 1, 2, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 511, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 511, 1, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 511, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 511, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 511,
    4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 511, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 511, 6, 6, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 511, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_511_valid : ∀ k ∈ group7Mask511, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (511 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 16075. -/
noncomputable def v16075 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask511 group7_511_valid 0 ⟨7, 511, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16076. -/
noncomputable def v16076 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask511 group7_511_valid 1 ⟨7, 511, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16077. -/
noncomputable def v16077 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask511 group7_511_valid 2 ⟨7, 511, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16078. -/
noncomputable def v16078 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask511 group7_511_valid 3 ⟨7, 511, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16079. -/
noncomputable def v16079 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask511 group7_511_valid 4 ⟨7, 511, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16080. -/
noncomputable def v16080 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask511 group7_511_valid 5 ⟨7, 511, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16081. -/
noncomputable def v16081 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask511 group7_511_valid 6 ⟨7, 511, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16082. -/
noncomputable def v16082 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask511 group7_511_valid 7 ⟨7, 511, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16083. -/
noncomputable def v16083 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask511 group7_511_valid 8 ⟨7, 511, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16084. -/
noncomputable def v16084 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask511 group7_511_valid 9 ⟨7, 511, 4, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16085. -/
noncomputable def v16085 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask511 group7_511_valid 10 ⟨7, 511, 4, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16086. -/
noncomputable def v16086 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask511 group7_511_valid 11 ⟨7, 511, 4, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16087. -/
noncomputable def v16087 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask511 group7_511_valid 12 ⟨7, 511, 6, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16088. -/
noncomputable def v16088 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask511 group7_511_valid 13 ⟨7, 511, 6, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 1006. -/
noncomputable def group7Mask1006 : List PatternKey := [⟨7, 1006, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    1006, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1006, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1006, 1,
    6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1006, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1006, 1, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 1006, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1006, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩]
theorem group7_1006_valid : ∀ k ∈ group7Mask1006, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (1006 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 16089. -/
noncomputable def v16089 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1006 group7_1006_valid 0 ⟨7, 1006, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16090. -/
noncomputable def v16090 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1006 group7_1006_valid 1 ⟨7, 1006, 1, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16091. -/
noncomputable def v16091 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1006 group7_1006_valid 2 ⟨7, 1006, 1, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16092. -/
noncomputable def v16092 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1006 group7_1006_valid 3 ⟨7, 1006, 1, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16093. -/
noncomputable def v16093 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1006 group7_1006_valid 4 ⟨7, 1006, 1, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16094. -/
noncomputable def v16094 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1006 group7_1006_valid 5 ⟨7, 1006, 1, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16095. -/
noncomputable def v16095 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1006 group7_1006_valid 6 ⟨7, 1006, 5, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16096. -/
noncomputable def v16096 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1006 group7_1006_valid 7 ⟨7, 1006, 5, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 1007. -/
noncomputable def group7Mask1007 : List PatternKey := [⟨7, 1007, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    1007, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1007, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1007, 1,
    1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1007, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1007, 1, 5, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 1007, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1007, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 1007, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1007, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 1007, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_1007_valid : ∀ k ∈ group7Mask1007, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (1007 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 16097. -/
noncomputable def v16097 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1007 group7_1007_valid 0 ⟨7, 1007, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16098. -/
noncomputable def v16098 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1007 group7_1007_valid 1 ⟨7, 1007, 0, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16099. -/
noncomputable def v16099 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1007 group7_1007_valid 2 ⟨7, 1007, 0, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16100. -/
noncomputable def v16100 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1007 group7_1007_valid 3 ⟨7, 1007, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16101. -/
noncomputable def v16101 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1007 group7_1007_valid 4 ⟨7, 1007, 1, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16102. -/
noncomputable def v16102 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1007 group7_1007_valid 5 ⟨7, 1007, 1, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16103. -/
noncomputable def v16103 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1007 group7_1007_valid 6 ⟨7, 1007, 1, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16104. -/
noncomputable def v16104 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1007 group7_1007_valid 7 ⟨7, 1007, 1, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16105. -/
noncomputable def v16105 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1007 group7_1007_valid 8 ⟨7, 1007, 1, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16106. -/
noncomputable def v16106 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1007 group7_1007_valid 9 ⟨7, 1007, 5, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16107. -/
noncomputable def v16107 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1007 group7_1007_valid 10 ⟨7, 1007, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 1022. -/
noncomputable def group7Mask1022 : List PatternKey := [⟨7, 1022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    1022, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1022, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1022, 1,
    6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1022, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1022, 5, 5, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 1022, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1022, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 1022, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_1022_valid : ∀ k ∈ group7Mask1022, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (1022 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 16108. -/
noncomputable def v16108 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1022 group7_1022_valid 0 ⟨7, 1022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16109. -/
noncomputable def v16109 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1022 group7_1022_valid 1 ⟨7, 1022, 1, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16110. -/
noncomputable def v16110 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1022 group7_1022_valid 2 ⟨7, 1022, 1, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16111. -/
noncomputable def v16111 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1022 group7_1022_valid 3 ⟨7, 1022, 1, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16112. -/
noncomputable def v16112 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1022 group7_1022_valid 4 ⟨7, 1022, 1, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16113. -/
noncomputable def v16113 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1022 group7_1022_valid 5 ⟨7, 1022, 5, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16114. -/
noncomputable def v16114 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1022 group7_1022_valid 6 ⟨7, 1022, 5, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16115. -/
noncomputable def v16115 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1022 group7_1022_valid 7 ⟨7, 1022, 6, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16116. -/
noncomputable def v16116 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1022 group7_1022_valid 8 ⟨7, 1022, 6, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 1023. -/
noncomputable def group7Mask1023 : List PatternKey := [⟨7, 1023, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    1023, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1023, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1023, 0,
    6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1023, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1023, 1, 2, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 1023, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1023, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 1023, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1023, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 1023, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1023, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1023,
    6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_1023_valid : ∀ k ∈ group7Mask1023, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (1023 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 16117. -/
noncomputable def v16117 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1023 group7_1023_valid 0 ⟨7, 1023, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16118. -/
noncomputable def v16118 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1023 group7_1023_valid 1 ⟨7, 1023, 0, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16119. -/
noncomputable def v16119 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1023 group7_1023_valid 2 ⟨7, 1023, 0, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16120. -/
noncomputable def v16120 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1023 group7_1023_valid 3 ⟨7, 1023, 0, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16121. -/
noncomputable def v16121 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1023 group7_1023_valid 4 ⟨7, 1023, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16122. -/
noncomputable def v16122 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1023 group7_1023_valid 5 ⟨7, 1023, 1, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16123. -/
noncomputable def v16123 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1023 group7_1023_valid 6 ⟨7, 1023, 1, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16124. -/
noncomputable def v16124 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1023 group7_1023_valid 7 ⟨7, 1023, 1, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16125. -/
noncomputable def v16125 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1023 group7_1023_valid 8 ⟨7, 1023, 1, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16126. -/
noncomputable def v16126 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1023 group7_1023_valid 9 ⟨7, 1023, 5, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16127. -/
noncomputable def v16127 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1023 group7_1023_valid 10 ⟨7, 1023, 5, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16128. -/
noncomputable def v16128 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1023 group7_1023_valid 11 ⟨7, 1023, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16129. -/
noncomputable def v16129 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask1023 group7_1023_valid 12 ⟨7, 1023, 6, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 2046. -/
noncomputable def group7Mask2046 : List PatternKey := [⟨7, 2046, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2046, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2046, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2046, 1,
    7, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_2046_valid : ∀ k ∈ group7Mask2046, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (2046 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 16130. -/
noncomputable def v16130 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2046 group7_2046_valid 0 ⟨7, 2046, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16131. -/
noncomputable def v16131 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2046 group7_2046_valid 1 ⟨7, 2046, 1, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16132. -/
noncomputable def v16132 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2046 group7_2046_valid 2 ⟨7, 2046, 1, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16133. -/
noncomputable def v16133 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2046 group7_2046_valid 3 ⟨7, 2046, 1, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 2047. -/
noncomputable def group7Mask2047 : List PatternKey := [⟨7, 2047, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2047, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2047, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2047, 1,
    2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2047, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2047, 1, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩]
theorem group7_2047_valid : ∀ k ∈ group7Mask2047, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (2047 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 16134. -/
noncomputable def v16134 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2047 group7_2047_valid 0 ⟨7, 2047, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16135. -/
noncomputable def v16135 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2047 group7_2047_valid 1 ⟨7, 2047, 0, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16136. -/
noncomputable def v16136 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2047 group7_2047_valid 2 ⟨7, 2047, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16137. -/
noncomputable def v16137 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2047 group7_2047_valid 3 ⟨7, 2047, 1, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16138. -/
noncomputable def v16138 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2047 group7_2047_valid 4 ⟨7, 2047, 1, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16139. -/
noncomputable def v16139 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2047 group7_2047_valid 5 ⟨7, 2047, 1, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 2297. -/
noncomputable def group7Mask2297 : List PatternKey := [⟨7, 2297, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2297, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2297, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2297, 0,
    11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2297, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2297, 3, 4, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 2297, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2297, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 2297, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2297, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 2297, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2297, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_2297_valid : ∀ k ∈ group7Mask2297, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (2297 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 16140. -/
noncomputable def v16140 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2297 group7_2297_valid 0 ⟨7, 2297, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16141. -/
noncomputable def v16141 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2297 group7_2297_valid 1 ⟨7, 2297, 0, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16142. -/
noncomputable def v16142 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2297 group7_2297_valid 2 ⟨7, 2297, 0, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16143. -/
noncomputable def v16143 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2297 group7_2297_valid 3 ⟨7, 2297, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16144. -/
noncomputable def v16144 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2297 group7_2297_valid 4 ⟨7, 2297, 3, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16145. -/
noncomputable def v16145 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2297 group7_2297_valid 5 ⟨7, 2297, 3, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16146. -/
noncomputable def v16146 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2297 group7_2297_valid 6 ⟨7, 2297, 3, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16147. -/
noncomputable def v16147 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2297 group7_2297_valid 7 ⟨7, 2297, 3, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16148. -/
noncomputable def v16148 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2297 group7_2297_valid 8 ⟨7, 2297, 6, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16149. -/
noncomputable def v16149 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2297 group7_2297_valid 9 ⟨7, 2297, 6, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16150. -/
noncomputable def v16150 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2297 group7_2297_valid 10 ⟨7, 2297, 6, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16151. -/
noncomputable def v16151 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2297 group7_2297_valid 11 ⟨7, 2297, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 2299. -/
noncomputable def group7Mask2299 : List PatternKey := [⟨7, 2299, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2299, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2299, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2299, 0,
    6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2299, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2299, 0, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 2299, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2299, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 2299, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2299, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 2299, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2299, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2299,
    7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2299, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_2299_valid : ∀ k ∈ group7Mask2299, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (2299 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 16152. -/
noncomputable def v16152 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2299 group7_2299_valid 0 ⟨7, 2299, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16153. -/
noncomputable def v16153 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2299 group7_2299_valid 1 ⟨7, 2299, 0, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16154. -/
noncomputable def v16154 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2299 group7_2299_valid 2 ⟨7, 2299, 0, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16155. -/
noncomputable def v16155 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2299 group7_2299_valid 3 ⟨7, 2299, 0, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16156. -/
noncomputable def v16156 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2299 group7_2299_valid 4 ⟨7, 2299, 0, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16157. -/
noncomputable def v16157 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2299 group7_2299_valid 5 ⟨7, 2299, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16158. -/
noncomputable def v16158 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2299 group7_2299_valid 6 ⟨7, 2299, 3, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16159. -/
noncomputable def v16159 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2299 group7_2299_valid 7 ⟨7, 2299, 3, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16160. -/
noncomputable def v16160 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2299 group7_2299_valid 8 ⟨7, 2299, 3, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16161. -/
noncomputable def v16161 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2299 group7_2299_valid 9 ⟨7, 2299, 3, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16162. -/
noncomputable def v16162 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2299 group7_2299_valid 10 ⟨7, 2299, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16163. -/
noncomputable def v16163 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2299 group7_2299_valid 11 ⟨7, 2299, 6, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16164. -/
noncomputable def v16164 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2299 group7_2299_valid 12 ⟨7, 2299, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16165. -/
noncomputable def v16165 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2299 group7_2299_valid 13 ⟨7, 2299, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 2303. -/
noncomputable def group7Mask2303 : List PatternKey := [⟨7, 2303, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2303, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2303, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2303, 0,
    6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2303, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2303, 3, 3, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 2303, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2303, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 2303, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2303, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_2303_valid : ∀ k ∈ group7Mask2303, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (2303 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 16166. -/
noncomputable def v16166 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2303 group7_2303_valid 0 ⟨7, 2303, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16167. -/
noncomputable def v16167 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2303 group7_2303_valid 1 ⟨7, 2303, 0, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16168. -/
noncomputable def v16168 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2303 group7_2303_valid 2 ⟨7, 2303, 0, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16169. -/
noncomputable def v16169 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2303 group7_2303_valid 3 ⟨7, 2303, 0, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16170. -/
noncomputable def v16170 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2303 group7_2303_valid 4 ⟨7, 2303, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16171. -/
noncomputable def v16171 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2303 group7_2303_valid 5 ⟨7, 2303, 3, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16172. -/
noncomputable def v16172 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2303 group7_2303_valid 6 ⟨7, 2303, 3, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16173. -/
noncomputable def v16173 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2303 group7_2303_valid 7 ⟨7, 2303, 3, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16174. -/
noncomputable def v16174 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2303 group7_2303_valid 8 ⟨7, 2303, 6, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16175. -/
noncomputable def v16175 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2303 group7_2303_valid 9 ⟨7, 2303, 6, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 2355. -/
noncomputable def group7Mask2355 : List PatternKey := [⟨7, 2355, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2355, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2355, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2355, 0,
    8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2355, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2355, 4, 4, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 2355, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2355, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 2355, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2355, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩
    ]
theorem group7_2355_valid : ∀ k ∈ group7Mask2355, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (2355 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 16176. -/
noncomputable def v16176 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2355 group7_2355_valid 0 ⟨7, 2355, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16177. -/
noncomputable def v16177 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2355 group7_2355_valid 1 ⟨7, 2355, 0, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16178. -/
noncomputable def v16178 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2355 group7_2355_valid 2 ⟨7, 2355, 0, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16179. -/
noncomputable def v16179 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2355 group7_2355_valid 3 ⟨7, 2355, 0, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16180. -/
noncomputable def v16180 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2355 group7_2355_valid 4 ⟨7, 2355, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16181. -/
noncomputable def v16181 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2355 group7_2355_valid 5 ⟨7, 2355, 4, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16182. -/
noncomputable def v16182 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2355 group7_2355_valid 6 ⟨7, 2355, 4, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16183. -/
noncomputable def v16183 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2355 group7_2355_valid 7 ⟨7, 2355, 4, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16184. -/
noncomputable def v16184 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2355 group7_2355_valid 8 ⟨7, 2355, 8, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16185. -/
noncomputable def v16185 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2355 group7_2355_valid 9 ⟨7, 2355, 8, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 2359. -/
noncomputable def group7Mask2359 : List PatternKey := [⟨7, 2359, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2359, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2359, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2359, 0,
    8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2359, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2359, 1, 1, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 2359, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2359, 1, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 2359, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2359, 1, 11, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 2359, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2359, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2359, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2359, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2359, 8,
    8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2359, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2359, 11, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩]
theorem group7_2359_valid : ∀ k ∈ group7Mask2359, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (2359 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 16186. -/
noncomputable def v16186 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2359 group7_2359_valid 0 ⟨7, 2359, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16187. -/
noncomputable def v16187 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2359 group7_2359_valid 1 ⟨7, 2359, 0, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16188. -/
noncomputable def v16188 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2359 group7_2359_valid 2 ⟨7, 2359, 0, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16189. -/
noncomputable def v16189 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2359 group7_2359_valid 3 ⟨7, 2359, 0, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16190. -/
noncomputable def v16190 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2359 group7_2359_valid 4 ⟨7, 2359, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16191. -/
noncomputable def v16191 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2359 group7_2359_valid 5 ⟨7, 2359, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16192. -/
noncomputable def v16192 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2359 group7_2359_valid 6 ⟨7, 2359, 1, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16193. -/
noncomputable def v16193 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2359 group7_2359_valid 7 ⟨7, 2359, 1, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16194. -/
noncomputable def v16194 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2359 group7_2359_valid 8 ⟨7, 2359, 1, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16195. -/
noncomputable def v16195 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2359 group7_2359_valid 9 ⟨7, 2359, 1, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16196. -/
noncomputable def v16196 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2359 group7_2359_valid 10 ⟨7, 2359, 4, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16197. -/
noncomputable def v16197 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2359 group7_2359_valid 11 ⟨7, 2359, 4, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16198. -/
noncomputable def v16198 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2359 group7_2359_valid 12 ⟨7, 2359, 4, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16199. -/
noncomputable def v16199 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2359 group7_2359_valid 13 ⟨7, 2359, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16200. -/
noncomputable def v16200 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2359 group7_2359_valid 14 ⟨7, 2359, 8, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16201. -/
noncomputable def v16201 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2359 group7_2359_valid 15 ⟨7, 2359, 8, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16202. -/
noncomputable def v16202 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2359 group7_2359_valid 16 ⟨7, 2359, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 2367. -/
noncomputable def group7Mask2367 : List PatternKey := [⟨7, 2367, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2367, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2367, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2367, 0,
    4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2367, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2367, 0, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 2367, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2367, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 2367, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2367, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 2367, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_2367_valid : ∀ k ∈ group7Mask2367, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (2367 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 16203. -/
noncomputable def v16203 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2367 group7_2367_valid 0 ⟨7, 2367, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16204. -/
noncomputable def v16204 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2367 group7_2367_valid 1 ⟨7, 2367, 0, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16205. -/
noncomputable def v16205 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2367 group7_2367_valid 2 ⟨7, 2367, 0, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16206. -/
noncomputable def v16206 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2367 group7_2367_valid 3 ⟨7, 2367, 0, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16207. -/
noncomputable def v16207 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2367 group7_2367_valid 4 ⟨7, 2367, 0, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16208. -/
noncomputable def v16208 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2367 group7_2367_valid 5 ⟨7, 2367, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16209. -/
noncomputable def v16209 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2367 group7_2367_valid 6 ⟨7, 2367, 4, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16210. -/
noncomputable def v16210 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2367 group7_2367_valid 7 ⟨7, 2367, 4, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16211. -/
noncomputable def v16211 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2367 group7_2367_valid 8 ⟨7, 2367, 4, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16212. -/
noncomputable def v16212 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2367 group7_2367_valid 9 ⟨7, 2367, 8, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16213. -/
noncomputable def v16213 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2367 group7_2367_valid 10 ⟨7, 2367, 8, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 2417. -/
noncomputable def group7Mask2417 : List PatternKey := [⟨7, 2417, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2417, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2417, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2417, 0,
    8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2417, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2417, 4, 4, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 2417, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2417, 4, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 2417, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2417, 4, 11, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 2417, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2417, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2417, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2417, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2417, 8,
    11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2417, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_2417_valid : ∀ k ∈ group7Mask2417, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (2417 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 16214. -/
noncomputable def v16214 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2417 group7_2417_valid 0 ⟨7, 2417, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16215. -/
noncomputable def v16215 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2417 group7_2417_valid 1 ⟨7, 2417, 0, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16216. -/
noncomputable def v16216 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2417 group7_2417_valid 2 ⟨7, 2417, 0, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16217. -/
noncomputable def v16217 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2417 group7_2417_valid 3 ⟨7, 2417, 0, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16218. -/
noncomputable def v16218 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2417 group7_2417_valid 4 ⟨7, 2417, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16219. -/
noncomputable def v16219 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2417 group7_2417_valid 5 ⟨7, 2417, 4, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16220. -/
noncomputable def v16220 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2417 group7_2417_valid 6 ⟨7, 2417, 4, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16221. -/
noncomputable def v16221 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2417 group7_2417_valid 7 ⟨7, 2417, 4, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16222. -/
noncomputable def v16222 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2417 group7_2417_valid 8 ⟨7, 2417, 4, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16223. -/
noncomputable def v16223 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2417 group7_2417_valid 9 ⟨7, 2417, 4, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16224. -/
noncomputable def v16224 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2417 group7_2417_valid 10 ⟨7, 2417, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16225. -/
noncomputable def v16225 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2417 group7_2417_valid 11 ⟨7, 2417, 6, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16226. -/
noncomputable def v16226 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2417 group7_2417_valid 12 ⟨7, 2417, 6, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16227. -/
noncomputable def v16227 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2417 group7_2417_valid 13 ⟨7, 2417, 8, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16228. -/
noncomputable def v16228 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2417 group7_2417_valid 14 ⟨7, 2417, 8, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16229. -/
noncomputable def v16229 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2417 group7_2417_valid 15 ⟨7, 2417, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 2419. -/
noncomputable def group7Mask2419 : List PatternKey := [⟨7, 2419, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2419, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2419, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2419, 0,
    6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2419, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2419, 0, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 2419, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2419, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 2419, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2419, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 2419, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2419, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2419,
    8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2419, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_2419_valid : ∀ k ∈ group7Mask2419, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (2419 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 16230. -/
noncomputable def v16230 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2419 group7_2419_valid 0 ⟨7, 2419, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16231. -/
noncomputable def v16231 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2419 group7_2419_valid 1 ⟨7, 2419, 0, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16232. -/
noncomputable def v16232 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2419 group7_2419_valid 2 ⟨7, 2419, 0, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16233. -/
noncomputable def v16233 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2419 group7_2419_valid 3 ⟨7, 2419, 0, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16234. -/
noncomputable def v16234 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2419 group7_2419_valid 4 ⟨7, 2419, 0, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16235. -/
noncomputable def v16235 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2419 group7_2419_valid 5 ⟨7, 2419, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16236. -/
noncomputable def v16236 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2419 group7_2419_valid 6 ⟨7, 2419, 4, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16237. -/
noncomputable def v16237 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2419 group7_2419_valid 7 ⟨7, 2419, 4, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16238. -/
noncomputable def v16238 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2419 group7_2419_valid 8 ⟨7, 2419, 4, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16239. -/
noncomputable def v16239 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2419 group7_2419_valid 9 ⟨7, 2419, 4, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16240. -/
noncomputable def v16240 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2419 group7_2419_valid 10 ⟨7, 2419, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16241. -/
noncomputable def v16241 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2419 group7_2419_valid 11 ⟨7, 2419, 6, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16242. -/
noncomputable def v16242 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2419 group7_2419_valid 12 ⟨7, 2419, 8, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16243. -/
noncomputable def v16243 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2419 group7_2419_valid 13 ⟨7, 2419, 8, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 2420. -/
noncomputable def group7Mask2420 : List PatternKey := [⟨7, 2420, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2420, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2420, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2420, 2,
    8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2420, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2420, 4, 4, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 2420, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2420, 4, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 2420, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2420, 4, 11, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 2420, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2420, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2420, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2420, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2420, 8,
    11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2420, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_2420_valid : ∀ k ∈ group7Mask2420, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (2420 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 16244. -/
noncomputable def v16244 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2420 group7_2420_valid 0 ⟨7, 2420, 2, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16245. -/
noncomputable def v16245 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2420 group7_2420_valid 1 ⟨7, 2420, 2, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16246. -/
noncomputable def v16246 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2420 group7_2420_valid 2 ⟨7, 2420, 2, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16247. -/
noncomputable def v16247 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2420 group7_2420_valid 3 ⟨7, 2420, 2, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16248. -/
noncomputable def v16248 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2420 group7_2420_valid 4 ⟨7, 2420, 2, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16249. -/
noncomputable def v16249 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2420 group7_2420_valid 5 ⟨7, 2420, 4, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16250. -/
noncomputable def v16250 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2420 group7_2420_valid 6 ⟨7, 2420, 4, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16251. -/
noncomputable def v16251 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2420 group7_2420_valid 7 ⟨7, 2420, 4, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16252. -/
noncomputable def v16252 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2420 group7_2420_valid 8 ⟨7, 2420, 4, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16253. -/
noncomputable def v16253 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2420 group7_2420_valid 9 ⟨7, 2420, 4, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16254. -/
noncomputable def v16254 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2420 group7_2420_valid 10 ⟨7, 2420, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16255. -/
noncomputable def v16255 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2420 group7_2420_valid 11 ⟨7, 2420, 6, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16256. -/
noncomputable def v16256 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2420 group7_2420_valid 12 ⟨7, 2420, 6, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16257. -/
noncomputable def v16257 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2420 group7_2420_valid 13 ⟨7, 2420, 8, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16258. -/
noncomputable def v16258 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2420 group7_2420_valid 14 ⟨7, 2420, 8, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16259. -/
noncomputable def v16259 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2420 group7_2420_valid 15 ⟨7, 2420, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 2421. -/
noncomputable def group7Mask2421 : List PatternKey := [⟨7, 2421, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2421, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2421, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2421, 0,
    6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2421, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2421, 0, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 2421, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2421, 2, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 2421, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2421, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 2421, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2421, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2421,
    4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2421, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2421, 4, 8, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 2421, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2421, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 2421, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2421, 6, 11, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 2421, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2421, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2421, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_2421_valid : ∀ k ∈ group7Mask2421, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (2421 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 16260. -/
noncomputable def v16260 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2421 group7_2421_valid 0 ⟨7, 2421, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16261. -/
noncomputable def v16261 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2421 group7_2421_valid 1 ⟨7, 2421, 0, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16262. -/
noncomputable def v16262 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2421 group7_2421_valid 2 ⟨7, 2421, 0, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16263. -/
noncomputable def v16263 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2421 group7_2421_valid 3 ⟨7, 2421, 0, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16264. -/
noncomputable def v16264 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2421 group7_2421_valid 4 ⟨7, 2421, 0, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16265. -/
noncomputable def v16265 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2421 group7_2421_valid 5 ⟨7, 2421, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16266. -/
noncomputable def v16266 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2421 group7_2421_valid 6 ⟨7, 2421, 2, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16267. -/
noncomputable def v16267 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2421 group7_2421_valid 7 ⟨7, 2421, 2, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16268. -/
noncomputable def v16268 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2421 group7_2421_valid 8 ⟨7, 2421, 2, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16269. -/
noncomputable def v16269 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2421 group7_2421_valid 9 ⟨7, 2421, 2, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16270. -/
noncomputable def v16270 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2421 group7_2421_valid 10 ⟨7, 2421, 2, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16271. -/
noncomputable def v16271 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2421 group7_2421_valid 11 ⟨7, 2421, 4, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16272. -/
noncomputable def v16272 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2421 group7_2421_valid 12 ⟨7, 2421, 4, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16273. -/
noncomputable def v16273 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2421 group7_2421_valid 13 ⟨7, 2421, 4, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16274. -/
noncomputable def v16274 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2421 group7_2421_valid 14 ⟨7, 2421, 4, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16275. -/
noncomputable def v16275 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2421 group7_2421_valid 15 ⟨7, 2421, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16276. -/
noncomputable def v16276 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2421 group7_2421_valid 16 ⟨7, 2421, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16277. -/
noncomputable def v16277 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2421 group7_2421_valid 17 ⟨7, 2421, 6, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16278. -/
noncomputable def v16278 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2421 group7_2421_valid 18 ⟨7, 2421, 6, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16279. -/
noncomputable def v16279 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2421 group7_2421_valid 19 ⟨7, 2421, 8, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16280. -/
noncomputable def v16280 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2421 group7_2421_valid 20 ⟨7, 2421, 8, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16281. -/
noncomputable def v16281 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2421 group7_2421_valid 21 ⟨7, 2421, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 2422. -/
noncomputable def group7Mask2422 : List PatternKey := [⟨7, 2422, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2422, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2422, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2422, 1,
    6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2422, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2422, 1, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 2422, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2422, 2, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 2422, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2422, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 2422, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2422, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2422,
    4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2422, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2422, 4, 8, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 2422, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2422, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 2422, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2422, 6, 11, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 2422, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2422, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2422, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_2422_valid : ∀ k ∈ group7Mask2422, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (2422 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 16282. -/
noncomputable def v16282 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2422 group7_2422_valid 0 ⟨7, 2422, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16283. -/
noncomputable def v16283 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2422 group7_2422_valid 1 ⟨7, 2422, 1, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16284. -/
noncomputable def v16284 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2422 group7_2422_valid 2 ⟨7, 2422, 1, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16285. -/
noncomputable def v16285 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2422 group7_2422_valid 3 ⟨7, 2422, 1, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16286. -/
noncomputable def v16286 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2422 group7_2422_valid 4 ⟨7, 2422, 1, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16287. -/
noncomputable def v16287 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2422 group7_2422_valid 5 ⟨7, 2422, 1, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16288. -/
noncomputable def v16288 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2422 group7_2422_valid 6 ⟨7, 2422, 2, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16289. -/
noncomputable def v16289 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2422 group7_2422_valid 7 ⟨7, 2422, 2, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16290. -/
noncomputable def v16290 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2422 group7_2422_valid 8 ⟨7, 2422, 2, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16291. -/
noncomputable def v16291 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2422 group7_2422_valid 9 ⟨7, 2422, 2, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16292. -/
noncomputable def v16292 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2422 group7_2422_valid 10 ⟨7, 2422, 2, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16293. -/
noncomputable def v16293 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2422 group7_2422_valid 11 ⟨7, 2422, 4, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16294. -/
noncomputable def v16294 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2422 group7_2422_valid 12 ⟨7, 2422, 4, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16295. -/
noncomputable def v16295 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2422 group7_2422_valid 13 ⟨7, 2422, 4, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16296. -/
noncomputable def v16296 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2422 group7_2422_valid 14 ⟨7, 2422, 4, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16297. -/
noncomputable def v16297 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2422 group7_2422_valid 15 ⟨7, 2422, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16298. -/
noncomputable def v16298 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2422 group7_2422_valid 16 ⟨7, 2422, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16299. -/
noncomputable def v16299 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2422 group7_2422_valid 17 ⟨7, 2422, 6, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16300. -/
noncomputable def v16300 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2422 group7_2422_valid 18 ⟨7, 2422, 6, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16301. -/
noncomputable def v16301 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2422 group7_2422_valid 19 ⟨7, 2422, 8, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16302. -/
noncomputable def v16302 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2422 group7_2422_valid 20 ⟨7, 2422, 8, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16303. -/
noncomputable def v16303 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2422 group7_2422_valid 21 ⟨7, 2422, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 2423. -/
noncomputable def group7Mask2423 : List PatternKey := [⟨7, 2423, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2423, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2423, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2423, 0,
    4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2423, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2423, 0, 8, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 2423, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2423, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 2423, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2423, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 2423, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2423, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2423,
    1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2423, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2423, 2, 4, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2423, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2423, 2, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 2423, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2423, 4, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 2423, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2423, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2423, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2423, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2423, 6,
    6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2423, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2423, 6, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 2423, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2423, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 2423, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_2423_valid : ∀ k ∈ group7Mask2423, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (2423 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 16304. -/
noncomputable def v16304 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2423 group7_2423_valid 0 ⟨7, 2423, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16305. -/
noncomputable def v16305 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2423 group7_2423_valid 1 ⟨7, 2423, 0, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16306. -/
noncomputable def v16306 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2423 group7_2423_valid 2 ⟨7, 2423, 0, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16307. -/
noncomputable def v16307 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2423 group7_2423_valid 3 ⟨7, 2423, 0, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16308. -/
noncomputable def v16308 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2423 group7_2423_valid 4 ⟨7, 2423, 0, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16309. -/
noncomputable def v16309 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2423 group7_2423_valid 5 ⟨7, 2423, 0, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16310. -/
noncomputable def v16310 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2423 group7_2423_valid 6 ⟨7, 2423, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16311. -/
noncomputable def v16311 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2423 group7_2423_valid 7 ⟨7, 2423, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16312. -/
noncomputable def v16312 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2423 group7_2423_valid 8 ⟨7, 2423, 1, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16313. -/
noncomputable def v16313 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2423 group7_2423_valid 9 ⟨7, 2423, 1, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16314. -/
noncomputable def v16314 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2423 group7_2423_valid 10 ⟨7, 2423, 1, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16315. -/
noncomputable def v16315 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2423 group7_2423_valid 11 ⟨7, 2423, 1, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16316. -/
noncomputable def v16316 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2423 group7_2423_valid 12 ⟨7, 2423, 1, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16317. -/
noncomputable def v16317 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2423 group7_2423_valid 13 ⟨7, 2423, 2, 2, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16318. -/
noncomputable def v16318 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2423 group7_2423_valid 14 ⟨7, 2423, 2, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16319. -/
noncomputable def v16319 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2423 group7_2423_valid 15 ⟨7, 2423, 2, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16320. -/
noncomputable def v16320 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2423 group7_2423_valid 16 ⟨7, 2423, 2, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16321. -/
noncomputable def v16321 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2423 group7_2423_valid 17 ⟨7, 2423, 2, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16322. -/
noncomputable def v16322 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2423 group7_2423_valid 18 ⟨7, 2423, 4, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16323. -/
noncomputable def v16323 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2423 group7_2423_valid 19 ⟨7, 2423, 4, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16324. -/
noncomputable def v16324 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2423 group7_2423_valid 20 ⟨7, 2423, 4, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16325. -/
noncomputable def v16325 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2423 group7_2423_valid 21 ⟨7, 2423, 4, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16326. -/
noncomputable def v16326 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2423 group7_2423_valid 22 ⟨7, 2423, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16327. -/
noncomputable def v16327 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2423 group7_2423_valid 23 ⟨7, 2423, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16328. -/
noncomputable def v16328 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2423 group7_2423_valid 24 ⟨7, 2423, 6, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16329. -/
noncomputable def v16329 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2423 group7_2423_valid 25 ⟨7, 2423, 6, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16330. -/
noncomputable def v16330 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2423 group7_2423_valid 26 ⟨7, 2423, 8, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16331. -/
noncomputable def v16331 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2423 group7_2423_valid 27 ⟨7, 2423, 8, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16332. -/
noncomputable def v16332 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2423 group7_2423_valid 28 ⟨7, 2423, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 2428. -/
noncomputable def group7Mask2428 : List PatternKey := [⟨7, 2428, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2428, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2428, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2428, 2,
    6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2428, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2428, 2, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 2428, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2428, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 2428, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2428, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 2428, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2428, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2428,
    8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2428, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_2428_valid : ∀ k ∈ group7Mask2428, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (2428 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 16333. -/
noncomputable def v16333 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2428 group7_2428_valid 0 ⟨7, 2428, 2, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16334. -/
noncomputable def v16334 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2428 group7_2428_valid 1 ⟨7, 2428, 2, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16335. -/
noncomputable def v16335 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2428 group7_2428_valid 2 ⟨7, 2428, 2, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16336. -/
noncomputable def v16336 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2428 group7_2428_valid 3 ⟨7, 2428, 2, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16337. -/
noncomputable def v16337 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2428 group7_2428_valid 4 ⟨7, 2428, 2, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16338. -/
noncomputable def v16338 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2428 group7_2428_valid 5 ⟨7, 2428, 2, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16339. -/
noncomputable def v16339 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2428 group7_2428_valid 6 ⟨7, 2428, 4, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16340. -/
noncomputable def v16340 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2428 group7_2428_valid 7 ⟨7, 2428, 4, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16341. -/
noncomputable def v16341 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2428 group7_2428_valid 8 ⟨7, 2428, 4, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16342. -/
noncomputable def v16342 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2428 group7_2428_valid 9 ⟨7, 2428, 4, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16343. -/
noncomputable def v16343 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2428 group7_2428_valid 10 ⟨7, 2428, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16344. -/
noncomputable def v16344 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2428 group7_2428_valid 11 ⟨7, 2428, 6, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16345. -/
noncomputable def v16345 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2428 group7_2428_valid 12 ⟨7, 2428, 8, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16346. -/
noncomputable def v16346 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2428 group7_2428_valid 13 ⟨7, 2428, 8, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 2429. -/
noncomputable def group7Mask2429 : List PatternKey := [⟨7, 2429, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2429, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2429, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2429, 0,
    4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2429, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2429, 0, 8, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 2429, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2429, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 2429, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2429, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 2429, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2429, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2429,
    2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2429, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2429, 3, 4, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2429, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2429, 3, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 2429, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2429, 4, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 2429, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2429, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2429, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2429, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2429, 6,
    6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2429, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2429, 6, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 2429, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2429, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 2429, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_2429_valid : ∀ k ∈ group7Mask2429, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (2429 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 16347. -/
noncomputable def v16347 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2429 group7_2429_valid 0 ⟨7, 2429, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16348. -/
noncomputable def v16348 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2429 group7_2429_valid 1 ⟨7, 2429, 0, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16349. -/
noncomputable def v16349 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2429 group7_2429_valid 2 ⟨7, 2429, 0, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16350. -/
noncomputable def v16350 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2429 group7_2429_valid 3 ⟨7, 2429, 0, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16351. -/
noncomputable def v16351 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2429 group7_2429_valid 4 ⟨7, 2429, 0, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16352. -/
noncomputable def v16352 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2429 group7_2429_valid 5 ⟨7, 2429, 0, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16353. -/
noncomputable def v16353 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2429 group7_2429_valid 6 ⟨7, 2429, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16354. -/
noncomputable def v16354 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2429 group7_2429_valid 7 ⟨7, 2429, 2, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16355. -/
noncomputable def v16355 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2429 group7_2429_valid 8 ⟨7, 2429, 2, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16356. -/
noncomputable def v16356 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2429 group7_2429_valid 9 ⟨7, 2429, 2, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16357. -/
noncomputable def v16357 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2429 group7_2429_valid 10 ⟨7, 2429, 2, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16358. -/
noncomputable def v16358 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2429 group7_2429_valid 11 ⟨7, 2429, 2, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16359. -/
noncomputable def v16359 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2429 group7_2429_valid 12 ⟨7, 2429, 2, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16360. -/
noncomputable def v16360 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2429 group7_2429_valid 13 ⟨7, 2429, 3, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16361. -/
noncomputable def v16361 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2429 group7_2429_valid 14 ⟨7, 2429, 3, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16362. -/
noncomputable def v16362 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2429 group7_2429_valid 15 ⟨7, 2429, 3, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16363. -/
noncomputable def v16363 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2429 group7_2429_valid 16 ⟨7, 2429, 3, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16364. -/
noncomputable def v16364 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2429 group7_2429_valid 17 ⟨7, 2429, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16365. -/
noncomputable def v16365 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2429 group7_2429_valid 18 ⟨7, 2429, 4, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16366. -/
noncomputable def v16366 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2429 group7_2429_valid 19 ⟨7, 2429, 4, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16367. -/
noncomputable def v16367 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2429 group7_2429_valid 20 ⟨7, 2429, 4, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16368. -/
noncomputable def v16368 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2429 group7_2429_valid 21 ⟨7, 2429, 4, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16369. -/
noncomputable def v16369 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2429 group7_2429_valid 22 ⟨7, 2429, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16370. -/
noncomputable def v16370 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2429 group7_2429_valid 23 ⟨7, 2429, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16371. -/
noncomputable def v16371 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2429 group7_2429_valid 24 ⟨7, 2429, 6, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16372. -/
noncomputable def v16372 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2429 group7_2429_valid 25 ⟨7, 2429, 6, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16373. -/
noncomputable def v16373 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2429 group7_2429_valid 26 ⟨7, 2429, 8, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16374. -/
noncomputable def v16374 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2429 group7_2429_valid 27 ⟨7, 2429, 8, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16375. -/
noncomputable def v16375 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2429 group7_2429_valid 28 ⟨7, 2429, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 2431. -/
noncomputable def group7Mask2431 : List PatternKey := [⟨7, 2431, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2431, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2431, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2431, 0,
    3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2431, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2431, 0, 6, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 2431, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2431, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 2431, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2431, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 2431, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2431, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2431,
    2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2431, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2431, 4, 4, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2431, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2431, 4, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 2431, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2431, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 2431, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2431, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2431, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_2431_valid : ∀ k ∈ group7Mask2431, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (2431 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 16376. -/
noncomputable def v16376 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2431 group7_2431_valid 0 ⟨7, 2431, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16377. -/
noncomputable def v16377 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2431 group7_2431_valid 1 ⟨7, 2431, 0, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16378. -/
noncomputable def v16378 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2431 group7_2431_valid 2 ⟨7, 2431, 0, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16379. -/
noncomputable def v16379 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2431 group7_2431_valid 3 ⟨7, 2431, 0, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16380. -/
noncomputable def v16380 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2431 group7_2431_valid 4 ⟨7, 2431, 0, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16381. -/
noncomputable def v16381 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2431 group7_2431_valid 5 ⟨7, 2431, 0, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16382. -/
noncomputable def v16382 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2431 group7_2431_valid 6 ⟨7, 2431, 0, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16383. -/
noncomputable def v16383 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2431 group7_2431_valid 7 ⟨7, 2431, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16384. -/
noncomputable def v16384 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2431 group7_2431_valid 8 ⟨7, 2431, 2, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16385. -/
noncomputable def v16385 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2431 group7_2431_valid 9 ⟨7, 2431, 2, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16386. -/
noncomputable def v16386 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2431 group7_2431_valid 10 ⟨7, 2431, 2, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16387. -/
noncomputable def v16387 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2431 group7_2431_valid 11 ⟨7, 2431, 2, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16388. -/
noncomputable def v16388 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2431 group7_2431_valid 12 ⟨7, 2431, 2, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16389. -/
noncomputable def v16389 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2431 group7_2431_valid 13 ⟨7, 2431, 2, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16390. -/
noncomputable def v16390 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2431 group7_2431_valid 14 ⟨7, 2431, 4, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16391. -/
noncomputable def v16391 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2431 group7_2431_valid 15 ⟨7, 2431, 4, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16392. -/
noncomputable def v16392 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2431 group7_2431_valid 16 ⟨7, 2431, 4, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16393. -/
noncomputable def v16393 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2431 group7_2431_valid 17 ⟨7, 2431, 4, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16394. -/
noncomputable def v16394 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2431 group7_2431_valid 18 ⟨7, 2431, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16395. -/
noncomputable def v16395 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2431 group7_2431_valid 19 ⟨7, 2431, 6, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16396. -/
noncomputable def v16396 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2431 group7_2431_valid 20 ⟨7, 2431, 8, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16397. -/
noncomputable def v16397 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2431 group7_2431_valid 21 ⟨7, 2431, 8, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 2545. -/
noncomputable def group7Mask2545 : List PatternKey := [⟨7, 2545, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2545, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2545, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2545, 0,
    8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2545, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2545, 4, 4, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 2545, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2545, 4, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 2545, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2545, 4, 11, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 2545, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2545, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2545, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2545, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2545, 8,
    8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2545, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2545, 11, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩]
theorem group7_2545_valid : ∀ k ∈ group7Mask2545, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (2545 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 16398. -/
noncomputable def v16398 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2545 group7_2545_valid 0 ⟨7, 2545, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16399. -/
noncomputable def v16399 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2545 group7_2545_valid 1 ⟨7, 2545, 0, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16400. -/
noncomputable def v16400 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2545 group7_2545_valid 2 ⟨7, 2545, 0, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16401. -/
noncomputable def v16401 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2545 group7_2545_valid 3 ⟨7, 2545, 0, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16402. -/
noncomputable def v16402 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2545 group7_2545_valid 4 ⟨7, 2545, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16403. -/
noncomputable def v16403 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2545 group7_2545_valid 5 ⟨7, 2545, 4, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16404. -/
noncomputable def v16404 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2545 group7_2545_valid 6 ⟨7, 2545, 4, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16405. -/
noncomputable def v16405 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2545 group7_2545_valid 7 ⟨7, 2545, 4, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16406. -/
noncomputable def v16406 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2545 group7_2545_valid 8 ⟨7, 2545, 4, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16407. -/
noncomputable def v16407 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2545 group7_2545_valid 9 ⟨7, 2545, 4, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16408. -/
noncomputable def v16408 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2545 group7_2545_valid 10 ⟨7, 2545, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16409. -/
noncomputable def v16409 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2545 group7_2545_valid 11 ⟨7, 2545, 6, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16410. -/
noncomputable def v16410 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2545 group7_2545_valid 12 ⟨7, 2545, 6, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16411. -/
noncomputable def v16411 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2545 group7_2545_valid 13 ⟨7, 2545, 6, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16412. -/
noncomputable def v16412 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2545 group7_2545_valid 14 ⟨7, 2545, 8, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16413. -/
noncomputable def v16413 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2545 group7_2545_valid 15 ⟨7, 2545, 8, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16414. -/
noncomputable def v16414 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2545 group7_2545_valid 16 ⟨7, 2545, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 2546. -/
noncomputable def group7Mask2546 : List PatternKey := [⟨7, 2546, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2546, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2546, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2546, 1,
    7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2546, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2546, 1, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 2546, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2546, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 2546, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2546, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 2546, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2546, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2546,
    6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2546, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2546, 6, 8, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 2546, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2546, 7, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 2546, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2546, 7, 11, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 2546, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2546, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2546, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_2546_valid : ∀ k ∈ group7Mask2546, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (2546 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 16415. -/
noncomputable def v16415 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2546 group7_2546_valid 0 ⟨7, 2546, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16416. -/
noncomputable def v16416 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2546 group7_2546_valid 1 ⟨7, 2546, 1, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16417. -/
noncomputable def v16417 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2546 group7_2546_valid 2 ⟨7, 2546, 1, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16418. -/
noncomputable def v16418 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2546 group7_2546_valid 3 ⟨7, 2546, 1, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16419. -/
noncomputable def v16419 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2546 group7_2546_valid 4 ⟨7, 2546, 1, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16420. -/
noncomputable def v16420 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2546 group7_2546_valid 5 ⟨7, 2546, 1, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16421. -/
noncomputable def v16421 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2546 group7_2546_valid 6 ⟨7, 2546, 4, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16422. -/
noncomputable def v16422 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2546 group7_2546_valid 7 ⟨7, 2546, 4, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16423. -/
noncomputable def v16423 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2546 group7_2546_valid 8 ⟨7, 2546, 4, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16424. -/
noncomputable def v16424 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2546 group7_2546_valid 9 ⟨7, 2546, 4, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16425. -/
noncomputable def v16425 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2546 group7_2546_valid 10 ⟨7, 2546, 4, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16426. -/
noncomputable def v16426 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2546 group7_2546_valid 11 ⟨7, 2546, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16427. -/
noncomputable def v16427 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2546 group7_2546_valid 12 ⟨7, 2546, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16428. -/
noncomputable def v16428 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2546 group7_2546_valid 13 ⟨7, 2546, 6, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16429. -/
noncomputable def v16429 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2546 group7_2546_valid 14 ⟨7, 2546, 6, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16430. -/
noncomputable def v16430 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2546 group7_2546_valid 15 ⟨7, 2546, 6, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16431. -/
noncomputable def v16431 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2546 group7_2546_valid 16 ⟨7, 2546, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16432. -/
noncomputable def v16432 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2546 group7_2546_valid 17 ⟨7, 2546, 7, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16433. -/
noncomputable def v16433 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2546 group7_2546_valid 18 ⟨7, 2546, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16434. -/
noncomputable def v16434 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2546 group7_2546_valid 19 ⟨7, 2546, 8, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16435. -/
noncomputable def v16435 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2546 group7_2546_valid 20 ⟨7, 2546, 8, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16436. -/
noncomputable def v16436 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2546 group7_2546_valid 21 ⟨7, 2546, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 2547. -/
noncomputable def group7Mask2547 : List PatternKey := [⟨7, 2547, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2547, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2547, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2547, 0,
    6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2547, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2547, 0, 8, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 2547, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2547, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 2547, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2547, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 2547, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2547, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2547,
    1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2547, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2547, 4, 5, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2547, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2547, 4, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 2547, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2547, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 2547, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2547, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2547, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2547, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2547, 7,
    7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2547, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2547, 7, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 2547, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2547, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 2547, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_2547_valid : ∀ k ∈ group7Mask2547, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (2547 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 16437. -/
noncomputable def v16437 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2547 group7_2547_valid 0 ⟨7, 2547, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16438. -/
noncomputable def v16438 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2547 group7_2547_valid 1 ⟨7, 2547, 0, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16439. -/
noncomputable def v16439 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2547 group7_2547_valid 2 ⟨7, 2547, 0, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16440. -/
noncomputable def v16440 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2547 group7_2547_valid 3 ⟨7, 2547, 0, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16441. -/
noncomputable def v16441 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2547 group7_2547_valid 4 ⟨7, 2547, 0, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16442. -/
noncomputable def v16442 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2547 group7_2547_valid 5 ⟨7, 2547, 0, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16443. -/
noncomputable def v16443 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2547 group7_2547_valid 6 ⟨7, 2547, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16444. -/
noncomputable def v16444 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2547 group7_2547_valid 7 ⟨7, 2547, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16445. -/
noncomputable def v16445 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2547 group7_2547_valid 8 ⟨7, 2547, 1, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16446. -/
noncomputable def v16446 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2547 group7_2547_valid 9 ⟨7, 2547, 1, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16447. -/
noncomputable def v16447 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2547 group7_2547_valid 10 ⟨7, 2547, 1, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16448. -/
noncomputable def v16448 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2547 group7_2547_valid 11 ⟨7, 2547, 1, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16449. -/
noncomputable def v16449 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2547 group7_2547_valid 12 ⟨7, 2547, 1, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16450. -/
noncomputable def v16450 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2547 group7_2547_valid 13 ⟨7, 2547, 4, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16451. -/
noncomputable def v16451 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2547 group7_2547_valid 14 ⟨7, 2547, 4, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16452. -/
noncomputable def v16452 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2547 group7_2547_valid 15 ⟨7, 2547, 4, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16453. -/
noncomputable def v16453 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2547 group7_2547_valid 16 ⟨7, 2547, 4, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16454. -/
noncomputable def v16454 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2547 group7_2547_valid 17 ⟨7, 2547, 4, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16455. -/
noncomputable def v16455 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2547 group7_2547_valid 18 ⟨7, 2547, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16456. -/
noncomputable def v16456 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2547 group7_2547_valid 19 ⟨7, 2547, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16457. -/
noncomputable def v16457 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2547 group7_2547_valid 20 ⟨7, 2547, 6, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16458. -/
noncomputable def v16458 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2547 group7_2547_valid 21 ⟨7, 2547, 6, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16459. -/
noncomputable def v16459 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2547 group7_2547_valid 22 ⟨7, 2547, 6, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16460. -/
noncomputable def v16460 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2547 group7_2547_valid 23 ⟨7, 2547, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16461. -/
noncomputable def v16461 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2547 group7_2547_valid 24 ⟨7, 2547, 7, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16462. -/
noncomputable def v16462 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2547 group7_2547_valid 25 ⟨7, 2547, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16463. -/
noncomputable def v16463 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2547 group7_2547_valid 26 ⟨7, 2547, 8, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16464. -/
noncomputable def v16464 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2547 group7_2547_valid 27 ⟨7, 2547, 8, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16465. -/
noncomputable def v16465 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2547 group7_2547_valid 28 ⟨7, 2547, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 2550. -/
noncomputable def group7Mask2550 : List PatternKey := [⟨7, 2550, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2550, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2550, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2550, 1,
    6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2550, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2550, 1, 8, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 2550, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2550, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 2550, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2550, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 2550, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2550, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2550,
    6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2550, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2550, 6, 8, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 2550, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2550, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 2550, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2550, 11, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩]
theorem group7_2550_valid : ∀ k ∈ group7Mask2550, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (2550 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 16466. -/
noncomputable def v16466 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2550 group7_2550_valid 0 ⟨7, 2550, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16467. -/
noncomputable def v16467 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2550 group7_2550_valid 1 ⟨7, 2550, 1, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16468. -/
noncomputable def v16468 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2550 group7_2550_valid 2 ⟨7, 2550, 1, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16469. -/
noncomputable def v16469 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2550 group7_2550_valid 3 ⟨7, 2550, 1, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16470. -/
noncomputable def v16470 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2550 group7_2550_valid 4 ⟨7, 2550, 1, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16471. -/
noncomputable def v16471 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2550 group7_2550_valid 5 ⟨7, 2550, 1, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16472. -/
noncomputable def v16472 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2550 group7_2550_valid 6 ⟨7, 2550, 1, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16473. -/
noncomputable def v16473 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2550 group7_2550_valid 7 ⟨7, 2550, 4, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16474. -/
noncomputable def v16474 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2550 group7_2550_valid 8 ⟨7, 2550, 4, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16475. -/
noncomputable def v16475 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2550 group7_2550_valid 9 ⟨7, 2550, 4, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16476. -/
noncomputable def v16476 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2550 group7_2550_valid 10 ⟨7, 2550, 4, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16477. -/
noncomputable def v16477 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2550 group7_2550_valid 11 ⟨7, 2550, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16478. -/
noncomputable def v16478 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2550 group7_2550_valid 12 ⟨7, 2550, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16479. -/
noncomputable def v16479 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2550 group7_2550_valid 13 ⟨7, 2550, 6, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16480. -/
noncomputable def v16480 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2550 group7_2550_valid 14 ⟨7, 2550, 6, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16481. -/
noncomputable def v16481 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2550 group7_2550_valid 15 ⟨7, 2550, 6, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16482. -/
noncomputable def v16482 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2550 group7_2550_valid 16 ⟨7, 2550, 8, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16483. -/
noncomputable def v16483 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2550 group7_2550_valid 17 ⟨7, 2550, 8, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16484. -/
noncomputable def v16484 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2550 group7_2550_valid 18 ⟨7, 2550, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 2551. -/
noncomputable def group7Mask2551 : List PatternKey := [⟨7, 2551, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2551, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2551, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2551, 0,
    6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2551, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2551, 0, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 2551, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2551, 1, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 2551, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2551, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 2551, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2551, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2551,
    1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2551, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2551, 4, 5, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2551, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2551, 4, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 2551, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2551, 6, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 2551, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2551, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2551, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2551, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2551, 8,
    11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2551, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_2551_valid : ∀ k ∈ group7Mask2551, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (2551 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 16485. -/
noncomputable def v16485 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2551 group7_2551_valid 0 ⟨7, 2551, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16486. -/
noncomputable def v16486 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2551 group7_2551_valid 1 ⟨7, 2551, 0, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16487. -/
noncomputable def v16487 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2551 group7_2551_valid 2 ⟨7, 2551, 0, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16488. -/
noncomputable def v16488 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2551 group7_2551_valid 3 ⟨7, 2551, 0, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16489. -/
noncomputable def v16489 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2551 group7_2551_valid 4 ⟨7, 2551, 0, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16490. -/
noncomputable def v16490 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2551 group7_2551_valid 5 ⟨7, 2551, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16491. -/
noncomputable def v16491 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2551 group7_2551_valid 6 ⟨7, 2551, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16492. -/
noncomputable def v16492 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2551 group7_2551_valid 7 ⟨7, 2551, 1, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16493. -/
noncomputable def v16493 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2551 group7_2551_valid 8 ⟨7, 2551, 1, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16494. -/
noncomputable def v16494 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2551 group7_2551_valid 9 ⟨7, 2551, 1, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16495. -/
noncomputable def v16495 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2551 group7_2551_valid 10 ⟨7, 2551, 1, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16496. -/
noncomputable def v16496 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2551 group7_2551_valid 11 ⟨7, 2551, 1, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16497. -/
noncomputable def v16497 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2551 group7_2551_valid 12 ⟨7, 2551, 1, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16498. -/
noncomputable def v16498 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2551 group7_2551_valid 13 ⟨7, 2551, 4, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16499. -/
noncomputable def v16499 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2551 group7_2551_valid 14 ⟨7, 2551, 4, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16500. -/
noncomputable def v16500 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2551 group7_2551_valid 15 ⟨7, 2551, 4, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16501. -/
noncomputable def v16501 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2551 group7_2551_valid 16 ⟨7, 2551, 4, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16502. -/
noncomputable def v16502 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2551 group7_2551_valid 17 ⟨7, 2551, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16503. -/
noncomputable def v16503 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2551 group7_2551_valid 18 ⟨7, 2551, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16504. -/
noncomputable def v16504 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2551 group7_2551_valid 19 ⟨7, 2551, 6, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16505. -/
noncomputable def v16505 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2551 group7_2551_valid 20 ⟨7, 2551, 6, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16506. -/
noncomputable def v16506 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2551 group7_2551_valid 21 ⟨7, 2551, 6, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16507. -/
noncomputable def v16507 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2551 group7_2551_valid 22 ⟨7, 2551, 8, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16508. -/
noncomputable def v16508 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2551 group7_2551_valid 23 ⟨7, 2551, 8, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16509. -/
noncomputable def v16509 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2551 group7_2551_valid 24 ⟨7, 2551, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 2552. -/
noncomputable def group7Mask2552 : List PatternKey := [⟨7, 2552, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2552, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2552, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2552, 3,
    8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2552, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2552, 4, 4, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 2552, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2552, 4, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 2552, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2552, 4, 11, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 2552, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2552, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2552, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2552, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2552, 8,
    8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2552, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2552, 11, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩]
theorem group7_2552_valid : ∀ k ∈ group7Mask2552, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (2552 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 16510. -/
noncomputable def v16510 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2552 group7_2552_valid 0 ⟨7, 2552, 3, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16511. -/
noncomputable def v16511 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2552 group7_2552_valid 1 ⟨7, 2552, 3, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16512. -/
noncomputable def v16512 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2552 group7_2552_valid 2 ⟨7, 2552, 3, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16513. -/
noncomputable def v16513 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2552 group7_2552_valid 3 ⟨7, 2552, 3, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16514. -/
noncomputable def v16514 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2552 group7_2552_valid 4 ⟨7, 2552, 3, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16515. -/
noncomputable def v16515 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2552 group7_2552_valid 5 ⟨7, 2552, 4, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16516. -/
noncomputable def v16516 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2552 group7_2552_valid 6 ⟨7, 2552, 4, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16517. -/
noncomputable def v16517 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2552 group7_2552_valid 7 ⟨7, 2552, 4, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16518. -/
noncomputable def v16518 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2552 group7_2552_valid 8 ⟨7, 2552, 4, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16519. -/
noncomputable def v16519 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2552 group7_2552_valid 9 ⟨7, 2552, 4, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16520. -/
noncomputable def v16520 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2552 group7_2552_valid 10 ⟨7, 2552, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16521. -/
noncomputable def v16521 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2552 group7_2552_valid 11 ⟨7, 2552, 6, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16522. -/
noncomputable def v16522 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2552 group7_2552_valid 12 ⟨7, 2552, 6, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16523. -/
noncomputable def v16523 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2552 group7_2552_valid 13 ⟨7, 2552, 6, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16524. -/
noncomputable def v16524 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2552 group7_2552_valid 14 ⟨7, 2552, 8, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16525. -/
noncomputable def v16525 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2552 group7_2552_valid 15 ⟨7, 2552, 8, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16526. -/
noncomputable def v16526 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2552 group7_2552_valid 16 ⟨7, 2552, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 2553. -/
noncomputable def group7Mask2553 : List PatternKey := [⟨7, 2553, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2553, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2553, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2553, 0,
    6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2553, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2553, 0, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 2553, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2553, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 2553, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2553, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 2553, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2553, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2553,
    4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2553, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2553, 4, 8, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 2553, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2553, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 2553, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2553, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 2553, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2553, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2553,
    8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2553, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_2553_valid : ∀ k ∈ group7Mask2553, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (2553 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 16527. -/
noncomputable def v16527 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2553 group7_2553_valid 0 ⟨7, 2553, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16528. -/
noncomputable def v16528 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2553 group7_2553_valid 1 ⟨7, 2553, 0, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16529. -/
noncomputable def v16529 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2553 group7_2553_valid 2 ⟨7, 2553, 0, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16530. -/
noncomputable def v16530 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2553 group7_2553_valid 3 ⟨7, 2553, 0, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16531. -/
noncomputable def v16531 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2553 group7_2553_valid 4 ⟨7, 2553, 0, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16532. -/
noncomputable def v16532 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2553 group7_2553_valid 5 ⟨7, 2553, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16533. -/
noncomputable def v16533 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2553 group7_2553_valid 6 ⟨7, 2553, 3, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16534. -/
noncomputable def v16534 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2553 group7_2553_valid 7 ⟨7, 2553, 3, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16535. -/
noncomputable def v16535 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2553 group7_2553_valid 8 ⟨7, 2553, 3, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16536. -/
noncomputable def v16536 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2553 group7_2553_valid 9 ⟨7, 2553, 3, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16537. -/
noncomputable def v16537 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2553 group7_2553_valid 10 ⟨7, 2553, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16538. -/
noncomputable def v16538 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2553 group7_2553_valid 11 ⟨7, 2553, 4, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16539. -/
noncomputable def v16539 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2553 group7_2553_valid 12 ⟨7, 2553, 4, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16540. -/
noncomputable def v16540 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2553 group7_2553_valid 13 ⟨7, 2553, 4, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16541. -/
noncomputable def v16541 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2553 group7_2553_valid 14 ⟨7, 2553, 4, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16542. -/
noncomputable def v16542 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2553 group7_2553_valid 15 ⟨7, 2553, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16543. -/
noncomputable def v16543 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2553 group7_2553_valid 16 ⟨7, 2553, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16544. -/
noncomputable def v16544 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2553 group7_2553_valid 17 ⟨7, 2553, 6, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16545. -/
noncomputable def v16545 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2553 group7_2553_valid 18 ⟨7, 2553, 6, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16546. -/
noncomputable def v16546 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2553 group7_2553_valid 19 ⟨7, 2553, 6, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16547. -/
noncomputable def v16547 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2553 group7_2553_valid 20 ⟨7, 2553, 8, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16548. -/
noncomputable def v16548 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2553 group7_2553_valid 21 ⟨7, 2553, 8, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16549. -/
noncomputable def v16549 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2553 group7_2553_valid 22 ⟨7, 2553, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 2554. -/
noncomputable def group7Mask2554 : List PatternKey := [⟨7, 2554, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2554, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2554, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2554, 1,
    6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2554, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2554, 1, 8, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 2554, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2554, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 2554, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2554, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 2554, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2554, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2554,
    3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2554, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2554, 4, 5, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2554, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2554, 4, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 2554, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2554, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 2554, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2554, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2554, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2554, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2554, 7,
    7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2554, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2554, 7, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 2554, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2554, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 2554, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_2554_valid : ∀ k ∈ group7Mask2554, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (2554 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 16550. -/
noncomputable def v16550 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2554 group7_2554_valid 0 ⟨7, 2554, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16551. -/
noncomputable def v16551 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2554 group7_2554_valid 1 ⟨7, 2554, 1, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16552. -/
noncomputable def v16552 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2554 group7_2554_valid 2 ⟨7, 2554, 1, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16553. -/
noncomputable def v16553 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2554 group7_2554_valid 3 ⟨7, 2554, 1, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16554. -/
noncomputable def v16554 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2554 group7_2554_valid 4 ⟨7, 2554, 1, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16555. -/
noncomputable def v16555 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2554 group7_2554_valid 5 ⟨7, 2554, 1, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16556. -/
noncomputable def v16556 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2554 group7_2554_valid 6 ⟨7, 2554, 1, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16557. -/
noncomputable def v16557 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2554 group7_2554_valid 7 ⟨7, 2554, 3, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16558. -/
noncomputable def v16558 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2554 group7_2554_valid 8 ⟨7, 2554, 3, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16559. -/
noncomputable def v16559 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2554 group7_2554_valid 9 ⟨7, 2554, 3, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16560. -/
noncomputable def v16560 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2554 group7_2554_valid 10 ⟨7, 2554, 3, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16561. -/
noncomputable def v16561 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2554 group7_2554_valid 11 ⟨7, 2554, 3, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16562. -/
noncomputable def v16562 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2554 group7_2554_valid 12 ⟨7, 2554, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16563. -/
noncomputable def v16563 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2554 group7_2554_valid 13 ⟨7, 2554, 4, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16564. -/
noncomputable def v16564 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2554 group7_2554_valid 14 ⟨7, 2554, 4, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16565. -/
noncomputable def v16565 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2554 group7_2554_valid 15 ⟨7, 2554, 4, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16566. -/
noncomputable def v16566 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2554 group7_2554_valid 16 ⟨7, 2554, 4, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16567. -/
noncomputable def v16567 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2554 group7_2554_valid 17 ⟨7, 2554, 4, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16568. -/
noncomputable def v16568 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2554 group7_2554_valid 18 ⟨7, 2554, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16569. -/
noncomputable def v16569 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2554 group7_2554_valid 19 ⟨7, 2554, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16570. -/
noncomputable def v16570 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2554 group7_2554_valid 20 ⟨7, 2554, 6, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16571. -/
noncomputable def v16571 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2554 group7_2554_valid 21 ⟨7, 2554, 6, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16572. -/
noncomputable def v16572 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2554 group7_2554_valid 22 ⟨7, 2554, 6, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16573. -/
noncomputable def v16573 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2554 group7_2554_valid 23 ⟨7, 2554, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16574. -/
noncomputable def v16574 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2554 group7_2554_valid 24 ⟨7, 2554, 7, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16575. -/
noncomputable def v16575 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2554 group7_2554_valid 25 ⟨7, 2554, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16576. -/
noncomputable def v16576 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2554 group7_2554_valid 26 ⟨7, 2554, 8, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16577. -/
noncomputable def v16577 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2554 group7_2554_valid 27 ⟨7, 2554, 8, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16578. -/
noncomputable def v16578 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2554 group7_2554_valid 28 ⟨7, 2554, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 2555. -/
noncomputable def group7Mask2555 : List PatternKey := [⟨7, 2555, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2555, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2555, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2555, 0,
    4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2555, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2555, 0, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 2555, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2555, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 2555, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2555, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 2555, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2555, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2555,
    1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2555, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2555, 1, 11, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2555, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2555, 3, 4, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 2555, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2555, 3, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 2555, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2555, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2555, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2555, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2555, 4,
    6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2555, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2555, 4, 8, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 2555, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2555, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 2555, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2555, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 2555, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2555, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2555,
    7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2555, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2555, 8, 8, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2555, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2555, 11, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩]
theorem group7_2555_valid : ∀ k ∈ group7Mask2555, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (2555 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 16579. -/
noncomputable def v16579 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2555 group7_2555_valid 0 ⟨7, 2555, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16580. -/
noncomputable def v16580 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2555 group7_2555_valid 1 ⟨7, 2555, 0, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16581. -/
noncomputable def v16581 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2555 group7_2555_valid 2 ⟨7, 2555, 0, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16582. -/
noncomputable def v16582 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2555 group7_2555_valid 3 ⟨7, 2555, 0, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16583. -/
noncomputable def v16583 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2555 group7_2555_valid 4 ⟨7, 2555, 0, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16584. -/
noncomputable def v16584 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2555 group7_2555_valid 5 ⟨7, 2555, 0, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16585. -/
noncomputable def v16585 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2555 group7_2555_valid 6 ⟨7, 2555, 0, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16586. -/
noncomputable def v16586 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2555 group7_2555_valid 7 ⟨7, 2555, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16587. -/
noncomputable def v16587 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2555 group7_2555_valid 8 ⟨7, 2555, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16588. -/
noncomputable def v16588 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2555 group7_2555_valid 9 ⟨7, 2555, 1, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16589. -/
noncomputable def v16589 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2555 group7_2555_valid 10 ⟨7, 2555, 1, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16590. -/
noncomputable def v16590 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2555 group7_2555_valid 11 ⟨7, 2555, 1, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16591. -/
noncomputable def v16591 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2555 group7_2555_valid 12 ⟨7, 2555, 1, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16592. -/
noncomputable def v16592 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2555 group7_2555_valid 13 ⟨7, 2555, 1, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16593. -/
noncomputable def v16593 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2555 group7_2555_valid 14 ⟨7, 2555, 1, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16594. -/
noncomputable def v16594 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2555 group7_2555_valid 15 ⟨7, 2555, 3, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16595. -/
noncomputable def v16595 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2555 group7_2555_valid 16 ⟨7, 2555, 3, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16596. -/
noncomputable def v16596 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2555 group7_2555_valid 17 ⟨7, 2555, 3, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16597. -/
noncomputable def v16597 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2555 group7_2555_valid 18 ⟨7, 2555, 3, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16598. -/
noncomputable def v16598 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2555 group7_2555_valid 19 ⟨7, 2555, 3, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16599. -/
noncomputable def v16599 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2555 group7_2555_valid 20 ⟨7, 2555, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16600. -/
noncomputable def v16600 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2555 group7_2555_valid 21 ⟨7, 2555, 4, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16601. -/
noncomputable def v16601 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2555 group7_2555_valid 22 ⟨7, 2555, 4, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16602. -/
noncomputable def v16602 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2555 group7_2555_valid 23 ⟨7, 2555, 4, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16603. -/
noncomputable def v16603 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2555 group7_2555_valid 24 ⟨7, 2555, 4, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16604. -/
noncomputable def v16604 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2555 group7_2555_valid 25 ⟨7, 2555, 4, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16605. -/
noncomputable def v16605 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2555 group7_2555_valid 26 ⟨7, 2555, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16606. -/
noncomputable def v16606 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2555 group7_2555_valid 27 ⟨7, 2555, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16607. -/
noncomputable def v16607 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2555 group7_2555_valid 28 ⟨7, 2555, 6, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16608. -/
noncomputable def v16608 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2555 group7_2555_valid 29 ⟨7, 2555, 6, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16609. -/
noncomputable def v16609 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2555 group7_2555_valid 30 ⟨7, 2555, 6, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16610. -/
noncomputable def v16610 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2555 group7_2555_valid 31 ⟨7, 2555, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16611. -/
noncomputable def v16611 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2555 group7_2555_valid 32 ⟨7, 2555, 7, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16612. -/
noncomputable def v16612 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2555 group7_2555_valid 33 ⟨7, 2555, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16613. -/
noncomputable def v16613 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2555 group7_2555_valid 34 ⟨7, 2555, 8, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16614. -/
noncomputable def v16614 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2555 group7_2555_valid 35 ⟨7, 2555, 8, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16615. -/
noncomputable def v16615 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2555 group7_2555_valid 36 ⟨7, 2555, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
end EN.Certificate.SharedKeys
