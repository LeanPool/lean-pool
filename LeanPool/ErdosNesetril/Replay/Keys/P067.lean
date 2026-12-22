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
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0120570

/-! Certify the serialized canonical keys of the patterns used in the replay. -/

@[expose] public section

namespace EN.Certificate.SharedKeys
/-- The canonical keys on 7 active vertices and adjacency mask 120445. -/
noncomputable def group7Mask120445 : List PatternKey := [⟨7, 120445, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 120445, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120445, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120445, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120445, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120445, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120445, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120445, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120445, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120445, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120445, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120445, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120445, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120445, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120445, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120445, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120445, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120445, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120445, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120445, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120445, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120445, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120445, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120445, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120445, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120445, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120445, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120445, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120445, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120445, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120445, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120445, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120445, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120445, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120445, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120445, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120445, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120445, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120445, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120445, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120445, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120445, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120445, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120445, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120445, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120445, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120445, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120445, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120445, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120445, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120445, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120445, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120445, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120445, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120445, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120445, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120445, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120445, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120445, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120445, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120445, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120445, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120445, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120445, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120445, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120445, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120445, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120445, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120445, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120445, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120445, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120445, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120445, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120445, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120445, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120445, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120445, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120445, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_120445_valid : ∀ k ∈ group7Mask120445, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (120445 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 40992. -/
noncomputable def v40992 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 0 ⟨7, 120445, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40993. -/
noncomputable def v40993 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 1 ⟨7, 120445, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40994. -/
noncomputable def v40994 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 2 ⟨7, 120445, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40995. -/
noncomputable def v40995 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 3 ⟨7, 120445, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40996. -/
noncomputable def v40996 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 4 ⟨7, 120445, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40997. -/
noncomputable def v40997 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 5 ⟨7, 120445, 0, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40998. -/
noncomputable def v40998 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 6 ⟨7, 120445, 0, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40999. -/
noncomputable def v40999 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 7 ⟨7, 120445, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41000. -/
noncomputable def v41000 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 8 ⟨7, 120445, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41001. -/
noncomputable def v41001 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 9 ⟨7, 120445, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41002. -/
noncomputable def v41002 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 10 ⟨7, 120445, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41003. -/
noncomputable def v41003 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 11 ⟨7, 120445, 0, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41004. -/
noncomputable def v41004 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 12 ⟨7, 120445, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41005. -/
noncomputable def v41005 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 13 ⟨7, 120445, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41006. -/
noncomputable def v41006 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 14 ⟨7, 120445, 2, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41007. -/
noncomputable def v41007 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 15 ⟨7, 120445, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41008. -/
noncomputable def v41008 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 16 ⟨7, 120445, 2, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41009. -/
noncomputable def v41009 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 17 ⟨7, 120445, 2, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41010. -/
noncomputable def v41010 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 18 ⟨7, 120445, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41011. -/
noncomputable def v41011 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 19 ⟨7, 120445, 2, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41012. -/
noncomputable def v41012 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 20 ⟨7, 120445, 2, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41013. -/
noncomputable def v41013 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 21 ⟨7, 120445, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41014. -/
noncomputable def v41014 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 22 ⟨7, 120445, 2, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41015. -/
noncomputable def v41015 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 23 ⟨7, 120445, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41016. -/
noncomputable def v41016 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 24 ⟨7, 120445, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41017. -/
noncomputable def v41017 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 25 ⟨7, 120445, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41018. -/
noncomputable def v41018 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 26 ⟨7, 120445, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41019. -/
noncomputable def v41019 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 27 ⟨7, 120445, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41020. -/
noncomputable def v41020 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 28 ⟨7, 120445, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41021. -/
noncomputable def v41021 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 29 ⟨7, 120445, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41022. -/
noncomputable def v41022 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 30 ⟨7, 120445, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41023. -/
noncomputable def v41023 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 31 ⟨7, 120445, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41024. -/
noncomputable def v41024 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 32 ⟨7, 120445, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41025. -/
noncomputable def v41025 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 33 ⟨7, 120445, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41026. -/
noncomputable def v41026 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 34 ⟨7, 120445, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41027. -/
noncomputable def v41027 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 35 ⟨7, 120445, 4, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41028. -/
noncomputable def v41028 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 36 ⟨7, 120445, 4, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41029. -/
noncomputable def v41029 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 37 ⟨7, 120445, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41030. -/
noncomputable def v41030 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 38 ⟨7, 120445, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41031. -/
noncomputable def v41031 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 39 ⟨7, 120445, 4, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41032. -/
noncomputable def v41032 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 40 ⟨7, 120445, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41033. -/
noncomputable def v41033 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 41 ⟨7, 120445, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41034. -/
noncomputable def v41034 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 42 ⟨7, 120445, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41035. -/
noncomputable def v41035 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 43 ⟨7, 120445, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41036. -/
noncomputable def v41036 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 44 ⟨7, 120445, 5, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41037. -/
noncomputable def v41037 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 45 ⟨7, 120445, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41038. -/
noncomputable def v41038 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 46 ⟨7, 120445, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41039. -/
noncomputable def v41039 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 47 ⟨7, 120445, 5, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41040. -/
noncomputable def v41040 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 48 ⟨7, 120445, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41041. -/
noncomputable def v41041 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 49 ⟨7, 120445, 5, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41042. -/
noncomputable def v41042 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 50 ⟨7, 120445, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41043. -/
noncomputable def v41043 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 51 ⟨7, 120445, 6, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41044. -/
noncomputable def v41044 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 52 ⟨7, 120445, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41045. -/
noncomputable def v41045 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 53 ⟨7, 120445, 6, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41046. -/
noncomputable def v41046 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 54 ⟨7, 120445, 6, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41047. -/
noncomputable def v41047 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 55 ⟨7, 120445, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41048. -/
noncomputable def v41048 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 56 ⟨7, 120445, 6, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41049. -/
noncomputable def v41049 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 57 ⟨7, 120445, 9, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41050. -/
noncomputable def v41050 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 58 ⟨7, 120445, 9, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41051. -/
noncomputable def v41051 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 59 ⟨7, 120445, 9, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41052. -/
noncomputable def v41052 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 60 ⟨7, 120445, 9, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41053. -/
noncomputable def v41053 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 61 ⟨7, 120445, 9, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41054. -/
noncomputable def v41054 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 62 ⟨7, 120445, 9, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41055. -/
noncomputable def v41055 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 63 ⟨7, 120445, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41056. -/
noncomputable def v41056 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 64 ⟨7, 120445, 10, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41057. -/
noncomputable def v41057 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 65 ⟨7, 120445, 10, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41058. -/
noncomputable def v41058 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 66 ⟨7, 120445, 10, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41059. -/
noncomputable def v41059 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 67 ⟨7, 120445, 10, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41060. -/
noncomputable def v41060 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 68 ⟨7, 120445, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41061. -/
noncomputable def v41061 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 69 ⟨7, 120445, 12, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41062. -/
noncomputable def v41062 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 70 ⟨7, 120445, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41063. -/
noncomputable def v41063 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 71 ⟨7, 120445, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41064. -/
noncomputable def v41064 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 72 ⟨7, 120445, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41065. -/
noncomputable def v41065 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 73 ⟨7, 120445, 14, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41066. -/
noncomputable def v41066 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 74 ⟨7, 120445, 14, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41067. -/
noncomputable def v41067 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 75 ⟨7, 120445, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41068. -/
noncomputable def v41068 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 76 ⟨7, 120445, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41069. -/
noncomputable def v41069 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120445 group7_120445_valid 77 ⟨7, 120445, 16, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 120447. -/
noncomputable def group7Mask120447 : List PatternKey := [⟨7, 120447, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 120447, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120447, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120447, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120447, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120447, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120447, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120447, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120447, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120447, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120447, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120447, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120447, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120447, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120447, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120447, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120447, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120447, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120447, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120447, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120447, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120447, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120447, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120447, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120447, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120447, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120447, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120447, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120447, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120447, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120447, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120447, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120447, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120447, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120447, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120447, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120447, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120447, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120447, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120447, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120447, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120447, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120447, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120447, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120447, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120447, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120447, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120447, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120447, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120447, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120447, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_120447_valid : ∀ k ∈ group7Mask120447, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (120447 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 41070. -/
noncomputable def v41070 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120447 group7_120447_valid 0 ⟨7, 120447, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41071. -/
noncomputable def v41071 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120447 group7_120447_valid 1 ⟨7, 120447, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41072. -/
noncomputable def v41072 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120447 group7_120447_valid 2 ⟨7, 120447, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41073. -/
noncomputable def v41073 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120447 group7_120447_valid 3 ⟨7, 120447, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41074. -/
noncomputable def v41074 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120447 group7_120447_valid 4 ⟨7, 120447, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41075. -/
noncomputable def v41075 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120447 group7_120447_valid 5 ⟨7, 120447, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41076. -/
noncomputable def v41076 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120447 group7_120447_valid 6 ⟨7, 120447, 0, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41077. -/
noncomputable def v41077 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120447 group7_120447_valid 7 ⟨7, 120447, 0, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41078. -/
noncomputable def v41078 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120447 group7_120447_valid 8 ⟨7, 120447, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41079. -/
noncomputable def v41079 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120447 group7_120447_valid 9 ⟨7, 120447, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41080. -/
noncomputable def v41080 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120447 group7_120447_valid 10 ⟨7, 120447, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41081. -/
noncomputable def v41081 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120447 group7_120447_valid 11 ⟨7, 120447, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41082. -/
noncomputable def v41082 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120447 group7_120447_valid 12 ⟨7, 120447, 0, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41083. -/
noncomputable def v41083 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120447 group7_120447_valid 13 ⟨7, 120447, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41084. -/
noncomputable def v41084 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120447 group7_120447_valid 14 ⟨7, 120447, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41085. -/
noncomputable def v41085 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120447 group7_120447_valid 15 ⟨7, 120447, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41086. -/
noncomputable def v41086 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120447 group7_120447_valid 16 ⟨7, 120447, 2, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41087. -/
noncomputable def v41087 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120447 group7_120447_valid 17 ⟨7, 120447, 2, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41088. -/
noncomputable def v41088 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120447 group7_120447_valid 18 ⟨7, 120447, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41089. -/
noncomputable def v41089 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120447 group7_120447_valid 19 ⟨7, 120447, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41090. -/
noncomputable def v41090 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120447 group7_120447_valid 20 ⟨7, 120447, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41091. -/
noncomputable def v41091 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120447 group7_120447_valid 21 ⟨7, 120447, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41092. -/
noncomputable def v41092 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120447 group7_120447_valid 22 ⟨7, 120447, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41093. -/
noncomputable def v41093 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120447 group7_120447_valid 23 ⟨7, 120447, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41094. -/
noncomputable def v41094 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120447 group7_120447_valid 24 ⟨7, 120447, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41095. -/
noncomputable def v41095 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120447 group7_120447_valid 25 ⟨7, 120447, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41096. -/
noncomputable def v41096 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120447 group7_120447_valid 26 ⟨7, 120447, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41097. -/
noncomputable def v41097 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120447 group7_120447_valid 27 ⟨7, 120447, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41098. -/
noncomputable def v41098 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120447 group7_120447_valid 28 ⟨7, 120447, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41099. -/
noncomputable def v41099 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120447 group7_120447_valid 29 ⟨7, 120447, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41100. -/
noncomputable def v41100 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120447 group7_120447_valid 30 ⟨7, 120447, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41101. -/
noncomputable def v41101 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120447 group7_120447_valid 31 ⟨7, 120447, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41102. -/
noncomputable def v41102 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120447 group7_120447_valid 32 ⟨7, 120447, 5, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41103. -/
noncomputable def v41103 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120447 group7_120447_valid 33 ⟨7, 120447, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41104. -/
noncomputable def v41104 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120447 group7_120447_valid 34 ⟨7, 120447, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41105. -/
noncomputable def v41105 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120447 group7_120447_valid 35 ⟨7, 120447, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41106. -/
noncomputable def v41106 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120447 group7_120447_valid 36 ⟨7, 120447, 6, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41107. -/
noncomputable def v41107 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120447 group7_120447_valid 37 ⟨7, 120447, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41108. -/
noncomputable def v41108 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120447 group7_120447_valid 38 ⟨7, 120447, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41109. -/
noncomputable def v41109 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120447 group7_120447_valid 39 ⟨7, 120447, 9, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41110. -/
noncomputable def v41110 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120447 group7_120447_valid 40 ⟨7, 120447, 9, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41111. -/
noncomputable def v41111 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120447 group7_120447_valid 41 ⟨7, 120447, 9, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41112. -/
noncomputable def v41112 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120447 group7_120447_valid 42 ⟨7, 120447, 9, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41113. -/
noncomputable def v41113 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120447 group7_120447_valid 43 ⟨7, 120447, 9, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41114. -/
noncomputable def v41114 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120447 group7_120447_valid 44 ⟨7, 120447, 9, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41115. -/
noncomputable def v41115 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120447 group7_120447_valid 45 ⟨7, 120447, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41116. -/
noncomputable def v41116 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120447 group7_120447_valid 46 ⟨7, 120447, 10, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41117. -/
noncomputable def v41117 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120447 group7_120447_valid 47 ⟨7, 120447, 10, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41118. -/
noncomputable def v41118 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120447 group7_120447_valid 48 ⟨7, 120447, 10, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41119. -/
noncomputable def v41119 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120447 group7_120447_valid 49 ⟨7, 120447, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41120. -/
noncomputable def v41120 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120447 group7_120447_valid 50 ⟨7, 120447, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 120568. -/
noncomputable def group7Mask120568 : List PatternKey := [⟨7, 120568, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 120568, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120568, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120568, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120568, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120568, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120568, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120568, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120568, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120568, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120568, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120568, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120568, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120568, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120568, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120568, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120568, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120568, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120568, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120568, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120568, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120568, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_120568_valid : ∀ k ∈ group7Mask120568, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (120568 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 41121. -/
noncomputable def v41121 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120568 group7_120568_valid 0 ⟨7, 120568, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41122. -/
noncomputable def v41122 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120568 group7_120568_valid 1 ⟨7, 120568, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41123. -/
noncomputable def v41123 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120568 group7_120568_valid 2 ⟨7, 120568, 3, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41124. -/
noncomputable def v41124 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120568 group7_120568_valid 3 ⟨7, 120568, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41125. -/
noncomputable def v41125 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120568 group7_120568_valid 4 ⟨7, 120568, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41126. -/
noncomputable def v41126 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120568 group7_120568_valid 5 ⟨7, 120568, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41127. -/
noncomputable def v41127 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120568 group7_120568_valid 6 ⟨7, 120568, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41128. -/
noncomputable def v41128 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120568 group7_120568_valid 7 ⟨7, 120568, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41129. -/
noncomputable def v41129 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120568 group7_120568_valid 8 ⟨7, 120568, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41130. -/
noncomputable def v41130 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120568 group7_120568_valid 9 ⟨7, 120568, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41131. -/
noncomputable def v41131 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120568 group7_120568_valid 10 ⟨7, 120568, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41132. -/
noncomputable def v41132 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120568 group7_120568_valid 11 ⟨7, 120568, 4, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41133. -/
noncomputable def v41133 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120568 group7_120568_valid 12 ⟨7, 120568, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41134. -/
noncomputable def v41134 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120568 group7_120568_valid 13 ⟨7, 120568, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41135. -/
noncomputable def v41135 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120568 group7_120568_valid 14 ⟨7, 120568, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41136. -/
noncomputable def v41136 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120568 group7_120568_valid 15 ⟨7, 120568, 6, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41137. -/
noncomputable def v41137 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120568 group7_120568_valid 16 ⟨7, 120568, 6, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41138. -/
noncomputable def v41138 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120568 group7_120568_valid 17 ⟨7, 120568, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41139. -/
noncomputable def v41139 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120568 group7_120568_valid 18 ⟨7, 120568, 6, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41140. -/
noncomputable def v41140 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120568 group7_120568_valid 19 ⟨7, 120568, 6, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41141. -/
noncomputable def v41141 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120568 group7_120568_valid 20 ⟨7, 120568, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41142. -/
noncomputable def v41142 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120568 group7_120568_valid 21 ⟨7, 120568, 14, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 120569. -/
noncomputable def group7Mask120569 : List PatternKey := [⟨7, 120569, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 120569, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120569, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120569, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120569, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120569, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120569, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120569, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120569, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120569, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120569, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120569, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120569, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120569, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120569, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120569, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120569, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120569, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120569, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120569, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120569, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120569, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120569, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120569, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120569, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120569, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120569, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120569, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120569, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120569, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120569, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120569, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120569, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120569, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120569, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120569, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120569, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120569, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120569, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120569, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120569, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120569, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120569, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_120569_valid : ∀ k ∈ group7Mask120569, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (120569 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 41143. -/
noncomputable def v41143 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120569 group7_120569_valid 0 ⟨7, 120569, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41144. -/
noncomputable def v41144 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120569 group7_120569_valid 1 ⟨7, 120569, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41145. -/
noncomputable def v41145 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120569 group7_120569_valid 2 ⟨7, 120569, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41146. -/
noncomputable def v41146 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120569 group7_120569_valid 3 ⟨7, 120569, 0, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41147. -/
noncomputable def v41147 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120569 group7_120569_valid 4 ⟨7, 120569, 0, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41148. -/
noncomputable def v41148 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120569 group7_120569_valid 5 ⟨7, 120569, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41149. -/
noncomputable def v41149 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120569 group7_120569_valid 6 ⟨7, 120569, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41150. -/
noncomputable def v41150 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120569 group7_120569_valid 7 ⟨7, 120569, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41151. -/
noncomputable def v41151 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120569 group7_120569_valid 8 ⟨7, 120569, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41152. -/
noncomputable def v41152 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120569 group7_120569_valid 9 ⟨7, 120569, 3, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41153. -/
noncomputable def v41153 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120569 group7_120569_valid 10 ⟨7, 120569, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41154. -/
noncomputable def v41154 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120569 group7_120569_valid 11 ⟨7, 120569, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41155. -/
noncomputable def v41155 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120569 group7_120569_valid 12 ⟨7, 120569, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41156. -/
noncomputable def v41156 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120569 group7_120569_valid 13 ⟨7, 120569, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41157. -/
noncomputable def v41157 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120569 group7_120569_valid 14 ⟨7, 120569, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41158. -/
noncomputable def v41158 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120569 group7_120569_valid 15 ⟨7, 120569, 4, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41159. -/
noncomputable def v41159 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120569 group7_120569_valid 16 ⟨7, 120569, 4, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41160. -/
noncomputable def v41160 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120569 group7_120569_valid 17 ⟨7, 120569, 4, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41161. -/
noncomputable def v41161 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120569 group7_120569_valid 18 ⟨7, 120569, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41162. -/
noncomputable def v41162 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120569 group7_120569_valid 19 ⟨7, 120569, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41163. -/
noncomputable def v41163 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120569 group7_120569_valid 20 ⟨7, 120569, 4, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41164. -/
noncomputable def v41164 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120569 group7_120569_valid 21 ⟨7, 120569, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41165. -/
noncomputable def v41165 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120569 group7_120569_valid 22 ⟨7, 120569, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41166. -/
noncomputable def v41166 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120569 group7_120569_valid 23 ⟨7, 120569, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41167. -/
noncomputable def v41167 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120569 group7_120569_valid 24 ⟨7, 120569, 6, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41168. -/
noncomputable def v41168 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120569 group7_120569_valid 25 ⟨7, 120569, 6, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41169. -/
noncomputable def v41169 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120569 group7_120569_valid 26 ⟨7, 120569, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41170. -/
noncomputable def v41170 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120569 group7_120569_valid 27 ⟨7, 120569, 6, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41171. -/
noncomputable def v41171 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120569 group7_120569_valid 28 ⟨7, 120569, 6, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41172. -/
noncomputable def v41172 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120569 group7_120569_valid 29 ⟨7, 120569, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41173. -/
noncomputable def v41173 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120569 group7_120569_valid 30 ⟨7, 120569, 6, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41174. -/
noncomputable def v41174 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120569 group7_120569_valid 31 ⟨7, 120569, 9, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41175. -/
noncomputable def v41175 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120569 group7_120569_valid 32 ⟨7, 120569, 9, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41176. -/
noncomputable def v41176 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120569 group7_120569_valid 33 ⟨7, 120569, 9, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41177. -/
noncomputable def v41177 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120569 group7_120569_valid 34 ⟨7, 120569, 9, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41178. -/
noncomputable def v41178 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120569 group7_120569_valid 35 ⟨7, 120569, 9, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41179. -/
noncomputable def v41179 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120569 group7_120569_valid 36 ⟨7, 120569, 9, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41180. -/
noncomputable def v41180 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120569 group7_120569_valid 37 ⟨7, 120569, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41181. -/
noncomputable def v41181 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120569 group7_120569_valid 38 ⟨7, 120569, 12, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41182. -/
noncomputable def v41182 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120569 group7_120569_valid 39 ⟨7, 120569, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41183. -/
noncomputable def v41183 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120569 group7_120569_valid 40 ⟨7, 120569, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41184. -/
noncomputable def v41184 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120569 group7_120569_valid 41 ⟨7, 120569, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41185. -/
noncomputable def v41185 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120569 group7_120569_valid 42 ⟨7, 120569, 14, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41186. -/
noncomputable def v41186 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 0 ⟨7, 120570, 1, 1, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41187. -/
noncomputable def v41187 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 1 ⟨7, 120570, 1, 3, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41188. -/
noncomputable def v41188 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 2 ⟨7, 120570, 1, 4, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41189. -/
noncomputable def v41189 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 3 ⟨7, 120570, 1, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41190. -/
noncomputable def v41190 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 4 ⟨7, 120570, 1, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41191. -/
noncomputable def v41191 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 5 ⟨7, 120570, 1, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41192. -/
noncomputable def v41192 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 6 ⟨7, 120570, 1, 9, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41193. -/
noncomputable def v41193 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 7 ⟨7, 120570, 1, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41194. -/
noncomputable def v41194 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 8 ⟨7, 120570, 1, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41195. -/
noncomputable def v41195 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 9 ⟨7, 120570, 1, 14, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41196. -/
noncomputable def v41196 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 10 ⟨7, 120570, 1, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41197. -/
noncomputable def v41197 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 11 ⟨7, 120570, 1, 16, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41198. -/
noncomputable def v41198 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 12 ⟨7, 120570, 3, 3, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41199. -/
noncomputable def v41199 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 13 ⟨7, 120570, 3, 4, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41200. -/
noncomputable def v41200 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 14 ⟨7, 120570, 3, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41201. -/
noncomputable def v41201 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 15 ⟨7, 120570, 3, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41202. -/
noncomputable def v41202 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 16 ⟨7, 120570, 3, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41203. -/
noncomputable def v41203 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 17 ⟨7, 120570, 3, 9, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41204. -/
noncomputable def v41204 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 18 ⟨7, 120570, 3, 10, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41205. -/
noncomputable def v41205 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 19 ⟨7, 120570, 3, 12, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41206. -/
noncomputable def v41206 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 20 ⟨7, 120570, 3, 14, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41207. -/
noncomputable def v41207 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 21 ⟨7, 120570, 3, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41208. -/
noncomputable def v41208 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 22 ⟨7, 120570, 3, 16, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41209. -/
noncomputable def v41209 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 23 ⟨7, 120570, 4, 4, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41210. -/
noncomputable def v41210 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 24 ⟨7, 120570, 4, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41211. -/
noncomputable def v41211 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 25 ⟨7, 120570, 4, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41212. -/
noncomputable def v41212 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 26 ⟨7, 120570, 4, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41213. -/
noncomputable def v41213 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 27 ⟨7, 120570, 4, 9, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41214. -/
noncomputable def v41214 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 28 ⟨7, 120570, 4, 10, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41215. -/
noncomputable def v41215 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 29 ⟨7, 120570, 4, 12, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41216. -/
noncomputable def v41216 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 30 ⟨7, 120570, 4, 14, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41217. -/
noncomputable def v41217 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 31 ⟨7, 120570, 4, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41218. -/
noncomputable def v41218 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 32 ⟨7, 120570, 4, 16, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41219. -/
noncomputable def v41219 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 33 ⟨7, 120570, 5, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41220. -/
noncomputable def v41220 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 34 ⟨7, 120570, 5, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41221. -/
noncomputable def v41221 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 35 ⟨7, 120570, 5, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41222. -/
noncomputable def v41222 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 36 ⟨7, 120570, 5, 9, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41223. -/
noncomputable def v41223 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 37 ⟨7, 120570, 5, 10, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41224. -/
noncomputable def v41224 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 38 ⟨7, 120570, 5, 12, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41225. -/
noncomputable def v41225 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 39 ⟨7, 120570, 5, 14, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41226. -/
noncomputable def v41226 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 40 ⟨7, 120570, 5, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41227. -/
noncomputable def v41227 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 41 ⟨7, 120570, 5, 16, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41228. -/
noncomputable def v41228 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 42 ⟨7, 120570, 6, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41229. -/
noncomputable def v41229 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 43 ⟨7, 120570, 6, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41230. -/
noncomputable def v41230 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 44 ⟨7, 120570, 6, 9, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41231. -/
noncomputable def v41231 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 45 ⟨7, 120570, 6, 10, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41232. -/
noncomputable def v41232 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 46 ⟨7, 120570, 6, 12, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41233. -/
noncomputable def v41233 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 47 ⟨7, 120570, 6, 14, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41234. -/
noncomputable def v41234 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 48 ⟨7, 120570, 6, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41235. -/
noncomputable def v41235 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 49 ⟨7, 120570, 6, 16, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41236. -/
noncomputable def v41236 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 50 ⟨7, 120570, 7, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41237. -/
noncomputable def v41237 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 51 ⟨7, 120570, 7, 9, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41238. -/
noncomputable def v41238 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 52 ⟨7, 120570, 7, 10, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41239. -/
noncomputable def v41239 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 53 ⟨7, 120570, 7, 12, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41240. -/
noncomputable def v41240 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 54 ⟨7, 120570, 7, 14, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41241. -/
noncomputable def v41241 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 55 ⟨7, 120570, 7, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41242. -/
noncomputable def v41242 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 56 ⟨7, 120570, 7, 16, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41243. -/
noncomputable def v41243 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 57 ⟨7, 120570, 9, 9, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41244. -/
noncomputable def v41244 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 58 ⟨7, 120570, 9, 10, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41245. -/
noncomputable def v41245 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 59 ⟨7, 120570, 9, 12, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41246. -/
noncomputable def v41246 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 60 ⟨7, 120570, 9, 14, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41247. -/
noncomputable def v41247 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 61 ⟨7, 120570, 9, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41248. -/
noncomputable def v41248 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 62 ⟨7, 120570, 9, 16, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41249. -/
noncomputable def v41249 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 63 ⟨7, 120570, 10, 10, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41250. -/
noncomputable def v41250 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 64 ⟨7, 120570, 10, 12, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41251. -/
noncomputable def v41251 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 65 ⟨7, 120570, 10, 14, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41252. -/
noncomputable def v41252 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 66 ⟨7, 120570, 10, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41253. -/
noncomputable def v41253 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 67 ⟨7, 120570, 10, 16, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41254. -/
noncomputable def v41254 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 68 ⟨7, 120570, 12, 12, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41255. -/
noncomputable def v41255 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 69 ⟨7, 120570, 12, 14, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41256. -/
noncomputable def v41256 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 70 ⟨7, 120570, 12, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41257. -/
noncomputable def v41257 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 71 ⟨7, 120570, 12, 16, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41258. -/
noncomputable def v41258 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 72 ⟨7, 120570, 14, 14, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41259. -/
noncomputable def v41259 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 73 ⟨7, 120570, 14, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41260. -/
noncomputable def v41260 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 74 ⟨7, 120570, 14, 16, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41261. -/
noncomputable def v41261 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 75 ⟨7, 120570, 15, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41262. -/
noncomputable def v41262 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 76 ⟨7, 120570, 15, 16, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41263. -/
noncomputable def v41263 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570
    EN.Certificate.ReplayTargetKeys.Mask0120570.keys120570_valid 77 ⟨7, 120570, 16, 16, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 120571. -/
noncomputable def group7Mask120571 : List PatternKey := [⟨7, 120571, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 120571, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120571, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120571, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120571, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120571, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120571, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120571, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120571, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120571, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120571, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120571, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120571, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120571, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120571, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120571, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120571, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120571, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120571, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120571, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120571, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120571, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120571, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120571, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120571, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120571, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120571, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120571, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120571, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120571, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120571, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120571, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120571, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120571, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120571, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120571, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120571, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120571, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120571, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120571, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120571, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120571, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120571, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120571, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120571, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120571, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_120571_valid : ∀ k ∈ group7Mask120571, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (120571 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 41264. -/
noncomputable def v41264 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 0 ⟨7, 120571, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41265. -/
noncomputable def v41265 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 1 ⟨7, 120571, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41266. -/
noncomputable def v41266 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 2 ⟨7, 120571, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41267. -/
noncomputable def v41267 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 3 ⟨7, 120571, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41268. -/
noncomputable def v41268 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 4 ⟨7, 120571, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41269. -/
noncomputable def v41269 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 5 ⟨7, 120571, 0, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41270. -/
noncomputable def v41270 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 6 ⟨7, 120571, 0, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41271. -/
noncomputable def v41271 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 7 ⟨7, 120571, 0, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41272. -/
noncomputable def v41272 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 8 ⟨7, 120571, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41273. -/
noncomputable def v41273 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 9 ⟨7, 120571, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41274. -/
noncomputable def v41274 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 10 ⟨7, 120571, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41275. -/
noncomputable def v41275 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 11 ⟨7, 120571, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41276. -/
noncomputable def v41276 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 12 ⟨7, 120571, 0, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41277. -/
noncomputable def v41277 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 13 ⟨7, 120571, 1, 1, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41278. -/
noncomputable def v41278 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 14 ⟨7, 120571, 1, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41279. -/
noncomputable def v41279 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 15 ⟨7, 120571, 1, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41280. -/
noncomputable def v41280 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 16 ⟨7, 120571, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41281. -/
noncomputable def v41281 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 17 ⟨7, 120571, 1, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41282. -/
noncomputable def v41282 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 18 ⟨7, 120571, 1, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41283. -/
noncomputable def v41283 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 19 ⟨7, 120571, 1, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41284. -/
noncomputable def v41284 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 20 ⟨7, 120571, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41285. -/
noncomputable def v41285 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 21 ⟨7, 120571, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41286. -/
noncomputable def v41286 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 22 ⟨7, 120571, 1, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41287. -/
noncomputable def v41287 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 23 ⟨7, 120571, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41288. -/
noncomputable def v41288 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 24 ⟨7, 120571, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41289. -/
noncomputable def v41289 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 25 ⟨7, 120571, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41290. -/
noncomputable def v41290 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 26 ⟨7, 120571, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41291. -/
noncomputable def v41291 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 27 ⟨7, 120571, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41292. -/
noncomputable def v41292 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 28 ⟨7, 120571, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41293. -/
noncomputable def v41293 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 29 ⟨7, 120571, 3, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41294. -/
noncomputable def v41294 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 30 ⟨7, 120571, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41295. -/
noncomputable def v41295 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 31 ⟨7, 120571, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41296. -/
noncomputable def v41296 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 32 ⟨7, 120571, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41297. -/
noncomputable def v41297 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 33 ⟨7, 120571, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41298. -/
noncomputable def v41298 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 34 ⟨7, 120571, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41299. -/
noncomputable def v41299 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 35 ⟨7, 120571, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41300. -/
noncomputable def v41300 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 36 ⟨7, 120571, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41301. -/
noncomputable def v41301 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 37 ⟨7, 120571, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41302. -/
noncomputable def v41302 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 38 ⟨7, 120571, 4, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41303. -/
noncomputable def v41303 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 39 ⟨7, 120571, 4, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41304. -/
noncomputable def v41304 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 40 ⟨7, 120571, 4, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41305. -/
noncomputable def v41305 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 41 ⟨7, 120571, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41306. -/
noncomputable def v41306 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 42 ⟨7, 120571, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41307. -/
noncomputable def v41307 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 43 ⟨7, 120571, 4, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41308. -/
noncomputable def v41308 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 44 ⟨7, 120571, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41309. -/
noncomputable def v41309 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 45 ⟨7, 120571, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41310. -/
noncomputable def v41310 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 46 ⟨7, 120571, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41311. -/
noncomputable def v41311 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 47 ⟨7, 120571, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41312. -/
noncomputable def v41312 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 48 ⟨7, 120571, 5, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41313. -/
noncomputable def v41313 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 49 ⟨7, 120571, 5, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41314. -/
noncomputable def v41314 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 50 ⟨7, 120571, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41315. -/
noncomputable def v41315 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 51 ⟨7, 120571, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41316. -/
noncomputable def v41316 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 52 ⟨7, 120571, 5, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41317. -/
noncomputable def v41317 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 53 ⟨7, 120571, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41318. -/
noncomputable def v41318 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 54 ⟨7, 120571, 5, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41319. -/
noncomputable def v41319 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 55 ⟨7, 120571, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41320. -/
noncomputable def v41320 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 56 ⟨7, 120571, 6, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41321. -/
noncomputable def v41321 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 57 ⟨7, 120571, 6, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41322. -/
noncomputable def v41322 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 58 ⟨7, 120571, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41323. -/
noncomputable def v41323 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 59 ⟨7, 120571, 6, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41324. -/
noncomputable def v41324 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 60 ⟨7, 120571, 6, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41325. -/
noncomputable def v41325 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 61 ⟨7, 120571, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41326. -/
noncomputable def v41326 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 62 ⟨7, 120571, 6, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41327. -/
noncomputable def v41327 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 63 ⟨7, 120571, 7, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41328. -/
noncomputable def v41328 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 64 ⟨7, 120571, 7, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41329. -/
noncomputable def v41329 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 65 ⟨7, 120571, 7, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41330. -/
noncomputable def v41330 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 66 ⟨7, 120571, 7, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41331. -/
noncomputable def v41331 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 67 ⟨7, 120571, 7, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41332. -/
noncomputable def v41332 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 68 ⟨7, 120571, 7, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41333. -/
noncomputable def v41333 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 69 ⟨7, 120571, 7, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41334. -/
noncomputable def v41334 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 70 ⟨7, 120571, 9, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41335. -/
noncomputable def v41335 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 71 ⟨7, 120571, 9, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41336. -/
noncomputable def v41336 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 72 ⟨7, 120571, 9, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41337. -/
noncomputable def v41337 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 73 ⟨7, 120571, 9, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41338. -/
noncomputable def v41338 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 74 ⟨7, 120571, 9, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41339. -/
noncomputable def v41339 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 75 ⟨7, 120571, 9, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41340. -/
noncomputable def v41340 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 76 ⟨7, 120571, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41341. -/
noncomputable def v41341 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 77 ⟨7, 120571, 10, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41342. -/
noncomputable def v41342 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 78 ⟨7, 120571, 10, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41343. -/
noncomputable def v41343 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 79 ⟨7, 120571, 10, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41344. -/
noncomputable def v41344 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 80 ⟨7, 120571, 10, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41345. -/
noncomputable def v41345 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 81 ⟨7, 120571, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41346. -/
noncomputable def v41346 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 82 ⟨7, 120571, 12, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41347. -/
noncomputable def v41347 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 83 ⟨7, 120571, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41348. -/
noncomputable def v41348 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 84 ⟨7, 120571, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41349. -/
noncomputable def v41349 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 85 ⟨7, 120571, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41350. -/
noncomputable def v41350 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 86 ⟨7, 120571, 14, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41351. -/
noncomputable def v41351 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 87 ⟨7, 120571, 14, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41352. -/
noncomputable def v41352 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 88 ⟨7, 120571, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41353. -/
noncomputable def v41353 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 89 ⟨7, 120571, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41354. -/
noncomputable def v41354 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120571 group7_120571_valid 90 ⟨7, 120571, 16, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 120574. -/
noncomputable def group7Mask120574 : List PatternKey := [⟨7, 120574, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 120574, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120574, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120574, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120574, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120574, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120574, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120574, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120574, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120574, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120574, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120574, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120574, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120574, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120574, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120574, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120574, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120574, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120574, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120574, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120574, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120574, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120574, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120574, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120574, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120574, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120574, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120574, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120574, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120574, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120574, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120574, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120574, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120574, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120574, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120574, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120574, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120574, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120574, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120574, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120574, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120574, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120574, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120574, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120574, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120574, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120574, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120574, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120574, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_120574_valid : ∀ k ∈ group7Mask120574, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (120574 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 41355. -/
noncomputable def v41355 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120574 group7_120574_valid 0 ⟨7, 120574, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41356. -/
noncomputable def v41356 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120574 group7_120574_valid 1 ⟨7, 120574, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41357. -/
noncomputable def v41357 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120574 group7_120574_valid 2 ⟨7, 120574, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41358. -/
noncomputable def v41358 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120574 group7_120574_valid 3 ⟨7, 120574, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41359. -/
noncomputable def v41359 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120574 group7_120574_valid 4 ⟨7, 120574, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41360. -/
noncomputable def v41360 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120574 group7_120574_valid 5 ⟨7, 120574, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41361. -/
noncomputable def v41361 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120574 group7_120574_valid 6 ⟨7, 120574, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41362. -/
noncomputable def v41362 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120574 group7_120574_valid 7 ⟨7, 120574, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41363. -/
noncomputable def v41363 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120574 group7_120574_valid 8 ⟨7, 120574, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41364. -/
noncomputable def v41364 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120574 group7_120574_valid 9 ⟨7, 120574, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41365. -/
noncomputable def v41365 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120574 group7_120574_valid 10 ⟨7, 120574, 1, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41366. -/
noncomputable def v41366 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120574 group7_120574_valid 11 ⟨7, 120574, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41367. -/
noncomputable def v41367 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120574 group7_120574_valid 12 ⟨7, 120574, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41368. -/
noncomputable def v41368 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120574 group7_120574_valid 13 ⟨7, 120574, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41369. -/
noncomputable def v41369 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120574 group7_120574_valid 14 ⟨7, 120574, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41370. -/
noncomputable def v41370 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120574 group7_120574_valid 15 ⟨7, 120574, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41371. -/
noncomputable def v41371 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120574 group7_120574_valid 16 ⟨7, 120574, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41372. -/
noncomputable def v41372 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120574 group7_120574_valid 17 ⟨7, 120574, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41373. -/
noncomputable def v41373 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120574 group7_120574_valid 18 ⟨7, 120574, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41374. -/
noncomputable def v41374 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120574 group7_120574_valid 19 ⟨7, 120574, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41375. -/
noncomputable def v41375 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120574 group7_120574_valid 20 ⟨7, 120574, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41376. -/
noncomputable def v41376 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120574 group7_120574_valid 21 ⟨7, 120574, 4, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41377. -/
noncomputable def v41377 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120574 group7_120574_valid 22 ⟨7, 120574, 4, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41378. -/
noncomputable def v41378 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120574 group7_120574_valid 23 ⟨7, 120574, 4, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41379. -/
noncomputable def v41379 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120574 group7_120574_valid 24 ⟨7, 120574, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41380. -/
noncomputable def v41380 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120574 group7_120574_valid 25 ⟨7, 120574, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41381. -/
noncomputable def v41381 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120574 group7_120574_valid 26 ⟨7, 120574, 4, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41382. -/
noncomputable def v41382 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120574 group7_120574_valid 27 ⟨7, 120574, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41383. -/
noncomputable def v41383 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120574 group7_120574_valid 28 ⟨7, 120574, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41384. -/
noncomputable def v41384 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120574 group7_120574_valid 29 ⟨7, 120574, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41385. -/
noncomputable def v41385 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120574 group7_120574_valid 30 ⟨7, 120574, 6, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41386. -/
noncomputable def v41386 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120574 group7_120574_valid 31 ⟨7, 120574, 6, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41387. -/
noncomputable def v41387 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120574 group7_120574_valid 32 ⟨7, 120574, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41388. -/
noncomputable def v41388 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120574 group7_120574_valid 33 ⟨7, 120574, 6, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41389. -/
noncomputable def v41389 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120574 group7_120574_valid 34 ⟨7, 120574, 6, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41390. -/
noncomputable def v41390 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120574 group7_120574_valid 35 ⟨7, 120574, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41391. -/
noncomputable def v41391 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120574 group7_120574_valid 36 ⟨7, 120574, 6, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41392. -/
noncomputable def v41392 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120574 group7_120574_valid 37 ⟨7, 120574, 9, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41393. -/
noncomputable def v41393 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120574 group7_120574_valid 38 ⟨7, 120574, 9, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41394. -/
noncomputable def v41394 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120574 group7_120574_valid 39 ⟨7, 120574, 9, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41395. -/
noncomputable def v41395 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120574 group7_120574_valid 40 ⟨7, 120574, 9, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41396. -/
noncomputable def v41396 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120574 group7_120574_valid 41 ⟨7, 120574, 9, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41397. -/
noncomputable def v41397 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120574 group7_120574_valid 42 ⟨7, 120574, 9, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41398. -/
noncomputable def v41398 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120574 group7_120574_valid 43 ⟨7, 120574, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41399. -/
noncomputable def v41399 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120574 group7_120574_valid 44 ⟨7, 120574, 12, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41400. -/
noncomputable def v41400 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120574 group7_120574_valid 45 ⟨7, 120574, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41401. -/
noncomputable def v41401 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120574 group7_120574_valid 46 ⟨7, 120574, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41402. -/
noncomputable def v41402 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120574 group7_120574_valid 47 ⟨7, 120574, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41403. -/
noncomputable def v41403 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120574 group7_120574_valid 48 ⟨7, 120574, 14, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 120575. -/
noncomputable def group7Mask120575 : List PatternKey := [⟨7, 120575, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 120575, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120575, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120575, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120575, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120575, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120575, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120575, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120575, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120575, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120575, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120575, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120575, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120575, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120575, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120575, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120575, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120575, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120575, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120575, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120575, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120575, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120575, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120575, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120575, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120575, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120575, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120575, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120575, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120575, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120575, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120575, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120575, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120575, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120575, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120575, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120575, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120575, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120575, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120575, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120575, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120575, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120575, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120575, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120575, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120575, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120575, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120575, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120575, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120575, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120575, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120575, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120575, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120575, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120575, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120575, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120575, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_120575_valid : ∀ k ∈ group7Mask120575, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (120575 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 41404. -/
noncomputable def v41404 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 0 ⟨7, 120575, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41405. -/
noncomputable def v41405 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 1 ⟨7, 120575, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41406. -/
noncomputable def v41406 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 2 ⟨7, 120575, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41407. -/
noncomputable def v41407 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 3 ⟨7, 120575, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41408. -/
noncomputable def v41408 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 4 ⟨7, 120575, 0, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41409. -/
noncomputable def v41409 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 5 ⟨7, 120575, 0, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41410. -/
noncomputable def v41410 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 6 ⟨7, 120575, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41411. -/
noncomputable def v41411 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 7 ⟨7, 120575, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41412. -/
noncomputable def v41412 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 8 ⟨7, 120575, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41413. -/
noncomputable def v41413 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 9 ⟨7, 120575, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41414. -/
noncomputable def v41414 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 10 ⟨7, 120575, 1, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41415. -/
noncomputable def v41415 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 11 ⟨7, 120575, 1, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41416. -/
noncomputable def v41416 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 12 ⟨7, 120575, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41417. -/
noncomputable def v41417 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 13 ⟨7, 120575, 1, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41418. -/
noncomputable def v41418 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 14 ⟨7, 120575, 1, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41419. -/
noncomputable def v41419 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 15 ⟨7, 120575, 1, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41420. -/
noncomputable def v41420 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 16 ⟨7, 120575, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41421. -/
noncomputable def v41421 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 17 ⟨7, 120575, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41422. -/
noncomputable def v41422 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 18 ⟨7, 120575, 1, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41423. -/
noncomputable def v41423 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 19 ⟨7, 120575, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41424. -/
noncomputable def v41424 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 20 ⟨7, 120575, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41425. -/
noncomputable def v41425 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 21 ⟨7, 120575, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41426. -/
noncomputable def v41426 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 22 ⟨7, 120575, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41427. -/
noncomputable def v41427 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 23 ⟨7, 120575, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41428. -/
noncomputable def v41428 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 24 ⟨7, 120575, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41429. -/
noncomputable def v41429 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 25 ⟨7, 120575, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41430. -/
noncomputable def v41430 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 26 ⟨7, 120575, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41431. -/
noncomputable def v41431 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 27 ⟨7, 120575, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41432. -/
noncomputable def v41432 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 28 ⟨7, 120575, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41433. -/
noncomputable def v41433 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 29 ⟨7, 120575, 4, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41434. -/
noncomputable def v41434 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 30 ⟨7, 120575, 4, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41435. -/
noncomputable def v41435 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 31 ⟨7, 120575, 4, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41436. -/
noncomputable def v41436 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 32 ⟨7, 120575, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41437. -/
noncomputable def v41437 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 33 ⟨7, 120575, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41438. -/
noncomputable def v41438 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 34 ⟨7, 120575, 4, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41439. -/
noncomputable def v41439 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 35 ⟨7, 120575, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41440. -/
noncomputable def v41440 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 36 ⟨7, 120575, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41441. -/
noncomputable def v41441 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 37 ⟨7, 120575, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41442. -/
noncomputable def v41442 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 38 ⟨7, 120575, 6, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41443. -/
noncomputable def v41443 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 39 ⟨7, 120575, 6, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41444. -/
noncomputable def v41444 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 40 ⟨7, 120575, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41445. -/
noncomputable def v41445 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 41 ⟨7, 120575, 6, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41446. -/
noncomputable def v41446 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 42 ⟨7, 120575, 6, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41447. -/
noncomputable def v41447 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 43 ⟨7, 120575, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41448. -/
noncomputable def v41448 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 44 ⟨7, 120575, 6, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41449. -/
noncomputable def v41449 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 45 ⟨7, 120575, 9, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41450. -/
noncomputable def v41450 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 46 ⟨7, 120575, 9, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41451. -/
noncomputable def v41451 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 47 ⟨7, 120575, 9, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41452. -/
noncomputable def v41452 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 48 ⟨7, 120575, 9, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41453. -/
noncomputable def v41453 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 49 ⟨7, 120575, 9, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41454. -/
noncomputable def v41454 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 50 ⟨7, 120575, 9, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41455. -/
noncomputable def v41455 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 51 ⟨7, 120575, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41456. -/
noncomputable def v41456 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 52 ⟨7, 120575, 12, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41457. -/
noncomputable def v41457 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 53 ⟨7, 120575, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41458. -/
noncomputable def v41458 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 54 ⟨7, 120575, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41459. -/
noncomputable def v41459 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 55 ⟨7, 120575, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41460. -/
noncomputable def v41460 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120575 group7_120575_valid 56 ⟨7, 120575, 14, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 120639. -/
noncomputable def group7Mask120639 : List PatternKey := [⟨7, 120639, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 120639, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120639, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120639, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120639, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120639, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120639, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120639, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120639, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120639, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120639, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120639, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120639, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120639, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120639, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120639, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120639, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120639, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120639, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120639, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120639, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120639, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120639, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120639, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120639, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120639, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120639, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120639, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120639, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120639, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_120639_valid : ∀ k ∈ group7Mask120639, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (120639 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 41461. -/
noncomputable def v41461 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120639 group7_120639_valid 0 ⟨7, 120639, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41462. -/
noncomputable def v41462 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120639 group7_120639_valid 1 ⟨7, 120639, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41463. -/
noncomputable def v41463 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120639 group7_120639_valid 2 ⟨7, 120639, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41464. -/
noncomputable def v41464 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120639 group7_120639_valid 3 ⟨7, 120639, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41465. -/
noncomputable def v41465 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120639 group7_120639_valid 4 ⟨7, 120639, 0, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41466. -/
noncomputable def v41466 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120639 group7_120639_valid 5 ⟨7, 120639, 0, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41467. -/
noncomputable def v41467 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120639 group7_120639_valid 6 ⟨7, 120639, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41468. -/
noncomputable def v41468 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120639 group7_120639_valid 7 ⟨7, 120639, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41469. -/
noncomputable def v41469 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120639 group7_120639_valid 8 ⟨7, 120639, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41470. -/
noncomputable def v41470 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120639 group7_120639_valid 9 ⟨7, 120639, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41471. -/
noncomputable def v41471 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120639 group7_120639_valid 10 ⟨7, 120639, 1, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41472. -/
noncomputable def v41472 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120639 group7_120639_valid 11 ⟨7, 120639, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41473. -/
noncomputable def v41473 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120639 group7_120639_valid 12 ⟨7, 120639, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41474. -/
noncomputable def v41474 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120639 group7_120639_valid 13 ⟨7, 120639, 1, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41475. -/
noncomputable def v41475 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120639 group7_120639_valid 14 ⟨7, 120639, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41476. -/
noncomputable def v41476 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120639 group7_120639_valid 15 ⟨7, 120639, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41477. -/
noncomputable def v41477 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120639 group7_120639_valid 16 ⟨7, 120639, 1, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41478. -/
noncomputable def v41478 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120639 group7_120639_valid 17 ⟨7, 120639, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41479. -/
noncomputable def v41479 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120639 group7_120639_valid 18 ⟨7, 120639, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41480. -/
noncomputable def v41480 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120639 group7_120639_valid 19 ⟨7, 120639, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41481. -/
noncomputable def v41481 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120639 group7_120639_valid 20 ⟨7, 120639, 8, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41482. -/
noncomputable def v41482 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120639 group7_120639_valid 21 ⟨7, 120639, 8, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41483. -/
noncomputable def v41483 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120639 group7_120639_valid 22 ⟨7, 120639, 9, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41484. -/
noncomputable def v41484 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120639 group7_120639_valid 23 ⟨7, 120639, 9, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41485. -/
noncomputable def v41485 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120639 group7_120639_valid 24 ⟨7, 120639, 9, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41486. -/
noncomputable def v41486 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120639 group7_120639_valid 25 ⟨7, 120639, 9, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41487. -/
noncomputable def v41487 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120639 group7_120639_valid 26 ⟨7, 120639, 9, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41488. -/
noncomputable def v41488 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120639 group7_120639_valid 27 ⟨7, 120639, 9, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41489. -/
noncomputable def v41489 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120639 group7_120639_valid 28 ⟨7, 120639, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41490. -/
noncomputable def v41490 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120639 group7_120639_valid 29 ⟨7, 120639, 14, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 120699. -/
noncomputable def group7Mask120699 : List PatternKey := [⟨7, 120699, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 120699, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120699, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120699, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120699, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120699, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120699, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120699, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120699, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120699, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120699, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120699, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120699, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120699, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120699, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120699, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120699, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120699, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120699, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120699, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120699, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120699, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120699, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120699, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120699, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120699, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120699, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120699, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120699, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120699, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120699, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120699, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120699, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120699, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120699, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120699, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120699, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120699, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120699, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120699, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120699, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120699, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120699, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120699, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120699, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120699, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120699, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120699, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120699, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120699, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120699, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120699, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120699, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120699, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120699, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_120699_valid : ∀ k ∈ group7Mask120699, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (120699 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 41491. -/
noncomputable def v41491 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120699 group7_120699_valid 0 ⟨7, 120699, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41492. -/
noncomputable def v41492 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120699 group7_120699_valid 1 ⟨7, 120699, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41493. -/
noncomputable def v41493 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120699 group7_120699_valid 2 ⟨7, 120699, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41494. -/
noncomputable def v41494 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120699 group7_120699_valid 3 ⟨7, 120699, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41495. -/
noncomputable def v41495 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120699 group7_120699_valid 4 ⟨7, 120699, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41496. -/
noncomputable def v41496 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120699 group7_120699_valid 5 ⟨7, 120699, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41497. -/
noncomputable def v41497 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120699 group7_120699_valid 6 ⟨7, 120699, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41498. -/
noncomputable def v41498 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120699 group7_120699_valid 7 ⟨7, 120699, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41499. -/
noncomputable def v41499 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120699 group7_120699_valid 8 ⟨7, 120699, 0, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41500. -/
noncomputable def v41500 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120699 group7_120699_valid 9 ⟨7, 120699, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41501. -/
noncomputable def v41501 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120699 group7_120699_valid 10 ⟨7, 120699, 1, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41502. -/
noncomputable def v41502 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120699 group7_120699_valid 11 ⟨7, 120699, 1, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41503. -/
noncomputable def v41503 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120699 group7_120699_valid 12 ⟨7, 120699, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41504. -/
noncomputable def v41504 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120699 group7_120699_valid 13 ⟨7, 120699, 1, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41505. -/
noncomputable def v41505 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120699 group7_120699_valid 14 ⟨7, 120699, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41506. -/
noncomputable def v41506 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120699 group7_120699_valid 15 ⟨7, 120699, 1, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41507. -/
noncomputable def v41507 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120699 group7_120699_valid 16 ⟨7, 120699, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41508. -/
noncomputable def v41508 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120699 group7_120699_valid 17 ⟨7, 120699, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41509. -/
noncomputable def v41509 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120699 group7_120699_valid 18 ⟨7, 120699, 1, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41510. -/
noncomputable def v41510 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120699 group7_120699_valid 19 ⟨7, 120699, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41511. -/
noncomputable def v41511 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120699 group7_120699_valid 20 ⟨7, 120699, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41512. -/
noncomputable def v41512 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120699 group7_120699_valid 21 ⟨7, 120699, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41513. -/
noncomputable def v41513 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120699 group7_120699_valid 22 ⟨7, 120699, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41514. -/
noncomputable def v41514 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120699 group7_120699_valid 23 ⟨7, 120699, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41515. -/
noncomputable def v41515 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120699 group7_120699_valid 24 ⟨7, 120699, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41516. -/
noncomputable def v41516 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120699 group7_120699_valid 25 ⟨7, 120699, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41517. -/
noncomputable def v41517 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120699 group7_120699_valid 26 ⟨7, 120699, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41518. -/
noncomputable def v41518 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120699 group7_120699_valid 27 ⟨7, 120699, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41519. -/
noncomputable def v41519 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120699 group7_120699_valid 28 ⟨7, 120699, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41520. -/
noncomputable def v41520 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120699 group7_120699_valid 29 ⟨7, 120699, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41521. -/
noncomputable def v41521 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120699 group7_120699_valid 30 ⟨7, 120699, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41522. -/
noncomputable def v41522 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120699 group7_120699_valid 31 ⟨7, 120699, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41523. -/
noncomputable def v41523 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120699 group7_120699_valid 32 ⟨7, 120699, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41524. -/
noncomputable def v41524 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120699 group7_120699_valid 33 ⟨7, 120699, 4, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41525. -/
noncomputable def v41525 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120699 group7_120699_valid 34 ⟨7, 120699, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41526. -/
noncomputable def v41526 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120699 group7_120699_valid 35 ⟨7, 120699, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41527. -/
noncomputable def v41527 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120699 group7_120699_valid 36 ⟨7, 120699, 4, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41528. -/
noncomputable def v41528 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120699 group7_120699_valid 37 ⟨7, 120699, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41529. -/
noncomputable def v41529 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120699 group7_120699_valid 38 ⟨7, 120699, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41530. -/
noncomputable def v41530 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120699 group7_120699_valid 39 ⟨7, 120699, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41531. -/
noncomputable def v41531 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120699 group7_120699_valid 40 ⟨7, 120699, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41532. -/
noncomputable def v41532 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120699 group7_120699_valid 41 ⟨7, 120699, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41533. -/
noncomputable def v41533 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120699 group7_120699_valid 42 ⟨7, 120699, 5, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41534. -/
noncomputable def v41534 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120699 group7_120699_valid 43 ⟨7, 120699, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41535. -/
noncomputable def v41535 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120699 group7_120699_valid 44 ⟨7, 120699, 5, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41536. -/
noncomputable def v41536 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120699 group7_120699_valid 45 ⟨7, 120699, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41537. -/
noncomputable def v41537 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120699 group7_120699_valid 46 ⟨7, 120699, 12, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41538. -/
noncomputable def v41538 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120699 group7_120699_valid 47 ⟨7, 120699, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41539. -/
noncomputable def v41539 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120699 group7_120699_valid 48 ⟨7, 120699, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41540. -/
noncomputable def v41540 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120699 group7_120699_valid 49 ⟨7, 120699, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41541. -/
noncomputable def v41541 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120699 group7_120699_valid 50 ⟨7, 120699, 14, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41542. -/
noncomputable def v41542 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120699 group7_120699_valid 51 ⟨7, 120699, 14, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41543. -/
noncomputable def v41543 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120699 group7_120699_valid 52 ⟨7, 120699, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41544. -/
noncomputable def v41544 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120699 group7_120699_valid 53 ⟨7, 120699, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41545. -/
noncomputable def v41545 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120699 group7_120699_valid 54 ⟨7, 120699, 16, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 120700. -/
noncomputable def group7Mask120700 : List PatternKey := [⟨7, 120700, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 120700, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120700, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120700, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120700, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120700, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120700, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120700, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120700, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120700, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120700, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120700, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120700, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120700, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120700, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120700, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120700, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120700, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120700, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120700, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120700, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120700, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120700, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120700, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120700, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120700, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120700, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120700, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120700, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120700, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120700, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120700, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120700, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120700, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120700, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120700, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120700, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120700, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120700, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120700, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120700, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120700, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_120700_valid : ∀ k ∈ group7Mask120700, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (120700 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 41546. -/
noncomputable def v41546 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120700 group7_120700_valid 0 ⟨7, 120700, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41547. -/
noncomputable def v41547 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120700 group7_120700_valid 1 ⟨7, 120700, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41548. -/
noncomputable def v41548 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120700 group7_120700_valid 2 ⟨7, 120700, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41549. -/
noncomputable def v41549 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120700 group7_120700_valid 3 ⟨7, 120700, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41550. -/
noncomputable def v41550 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120700 group7_120700_valid 4 ⟨7, 120700, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41551. -/
noncomputable def v41551 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120700 group7_120700_valid 5 ⟨7, 120700, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41552. -/
noncomputable def v41552 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120700 group7_120700_valid 6 ⟨7, 120700, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41553. -/
noncomputable def v41553 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120700 group7_120700_valid 7 ⟨7, 120700, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41554. -/
noncomputable def v41554 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120700 group7_120700_valid 8 ⟨7, 120700, 2, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41555. -/
noncomputable def v41555 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120700 group7_120700_valid 9 ⟨7, 120700, 2, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41556. -/
noncomputable def v41556 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120700 group7_120700_valid 10 ⟨7, 120700, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41557. -/
noncomputable def v41557 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120700 group7_120700_valid 11 ⟨7, 120700, 2, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41558. -/
noncomputable def v41558 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120700 group7_120700_valid 12 ⟨7, 120700, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41559. -/
noncomputable def v41559 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120700 group7_120700_valid 13 ⟨7, 120700, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41560. -/
noncomputable def v41560 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120700 group7_120700_valid 14 ⟨7, 120700, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41561. -/
noncomputable def v41561 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120700 group7_120700_valid 15 ⟨7, 120700, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41562. -/
noncomputable def v41562 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120700 group7_120700_valid 16 ⟨7, 120700, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41563. -/
noncomputable def v41563 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120700 group7_120700_valid 17 ⟨7, 120700, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41564. -/
noncomputable def v41564 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120700 group7_120700_valid 18 ⟨7, 120700, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41565. -/
noncomputable def v41565 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120700 group7_120700_valid 19 ⟨7, 120700, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41566. -/
noncomputable def v41566 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120700 group7_120700_valid 20 ⟨7, 120700, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41567. -/
noncomputable def v41567 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120700 group7_120700_valid 21 ⟨7, 120700, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41568. -/
noncomputable def v41568 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120700 group7_120700_valid 22 ⟨7, 120700, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41569. -/
noncomputable def v41569 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120700 group7_120700_valid 23 ⟨7, 120700, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41570. -/
noncomputable def v41570 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120700 group7_120700_valid 24 ⟨7, 120700, 4, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41571. -/
noncomputable def v41571 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120700 group7_120700_valid 25 ⟨7, 120700, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41572. -/
noncomputable def v41572 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120700 group7_120700_valid 26 ⟨7, 120700, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41573. -/
noncomputable def v41573 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120700 group7_120700_valid 27 ⟨7, 120700, 4, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41574. -/
noncomputable def v41574 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120700 group7_120700_valid 28 ⟨7, 120700, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41575. -/
noncomputable def v41575 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120700 group7_120700_valid 29 ⟨7, 120700, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41576. -/
noncomputable def v41576 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120700 group7_120700_valid 30 ⟨7, 120700, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41577. -/
noncomputable def v41577 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120700 group7_120700_valid 31 ⟨7, 120700, 5, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41578. -/
noncomputable def v41578 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120700 group7_120700_valid 32 ⟨7, 120700, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41579. -/
noncomputable def v41579 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120700 group7_120700_valid 33 ⟨7, 120700, 5, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41580. -/
noncomputable def v41580 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120700 group7_120700_valid 34 ⟨7, 120700, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41581. -/
noncomputable def v41581 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120700 group7_120700_valid 35 ⟨7, 120700, 5, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41582. -/
noncomputable def v41582 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120700 group7_120700_valid 36 ⟨7, 120700, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41583. -/
noncomputable def v41583 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120700 group7_120700_valid 37 ⟨7, 120700, 12, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41584. -/
noncomputable def v41584 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120700 group7_120700_valid 38 ⟨7, 120700, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41585. -/
noncomputable def v41585 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120700 group7_120700_valid 39 ⟨7, 120700, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41586. -/
noncomputable def v41586 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120700 group7_120700_valid 40 ⟨7, 120700, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41587. -/
noncomputable def v41587 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120700 group7_120700_valid 41 ⟨7, 120700, 14, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 120701. -/
noncomputable def group7Mask120701 : List PatternKey := [⟨7, 120701, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 120701, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120701, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120701, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120701, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120701, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120701, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120701, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120701, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120701, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120701, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120701, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120701, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120701, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120701, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120701, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120701, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120701, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120701, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120701, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120701, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120701, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120701, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120701, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120701, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120701, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120701, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120701, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120701, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120701, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120701, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120701, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120701, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120701, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120701, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120701, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120701, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120701, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120701, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120701, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120701, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120701, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120701, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120701, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120701, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120701, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120701, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120701, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120701, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_120701_valid : ∀ k ∈ group7Mask120701, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (120701 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 41588. -/
noncomputable def v41588 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120701 group7_120701_valid 0 ⟨7, 120701, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41589. -/
noncomputable def v41589 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120701 group7_120701_valid 1 ⟨7, 120701, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41590. -/
noncomputable def v41590 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120701 group7_120701_valid 2 ⟨7, 120701, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41591. -/
noncomputable def v41591 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120701 group7_120701_valid 3 ⟨7, 120701, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41592. -/
noncomputable def v41592 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120701 group7_120701_valid 4 ⟨7, 120701, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41593. -/
noncomputable def v41593 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120701 group7_120701_valid 5 ⟨7, 120701, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41594. -/
noncomputable def v41594 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120701 group7_120701_valid 6 ⟨7, 120701, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41595. -/
noncomputable def v41595 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120701 group7_120701_valid 7 ⟨7, 120701, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41596. -/
noncomputable def v41596 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120701 group7_120701_valid 8 ⟨7, 120701, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41597. -/
noncomputable def v41597 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120701 group7_120701_valid 9 ⟨7, 120701, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41598. -/
noncomputable def v41598 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120701 group7_120701_valid 10 ⟨7, 120701, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41599. -/
noncomputable def v41599 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120701 group7_120701_valid 11 ⟨7, 120701, 2, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41600. -/
noncomputable def v41600 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120701 group7_120701_valid 12 ⟨7, 120701, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41601. -/
noncomputable def v41601 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120701 group7_120701_valid 13 ⟨7, 120701, 2, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41602. -/
noncomputable def v41602 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120701 group7_120701_valid 14 ⟨7, 120701, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41603. -/
noncomputable def v41603 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120701 group7_120701_valid 15 ⟨7, 120701, 2, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41604. -/
noncomputable def v41604 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120701 group7_120701_valid 16 ⟨7, 120701, 2, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41605. -/
noncomputable def v41605 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120701 group7_120701_valid 17 ⟨7, 120701, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41606. -/
noncomputable def v41606 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120701 group7_120701_valid 18 ⟨7, 120701, 2, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41607. -/
noncomputable def v41607 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120701 group7_120701_valid 19 ⟨7, 120701, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41608. -/
noncomputable def v41608 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120701 group7_120701_valid 20 ⟨7, 120701, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41609. -/
noncomputable def v41609 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120701 group7_120701_valid 21 ⟨7, 120701, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41610. -/
noncomputable def v41610 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120701 group7_120701_valid 22 ⟨7, 120701, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41611. -/
noncomputable def v41611 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120701 group7_120701_valid 23 ⟨7, 120701, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41612. -/
noncomputable def v41612 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120701 group7_120701_valid 24 ⟨7, 120701, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41613. -/
noncomputable def v41613 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120701 group7_120701_valid 25 ⟨7, 120701, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41614. -/
noncomputable def v41614 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120701 group7_120701_valid 26 ⟨7, 120701, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41615. -/
noncomputable def v41615 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120701 group7_120701_valid 27 ⟨7, 120701, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41616. -/
noncomputable def v41616 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120701 group7_120701_valid 28 ⟨7, 120701, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41617. -/
noncomputable def v41617 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120701 group7_120701_valid 29 ⟨7, 120701, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41618. -/
noncomputable def v41618 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120701 group7_120701_valid 30 ⟨7, 120701, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41619. -/
noncomputable def v41619 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120701 group7_120701_valid 31 ⟨7, 120701, 4, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41620. -/
noncomputable def v41620 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120701 group7_120701_valid 32 ⟨7, 120701, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41621. -/
noncomputable def v41621 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120701 group7_120701_valid 33 ⟨7, 120701, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41622. -/
noncomputable def v41622 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120701 group7_120701_valid 34 ⟨7, 120701, 4, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41623. -/
noncomputable def v41623 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120701 group7_120701_valid 35 ⟨7, 120701, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41624. -/
noncomputable def v41624 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120701 group7_120701_valid 36 ⟨7, 120701, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41625. -/
noncomputable def v41625 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120701 group7_120701_valid 37 ⟨7, 120701, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41626. -/
noncomputable def v41626 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120701 group7_120701_valid 38 ⟨7, 120701, 5, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41627. -/
noncomputable def v41627 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120701 group7_120701_valid 39 ⟨7, 120701, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41628. -/
noncomputable def v41628 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120701 group7_120701_valid 40 ⟨7, 120701, 5, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41629. -/
noncomputable def v41629 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120701 group7_120701_valid 41 ⟨7, 120701, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41630. -/
noncomputable def v41630 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120701 group7_120701_valid 42 ⟨7, 120701, 5, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41631. -/
noncomputable def v41631 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120701 group7_120701_valid 43 ⟨7, 120701, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41632. -/
noncomputable def v41632 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120701 group7_120701_valid 44 ⟨7, 120701, 12, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41633. -/
noncomputable def v41633 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120701 group7_120701_valid 45 ⟨7, 120701, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41634. -/
noncomputable def v41634 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120701 group7_120701_valid 46 ⟨7, 120701, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41635. -/
noncomputable def v41635 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120701 group7_120701_valid 47 ⟨7, 120701, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41636. -/
noncomputable def v41636 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120701 group7_120701_valid 48 ⟨7, 120701, 14, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
end EN.Certificate.SharedKeys
