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
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0006843

/-! Certify the serialized canonical keys of the patterns used in the replay. -/

@[expose] public section

namespace EN.Certificate.SharedKeys
/-- The canonical keys on 7 active vertices and adjacency mask 6825. -/
noncomputable def group7Mask6825 : List PatternKey := [⟨7, 6825, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6825, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6825, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6825, 0,
    11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6825, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6825, 3, 5, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 6825, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6825, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 6825, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6825, 3, 12, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 6825, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6825, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6825, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6825, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6825,
    11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6825, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_6825_valid : ∀ k ∈ group7Mask6825, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (6825 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 17975. -/
noncomputable def v17975 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6825 group7_6825_valid 0 ⟨7, 6825, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17976. -/
noncomputable def v17976 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6825 group7_6825_valid 1 ⟨7, 6825, 0, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17977. -/
noncomputable def v17977 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6825 group7_6825_valid 2 ⟨7, 6825, 0, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17978. -/
noncomputable def v17978 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6825 group7_6825_valid 3 ⟨7, 6825, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17979. -/
noncomputable def v17979 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6825 group7_6825_valid 4 ⟨7, 6825, 3, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17980. -/
noncomputable def v17980 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6825 group7_6825_valid 5 ⟨7, 6825, 3, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17981. -/
noncomputable def v17981 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6825 group7_6825_valid 6 ⟨7, 6825, 3, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17982. -/
noncomputable def v17982 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6825 group7_6825_valid 7 ⟨7, 6825, 3, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17983. -/
noncomputable def v17983 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6825 group7_6825_valid 8 ⟨7, 6825, 3, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17984. -/
noncomputable def v17984 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6825 group7_6825_valid 9 ⟨7, 6825, 3, 12, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17985. -/
noncomputable def v17985 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6825 group7_6825_valid 10 ⟨7, 6825, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17986. -/
noncomputable def v17986 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6825 group7_6825_valid 11 ⟨7, 6825, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17987. -/
noncomputable def v17987 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6825 group7_6825_valid 12 ⟨7, 6825, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17988. -/
noncomputable def v17988 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6825 group7_6825_valid 13 ⟨7, 6825, 5, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17989. -/
noncomputable def v17989 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6825 group7_6825_valid 14 ⟨7, 6825, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17990. -/
noncomputable def v17990 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6825 group7_6825_valid 15 ⟨7, 6825, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 6826. -/
noncomputable def group7Mask6826 : List PatternKey := [⟨7, 6826, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6826, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6826, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6826, 1,
    7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6826, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6826, 1, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 6826, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6826, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 6826, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6826, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 6826, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6826, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6826,
    3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6826, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6826, 5, 7, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6826, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6826, 5, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 6826, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6826, 7, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 6826, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6826, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6826, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6826, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6826, 9,
    11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6826, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6826, 11, 11, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6826, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6826, 12, 12, #[0, 0,
    0, 0, 0, 0, 0]⟩]
theorem group7_6826_valid : ∀ k ∈ group7Mask6826, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (6826 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 17991. -/
noncomputable def v17991 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6826 group7_6826_valid 0 ⟨7, 6826, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17992. -/
noncomputable def v17992 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6826 group7_6826_valid 1 ⟨7, 6826, 1, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17993. -/
noncomputable def v17993 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6826 group7_6826_valid 2 ⟨7, 6826, 1, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17994. -/
noncomputable def v17994 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6826 group7_6826_valid 3 ⟨7, 6826, 1, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17995. -/
noncomputable def v17995 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6826 group7_6826_valid 4 ⟨7, 6826, 1, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17996. -/
noncomputable def v17996 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6826 group7_6826_valid 5 ⟨7, 6826, 1, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17997. -/
noncomputable def v17997 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6826 group7_6826_valid 6 ⟨7, 6826, 1, 12, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17998. -/
noncomputable def v17998 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6826 group7_6826_valid 7 ⟨7, 6826, 3, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17999. -/
noncomputable def v17999 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6826 group7_6826_valid 8 ⟨7, 6826, 3, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18000. -/
noncomputable def v18000 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6826 group7_6826_valid 9 ⟨7, 6826, 3, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18001. -/
noncomputable def v18001 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6826 group7_6826_valid 10 ⟨7, 6826, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18002. -/
noncomputable def v18002 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6826 group7_6826_valid 11 ⟨7, 6826, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18003. -/
noncomputable def v18003 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6826 group7_6826_valid 12 ⟨7, 6826, 3, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18004. -/
noncomputable def v18004 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6826 group7_6826_valid 13 ⟨7, 6826, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18005. -/
noncomputable def v18005 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6826 group7_6826_valid 14 ⟨7, 6826, 5, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18006. -/
noncomputable def v18006 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6826 group7_6826_valid 15 ⟨7, 6826, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18007. -/
noncomputable def v18007 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6826 group7_6826_valid 16 ⟨7, 6826, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18008. -/
noncomputable def v18008 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6826 group7_6826_valid 17 ⟨7, 6826, 5, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18009. -/
noncomputable def v18009 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6826 group7_6826_valid 18 ⟨7, 6826, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18010. -/
noncomputable def v18010 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6826 group7_6826_valid 19 ⟨7, 6826, 7, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18011. -/
noncomputable def v18011 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6826 group7_6826_valid 20 ⟨7, 6826, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18012. -/
noncomputable def v18012 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6826 group7_6826_valid 21 ⟨7, 6826, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18013. -/
noncomputable def v18013 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6826 group7_6826_valid 22 ⟨7, 6826, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18014. -/
noncomputable def v18014 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6826 group7_6826_valid 23 ⟨7, 6826, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18015. -/
noncomputable def v18015 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6826 group7_6826_valid 24 ⟨7, 6826, 9, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18016. -/
noncomputable def v18016 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6826 group7_6826_valid 25 ⟨7, 6826, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18017. -/
noncomputable def v18017 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6826 group7_6826_valid 26 ⟨7, 6826, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18018. -/
noncomputable def v18018 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6826 group7_6826_valid 27 ⟨7, 6826, 12, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 6827. -/
noncomputable def group7Mask6827 : List PatternKey := [⟨7, 6827, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6827, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6827, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6827, 0,
    5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6827, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6827, 0, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 6827, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6827, 0, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 6827, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6827, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 6827, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6827, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6827,
    1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6827, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6827, 1, 12, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6827, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6827, 3, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 6827, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6827, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 6827, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6827, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6827, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6827, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6827, 5,
    9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6827, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6827, 5, 12, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 6827, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6827, 7, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 6827, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6827, 7, 12, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 6827, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6827, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6827, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6827, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6827,
    11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6827, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_6827_valid : ∀ k ∈ group7Mask6827, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (6827 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 18019. -/
noncomputable def v18019 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6827 group7_6827_valid 0 ⟨7, 6827, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18020. -/
noncomputable def v18020 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6827 group7_6827_valid 1 ⟨7, 6827, 0, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18021. -/
noncomputable def v18021 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6827 group7_6827_valid 2 ⟨7, 6827, 0, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18022. -/
noncomputable def v18022 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6827 group7_6827_valid 3 ⟨7, 6827, 0, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18023. -/
noncomputable def v18023 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6827 group7_6827_valid 4 ⟨7, 6827, 0, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18024. -/
noncomputable def v18024 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6827 group7_6827_valid 5 ⟨7, 6827, 0, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18025. -/
noncomputable def v18025 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6827 group7_6827_valid 6 ⟨7, 6827, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18026. -/
noncomputable def v18026 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6827 group7_6827_valid 7 ⟨7, 6827, 0, 12, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18027. -/
noncomputable def v18027 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6827 group7_6827_valid 8 ⟨7, 6827, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18028. -/
noncomputable def v18028 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6827 group7_6827_valid 9 ⟨7, 6827, 1, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18029. -/
noncomputable def v18029 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6827 group7_6827_valid 10 ⟨7, 6827, 1, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18030. -/
noncomputable def v18030 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6827 group7_6827_valid 11 ⟨7, 6827, 1, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18031. -/
noncomputable def v18031 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6827 group7_6827_valid 12 ⟨7, 6827, 1, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18032. -/
noncomputable def v18032 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6827 group7_6827_valid 13 ⟨7, 6827, 1, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18033. -/
noncomputable def v18033 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6827 group7_6827_valid 14 ⟨7, 6827, 1, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18034. -/
noncomputable def v18034 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6827 group7_6827_valid 15 ⟨7, 6827, 3, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18035. -/
noncomputable def v18035 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6827 group7_6827_valid 16 ⟨7, 6827, 3, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18036. -/
noncomputable def v18036 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6827 group7_6827_valid 17 ⟨7, 6827, 3, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18037. -/
noncomputable def v18037 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6827 group7_6827_valid 18 ⟨7, 6827, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18038. -/
noncomputable def v18038 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6827 group7_6827_valid 19 ⟨7, 6827, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18039. -/
noncomputable def v18039 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6827 group7_6827_valid 20 ⟨7, 6827, 3, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18040. -/
noncomputable def v18040 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6827 group7_6827_valid 21 ⟨7, 6827, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18041. -/
noncomputable def v18041 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6827 group7_6827_valid 22 ⟨7, 6827, 5, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18042. -/
noncomputable def v18042 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6827 group7_6827_valid 23 ⟨7, 6827, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18043. -/
noncomputable def v18043 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6827 group7_6827_valid 24 ⟨7, 6827, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18044. -/
noncomputable def v18044 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6827 group7_6827_valid 25 ⟨7, 6827, 5, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18045. -/
noncomputable def v18045 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6827 group7_6827_valid 26 ⟨7, 6827, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18046. -/
noncomputable def v18046 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6827 group7_6827_valid 27 ⟨7, 6827, 7, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18047. -/
noncomputable def v18047 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6827 group7_6827_valid 28 ⟨7, 6827, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18048. -/
noncomputable def v18048 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6827 group7_6827_valid 29 ⟨7, 6827, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18049. -/
noncomputable def v18049 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6827 group7_6827_valid 30 ⟨7, 6827, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18050. -/
noncomputable def v18050 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6827 group7_6827_valid 31 ⟨7, 6827, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18051. -/
noncomputable def v18051 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6827 group7_6827_valid 32 ⟨7, 6827, 9, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18052. -/
noncomputable def v18052 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6827 group7_6827_valid 33 ⟨7, 6827, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18053. -/
noncomputable def v18053 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6827 group7_6827_valid 34 ⟨7, 6827, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18054. -/
noncomputable def v18054 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6827 group7_6827_valid 35 ⟨7, 6827, 12, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 6828. -/
noncomputable def group7Mask6828 : List PatternKey := [⟨7, 6828, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6828, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6828, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6828, 2,
    7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6828, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6828, 2, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 6828, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6828, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 6828, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6828, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 6828, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6828, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6828,
    3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6828, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6828, 5, 7, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6828, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6828, 5, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 6828, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6828, 7, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 6828, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6828, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6828, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6828, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6828, 9,
    11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6828, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6828, 11, 11, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6828, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6828, 12, 12, #[0, 0,
    0, 0, 0, 0, 0]⟩]
theorem group7_6828_valid : ∀ k ∈ group7Mask6828, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (6828 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 18055. -/
noncomputable def v18055 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6828 group7_6828_valid 0 ⟨7, 6828, 2, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18056. -/
noncomputable def v18056 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6828 group7_6828_valid 1 ⟨7, 6828, 2, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18057. -/
noncomputable def v18057 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6828 group7_6828_valid 2 ⟨7, 6828, 2, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18058. -/
noncomputable def v18058 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6828 group7_6828_valid 3 ⟨7, 6828, 2, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18059. -/
noncomputable def v18059 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6828 group7_6828_valid 4 ⟨7, 6828, 2, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18060. -/
noncomputable def v18060 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6828 group7_6828_valid 5 ⟨7, 6828, 2, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18061. -/
noncomputable def v18061 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6828 group7_6828_valid 6 ⟨7, 6828, 2, 12, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18062. -/
noncomputable def v18062 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6828 group7_6828_valid 7 ⟨7, 6828, 3, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18063. -/
noncomputable def v18063 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6828 group7_6828_valid 8 ⟨7, 6828, 3, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18064. -/
noncomputable def v18064 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6828 group7_6828_valid 9 ⟨7, 6828, 3, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18065. -/
noncomputable def v18065 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6828 group7_6828_valid 10 ⟨7, 6828, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18066. -/
noncomputable def v18066 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6828 group7_6828_valid 11 ⟨7, 6828, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18067. -/
noncomputable def v18067 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6828 group7_6828_valid 12 ⟨7, 6828, 3, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18068. -/
noncomputable def v18068 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6828 group7_6828_valid 13 ⟨7, 6828, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18069. -/
noncomputable def v18069 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6828 group7_6828_valid 14 ⟨7, 6828, 5, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18070. -/
noncomputable def v18070 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6828 group7_6828_valid 15 ⟨7, 6828, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18071. -/
noncomputable def v18071 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6828 group7_6828_valid 16 ⟨7, 6828, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18072. -/
noncomputable def v18072 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6828 group7_6828_valid 17 ⟨7, 6828, 5, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18073. -/
noncomputable def v18073 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6828 group7_6828_valid 18 ⟨7, 6828, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18074. -/
noncomputable def v18074 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6828 group7_6828_valid 19 ⟨7, 6828, 7, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18075. -/
noncomputable def v18075 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6828 group7_6828_valid 20 ⟨7, 6828, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18076. -/
noncomputable def v18076 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6828 group7_6828_valid 21 ⟨7, 6828, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18077. -/
noncomputable def v18077 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6828 group7_6828_valid 22 ⟨7, 6828, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18078. -/
noncomputable def v18078 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6828 group7_6828_valid 23 ⟨7, 6828, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18079. -/
noncomputable def v18079 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6828 group7_6828_valid 24 ⟨7, 6828, 9, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18080. -/
noncomputable def v18080 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6828 group7_6828_valid 25 ⟨7, 6828, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18081. -/
noncomputable def v18081 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6828 group7_6828_valid 26 ⟨7, 6828, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18082. -/
noncomputable def v18082 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6828 group7_6828_valid 27 ⟨7, 6828, 12, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 6829. -/
noncomputable def group7Mask6829 : List PatternKey := [⟨7, 6829, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6829, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6829, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6829, 0,
    5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6829, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6829, 0, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 6829, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6829, 0, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 6829, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6829, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 6829, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6829, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6829,
    2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6829, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6829, 2, 12, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6829, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6829, 3, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 6829, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6829, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 6829, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6829, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6829, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6829, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6829, 5,
    9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6829, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6829, 5, 12, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 6829, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6829, 7, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 6829, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6829, 7, 12, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 6829, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6829, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6829, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6829, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6829,
    11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6829, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_6829_valid : ∀ k ∈ group7Mask6829, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (6829 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 18083. -/
noncomputable def v18083 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6829 group7_6829_valid 0 ⟨7, 6829, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18084. -/
noncomputable def v18084 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6829 group7_6829_valid 1 ⟨7, 6829, 0, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18085. -/
noncomputable def v18085 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6829 group7_6829_valid 2 ⟨7, 6829, 0, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18086. -/
noncomputable def v18086 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6829 group7_6829_valid 3 ⟨7, 6829, 0, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18087. -/
noncomputable def v18087 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6829 group7_6829_valid 4 ⟨7, 6829, 0, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18088. -/
noncomputable def v18088 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6829 group7_6829_valid 5 ⟨7, 6829, 0, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18089. -/
noncomputable def v18089 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6829 group7_6829_valid 6 ⟨7, 6829, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18090. -/
noncomputable def v18090 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6829 group7_6829_valid 7 ⟨7, 6829, 0, 12, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18091. -/
noncomputable def v18091 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6829 group7_6829_valid 8 ⟨7, 6829, 2, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18092. -/
noncomputable def v18092 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6829 group7_6829_valid 9 ⟨7, 6829, 2, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18093. -/
noncomputable def v18093 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6829 group7_6829_valid 10 ⟨7, 6829, 2, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18094. -/
noncomputable def v18094 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6829 group7_6829_valid 11 ⟨7, 6829, 2, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18095. -/
noncomputable def v18095 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6829 group7_6829_valid 12 ⟨7, 6829, 2, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18096. -/
noncomputable def v18096 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6829 group7_6829_valid 13 ⟨7, 6829, 2, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18097. -/
noncomputable def v18097 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6829 group7_6829_valid 14 ⟨7, 6829, 2, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18098. -/
noncomputable def v18098 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6829 group7_6829_valid 15 ⟨7, 6829, 3, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18099. -/
noncomputable def v18099 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6829 group7_6829_valid 16 ⟨7, 6829, 3, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18100. -/
noncomputable def v18100 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6829 group7_6829_valid 17 ⟨7, 6829, 3, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18101. -/
noncomputable def v18101 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6829 group7_6829_valid 18 ⟨7, 6829, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18102. -/
noncomputable def v18102 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6829 group7_6829_valid 19 ⟨7, 6829, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18103. -/
noncomputable def v18103 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6829 group7_6829_valid 20 ⟨7, 6829, 3, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18104. -/
noncomputable def v18104 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6829 group7_6829_valid 21 ⟨7, 6829, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18105. -/
noncomputable def v18105 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6829 group7_6829_valid 22 ⟨7, 6829, 5, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18106. -/
noncomputable def v18106 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6829 group7_6829_valid 23 ⟨7, 6829, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18107. -/
noncomputable def v18107 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6829 group7_6829_valid 24 ⟨7, 6829, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18108. -/
noncomputable def v18108 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6829 group7_6829_valid 25 ⟨7, 6829, 5, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18109. -/
noncomputable def v18109 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6829 group7_6829_valid 26 ⟨7, 6829, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18110. -/
noncomputable def v18110 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6829 group7_6829_valid 27 ⟨7, 6829, 7, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18111. -/
noncomputable def v18111 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6829 group7_6829_valid 28 ⟨7, 6829, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18112. -/
noncomputable def v18112 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6829 group7_6829_valid 29 ⟨7, 6829, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18113. -/
noncomputable def v18113 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6829 group7_6829_valid 30 ⟨7, 6829, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18114. -/
noncomputable def v18114 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6829 group7_6829_valid 31 ⟨7, 6829, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18115. -/
noncomputable def v18115 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6829 group7_6829_valid 32 ⟨7, 6829, 9, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18116. -/
noncomputable def v18116 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6829 group7_6829_valid 33 ⟨7, 6829, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18117. -/
noncomputable def v18117 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6829 group7_6829_valid 34 ⟨7, 6829, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18118. -/
noncomputable def v18118 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6829 group7_6829_valid 35 ⟨7, 6829, 12, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 6830. -/
noncomputable def group7Mask6830 : List PatternKey := [⟨7, 6830, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6830, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6830, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6830, 1,
    5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6830, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6830, 1, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 6830, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6830, 1, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 6830, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6830, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 6830, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6830, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6830,
    2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6830, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6830, 2, 12, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6830, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6830, 3, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 6830, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6830, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 6830, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6830, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6830, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6830, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6830, 5,
    9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6830, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6830, 5, 12, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 6830, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6830, 7, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 6830, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6830, 7, 12, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 6830, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6830, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6830, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6830, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6830,
    11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6830, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_6830_valid : ∀ k ∈ group7Mask6830, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (6830 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 18119. -/
noncomputable def v18119 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6830 group7_6830_valid 0 ⟨7, 6830, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18120. -/
noncomputable def v18120 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6830 group7_6830_valid 1 ⟨7, 6830, 1, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18121. -/
noncomputable def v18121 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6830 group7_6830_valid 2 ⟨7, 6830, 1, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18122. -/
noncomputable def v18122 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6830 group7_6830_valid 3 ⟨7, 6830, 1, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18123. -/
noncomputable def v18123 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6830 group7_6830_valid 4 ⟨7, 6830, 1, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18124. -/
noncomputable def v18124 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6830 group7_6830_valid 5 ⟨7, 6830, 1, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18125. -/
noncomputable def v18125 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6830 group7_6830_valid 6 ⟨7, 6830, 1, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18126. -/
noncomputable def v18126 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6830 group7_6830_valid 7 ⟨7, 6830, 1, 12, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18127. -/
noncomputable def v18127 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6830 group7_6830_valid 8 ⟨7, 6830, 2, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18128. -/
noncomputable def v18128 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6830 group7_6830_valid 9 ⟨7, 6830, 2, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18129. -/
noncomputable def v18129 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6830 group7_6830_valid 10 ⟨7, 6830, 2, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18130. -/
noncomputable def v18130 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6830 group7_6830_valid 11 ⟨7, 6830, 2, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18131. -/
noncomputable def v18131 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6830 group7_6830_valid 12 ⟨7, 6830, 2, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18132. -/
noncomputable def v18132 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6830 group7_6830_valid 13 ⟨7, 6830, 2, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18133. -/
noncomputable def v18133 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6830 group7_6830_valid 14 ⟨7, 6830, 2, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18134. -/
noncomputable def v18134 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6830 group7_6830_valid 15 ⟨7, 6830, 3, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18135. -/
noncomputable def v18135 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6830 group7_6830_valid 16 ⟨7, 6830, 3, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18136. -/
noncomputable def v18136 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6830 group7_6830_valid 17 ⟨7, 6830, 3, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18137. -/
noncomputable def v18137 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6830 group7_6830_valid 18 ⟨7, 6830, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18138. -/
noncomputable def v18138 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6830 group7_6830_valid 19 ⟨7, 6830, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18139. -/
noncomputable def v18139 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6830 group7_6830_valid 20 ⟨7, 6830, 3, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18140. -/
noncomputable def v18140 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6830 group7_6830_valid 21 ⟨7, 6830, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18141. -/
noncomputable def v18141 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6830 group7_6830_valid 22 ⟨7, 6830, 5, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18142. -/
noncomputable def v18142 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6830 group7_6830_valid 23 ⟨7, 6830, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18143. -/
noncomputable def v18143 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6830 group7_6830_valid 24 ⟨7, 6830, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18144. -/
noncomputable def v18144 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6830 group7_6830_valid 25 ⟨7, 6830, 5, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18145. -/
noncomputable def v18145 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6830 group7_6830_valid 26 ⟨7, 6830, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18146. -/
noncomputable def v18146 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6830 group7_6830_valid 27 ⟨7, 6830, 7, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18147. -/
noncomputable def v18147 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6830 group7_6830_valid 28 ⟨7, 6830, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18148. -/
noncomputable def v18148 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6830 group7_6830_valid 29 ⟨7, 6830, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18149. -/
noncomputable def v18149 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6830 group7_6830_valid 30 ⟨7, 6830, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18150. -/
noncomputable def v18150 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6830 group7_6830_valid 31 ⟨7, 6830, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18151. -/
noncomputable def v18151 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6830 group7_6830_valid 32 ⟨7, 6830, 9, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18152. -/
noncomputable def v18152 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6830 group7_6830_valid 33 ⟨7, 6830, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18153. -/
noncomputable def v18153 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6830 group7_6830_valid 34 ⟨7, 6830, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18154. -/
noncomputable def v18154 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6830 group7_6830_valid 35 ⟨7, 6830, 12, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 6831. -/
noncomputable def group7Mask6831 : List PatternKey := [⟨7, 6831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6831, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6831, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6831, 0,
    3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6831, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6831, 0, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 6831, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6831, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 6831, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 6831, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6831, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6831,
    1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6831, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6831, 1, 9, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 6831, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6831, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 6831, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6831, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 6831, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6831, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6831,
    2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6831, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6831, 2, 12, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6831, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6831, 3, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 6831, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6831, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 6831, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6831, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6831, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6831, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6831, 5,
    9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6831, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6831, 5, 12, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 6831, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6831, 7, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 6831, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6831, 7, 12, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 6831, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6831, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6831, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6831, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6831,
    11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6831, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_6831_valid : ∀ k ∈ group7Mask6831, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (6831 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 18155. -/
noncomputable def v18155 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6831 group7_6831_valid 0 ⟨7, 6831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18156. -/
noncomputable def v18156 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6831 group7_6831_valid 1 ⟨7, 6831, 0, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18157. -/
noncomputable def v18157 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6831 group7_6831_valid 2 ⟨7, 6831, 0, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18158. -/
noncomputable def v18158 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6831 group7_6831_valid 3 ⟨7, 6831, 0, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18159. -/
noncomputable def v18159 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6831 group7_6831_valid 4 ⟨7, 6831, 0, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18160. -/
noncomputable def v18160 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6831 group7_6831_valid 5 ⟨7, 6831, 0, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18161. -/
noncomputable def v18161 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6831 group7_6831_valid 6 ⟨7, 6831, 0, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18162. -/
noncomputable def v18162 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6831 group7_6831_valid 7 ⟨7, 6831, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18163. -/
noncomputable def v18163 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6831 group7_6831_valid 8 ⟨7, 6831, 0, 12, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18164. -/
noncomputable def v18164 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6831 group7_6831_valid 9 ⟨7, 6831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18165. -/
noncomputable def v18165 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6831 group7_6831_valid 10 ⟨7, 6831, 1, 2, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18166. -/
noncomputable def v18166 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6831 group7_6831_valid 11 ⟨7, 6831, 1, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18167. -/
noncomputable def v18167 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6831 group7_6831_valid 12 ⟨7, 6831, 1, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18168. -/
noncomputable def v18168 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6831 group7_6831_valid 13 ⟨7, 6831, 1, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18169. -/
noncomputable def v18169 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6831 group7_6831_valid 14 ⟨7, 6831, 1, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18170. -/
noncomputable def v18170 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6831 group7_6831_valid 15 ⟨7, 6831, 1, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18171. -/
noncomputable def v18171 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6831 group7_6831_valid 16 ⟨7, 6831, 1, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18172. -/
noncomputable def v18172 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6831 group7_6831_valid 17 ⟨7, 6831, 2, 2, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18173. -/
noncomputable def v18173 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6831 group7_6831_valid 18 ⟨7, 6831, 2, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18174. -/
noncomputable def v18174 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6831 group7_6831_valid 19 ⟨7, 6831, 2, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18175. -/
noncomputable def v18175 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6831 group7_6831_valid 20 ⟨7, 6831, 2, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18176. -/
noncomputable def v18176 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6831 group7_6831_valid 21 ⟨7, 6831, 2, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18177. -/
noncomputable def v18177 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6831 group7_6831_valid 22 ⟨7, 6831, 2, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18178. -/
noncomputable def v18178 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6831 group7_6831_valid 23 ⟨7, 6831, 2, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18179. -/
noncomputable def v18179 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6831 group7_6831_valid 24 ⟨7, 6831, 3, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18180. -/
noncomputable def v18180 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6831 group7_6831_valid 25 ⟨7, 6831, 3, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18181. -/
noncomputable def v18181 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6831 group7_6831_valid 26 ⟨7, 6831, 3, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18182. -/
noncomputable def v18182 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6831 group7_6831_valid 27 ⟨7, 6831, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18183. -/
noncomputable def v18183 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6831 group7_6831_valid 28 ⟨7, 6831, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18184. -/
noncomputable def v18184 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6831 group7_6831_valid 29 ⟨7, 6831, 3, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18185. -/
noncomputable def v18185 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6831 group7_6831_valid 30 ⟨7, 6831, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18186. -/
noncomputable def v18186 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6831 group7_6831_valid 31 ⟨7, 6831, 5, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18187. -/
noncomputable def v18187 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6831 group7_6831_valid 32 ⟨7, 6831, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18188. -/
noncomputable def v18188 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6831 group7_6831_valid 33 ⟨7, 6831, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18189. -/
noncomputable def v18189 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6831 group7_6831_valid 34 ⟨7, 6831, 5, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18190. -/
noncomputable def v18190 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6831 group7_6831_valid 35 ⟨7, 6831, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18191. -/
noncomputable def v18191 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6831 group7_6831_valid 36 ⟨7, 6831, 7, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18192. -/
noncomputable def v18192 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6831 group7_6831_valid 37 ⟨7, 6831, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18193. -/
noncomputable def v18193 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6831 group7_6831_valid 38 ⟨7, 6831, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18194. -/
noncomputable def v18194 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6831 group7_6831_valid 39 ⟨7, 6831, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18195. -/
noncomputable def v18195 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6831 group7_6831_valid 40 ⟨7, 6831, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18196. -/
noncomputable def v18196 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6831 group7_6831_valid 41 ⟨7, 6831, 9, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18197. -/
noncomputable def v18197 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6831 group7_6831_valid 42 ⟨7, 6831, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18198. -/
noncomputable def v18198 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6831 group7_6831_valid 43 ⟨7, 6831, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18199. -/
noncomputable def v18199 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6831 group7_6831_valid 44 ⟨7, 6831, 12, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 6840. -/
noncomputable def group7Mask6840 : List PatternKey := [⟨7, 6840, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6840, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6840, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6840, 3,
    7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6840, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6840, 3, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 6840, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6840, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 6840, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6840, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 6840, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6840, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6840,
    7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6840, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6840, 9, 9, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6840, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_6840_valid : ∀ k ∈ group7Mask6840, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (6840 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 18200. -/
noncomputable def v18200 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6840 group7_6840_valid 0 ⟨7, 6840, 3, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18201. -/
noncomputable def v18201 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6840 group7_6840_valid 1 ⟨7, 6840, 3, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18202. -/
noncomputable def v18202 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6840 group7_6840_valid 2 ⟨7, 6840, 3, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18203. -/
noncomputable def v18203 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6840 group7_6840_valid 3 ⟨7, 6840, 3, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18204. -/
noncomputable def v18204 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6840 group7_6840_valid 4 ⟨7, 6840, 3, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18205. -/
noncomputable def v18205 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6840 group7_6840_valid 5 ⟨7, 6840, 3, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18206. -/
noncomputable def v18206 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6840 group7_6840_valid 6 ⟨7, 6840, 3, 12, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18207. -/
noncomputable def v18207 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6840 group7_6840_valid 7 ⟨7, 6840, 5, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18208. -/
noncomputable def v18208 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6840 group7_6840_valid 8 ⟨7, 6840, 5, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18209. -/
noncomputable def v18209 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6840 group7_6840_valid 9 ⟨7, 6840, 5, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18210. -/
noncomputable def v18210 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6840 group7_6840_valid 10 ⟨7, 6840, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18211. -/
noncomputable def v18211 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6840 group7_6840_valid 11 ⟨7, 6840, 7, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18212. -/
noncomputable def v18212 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6840 group7_6840_valid 12 ⟨7, 6840, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18213. -/
noncomputable def v18213 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6840 group7_6840_valid 13 ⟨7, 6840, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18214. -/
noncomputable def v18214 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6840 group7_6840_valid 14 ⟨7, 6840, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18215. -/
noncomputable def v18215 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6840 group7_6840_valid 15 ⟨7, 6840, 9, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 6841. -/
noncomputable def group7Mask6841 : List PatternKey := [⟨7, 6841, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6841, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6841, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6841, 0,
    5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6841, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6841, 0, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 6841, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6841, 0, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 6841, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6841, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 6841, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6841, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6841,
    3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6841, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6841, 3, 12, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6841, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6841, 4, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 6841, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6841, 4, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 6841, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6841, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6841, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6841, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6841, 5,
    9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6841, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6841, 5, 12, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 6841, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6841, 7, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 6841, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6841, 7, 12, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 6841, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6841, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6841, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6841, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6841,
    11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6841, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_6841_valid : ∀ k ∈ group7Mask6841, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (6841 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 18216. -/
noncomputable def v18216 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6841 group7_6841_valid 0 ⟨7, 6841, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18217. -/
noncomputable def v18217 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6841 group7_6841_valid 1 ⟨7, 6841, 0, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18218. -/
noncomputable def v18218 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6841 group7_6841_valid 2 ⟨7, 6841, 0, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18219. -/
noncomputable def v18219 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6841 group7_6841_valid 3 ⟨7, 6841, 0, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18220. -/
noncomputable def v18220 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6841 group7_6841_valid 4 ⟨7, 6841, 0, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18221. -/
noncomputable def v18221 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6841 group7_6841_valid 5 ⟨7, 6841, 0, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18222. -/
noncomputable def v18222 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6841 group7_6841_valid 6 ⟨7, 6841, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18223. -/
noncomputable def v18223 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6841 group7_6841_valid 7 ⟨7, 6841, 0, 12, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18224. -/
noncomputable def v18224 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6841 group7_6841_valid 8 ⟨7, 6841, 3, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18225. -/
noncomputable def v18225 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6841 group7_6841_valid 9 ⟨7, 6841, 3, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18226. -/
noncomputable def v18226 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6841 group7_6841_valid 10 ⟨7, 6841, 3, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18227. -/
noncomputable def v18227 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6841 group7_6841_valid 11 ⟨7, 6841, 3, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18228. -/
noncomputable def v18228 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6841 group7_6841_valid 12 ⟨7, 6841, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18229. -/
noncomputable def v18229 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6841 group7_6841_valid 13 ⟨7, 6841, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18230. -/
noncomputable def v18230 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6841 group7_6841_valid 14 ⟨7, 6841, 3, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18231. -/
noncomputable def v18231 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6841 group7_6841_valid 15 ⟨7, 6841, 4, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18232. -/
noncomputable def v18232 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6841 group7_6841_valid 16 ⟨7, 6841, 4, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18233. -/
noncomputable def v18233 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6841 group7_6841_valid 17 ⟨7, 6841, 4, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18234. -/
noncomputable def v18234 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6841 group7_6841_valid 18 ⟨7, 6841, 4, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18235. -/
noncomputable def v18235 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6841 group7_6841_valid 19 ⟨7, 6841, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18236. -/
noncomputable def v18236 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6841 group7_6841_valid 20 ⟨7, 6841, 4, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18237. -/
noncomputable def v18237 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6841 group7_6841_valid 21 ⟨7, 6841, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18238. -/
noncomputable def v18238 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6841 group7_6841_valid 22 ⟨7, 6841, 5, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18239. -/
noncomputable def v18239 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6841 group7_6841_valid 23 ⟨7, 6841, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18240. -/
noncomputable def v18240 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6841 group7_6841_valid 24 ⟨7, 6841, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18241. -/
noncomputable def v18241 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6841 group7_6841_valid 25 ⟨7, 6841, 5, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18242. -/
noncomputable def v18242 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6841 group7_6841_valid 26 ⟨7, 6841, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18243. -/
noncomputable def v18243 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6841 group7_6841_valid 27 ⟨7, 6841, 7, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18244. -/
noncomputable def v18244 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6841 group7_6841_valid 28 ⟨7, 6841, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18245. -/
noncomputable def v18245 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6841 group7_6841_valid 29 ⟨7, 6841, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18246. -/
noncomputable def v18246 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6841 group7_6841_valid 30 ⟨7, 6841, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18247. -/
noncomputable def v18247 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6841 group7_6841_valid 31 ⟨7, 6841, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18248. -/
noncomputable def v18248 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6841 group7_6841_valid 32 ⟨7, 6841, 9, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18249. -/
noncomputable def v18249 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6841 group7_6841_valid 33 ⟨7, 6841, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18250. -/
noncomputable def v18250 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6841 group7_6841_valid 34 ⟨7, 6841, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18251. -/
noncomputable def v18251 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6841 group7_6841_valid 35 ⟨7, 6841, 12, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18252. -/
noncomputable def v18252 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0006843.keys6843
    EN.Certificate.ReplayTargetKeys.Mask0006843.keys6843_valid 0 ⟨7, 6843, 0, 0, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18253. -/
noncomputable def v18253 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0006843.keys6843
    EN.Certificate.ReplayTargetKeys.Mask0006843.keys6843_valid 1 ⟨7, 6843, 0, 1, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18254. -/
noncomputable def v18254 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0006843.keys6843
    EN.Certificate.ReplayTargetKeys.Mask0006843.keys6843_valid 2 ⟨7, 6843, 0, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18255. -/
noncomputable def v18255 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0006843.keys6843
    EN.Certificate.ReplayTargetKeys.Mask0006843.keys6843_valid 3 ⟨7, 6843, 0, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18256. -/
noncomputable def v18256 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0006843.keys6843
    EN.Certificate.ReplayTargetKeys.Mask0006843.keys6843_valid 4 ⟨7, 6843, 0, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18257. -/
noncomputable def v18257 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0006843.keys6843
    EN.Certificate.ReplayTargetKeys.Mask0006843.keys6843_valid 5 ⟨7, 6843, 0, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18258. -/
noncomputable def v18258 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0006843.keys6843
    EN.Certificate.ReplayTargetKeys.Mask0006843.keys6843_valid 6 ⟨7, 6843, 0, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18259. -/
noncomputable def v18259 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0006843.keys6843
    EN.Certificate.ReplayTargetKeys.Mask0006843.keys6843_valid 7 ⟨7, 6843, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18260. -/
noncomputable def v18260 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0006843.keys6843
    EN.Certificate.ReplayTargetKeys.Mask0006843.keys6843_valid 8 ⟨7, 6843, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18261. -/
noncomputable def v18261 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0006843.keys6843
    EN.Certificate.ReplayTargetKeys.Mask0006843.keys6843_valid 9 ⟨7, 6843, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18262. -/
noncomputable def v18262 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0006843.keys6843
    EN.Certificate.ReplayTargetKeys.Mask0006843.keys6843_valid 10 ⟨7, 6843, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18263. -/
noncomputable def v18263 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0006843.keys6843
    EN.Certificate.ReplayTargetKeys.Mask0006843.keys6843_valid 11 ⟨7, 6843, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18264. -/
noncomputable def v18264 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0006843.keys6843
    EN.Certificate.ReplayTargetKeys.Mask0006843.keys6843_valid 12 ⟨7, 6843, 3, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18265. -/
noncomputable def v18265 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0006843.keys6843
    EN.Certificate.ReplayTargetKeys.Mask0006843.keys6843_valid 13 ⟨7, 6843, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18266. -/
noncomputable def v18266 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0006843.keys6843
    EN.Certificate.ReplayTargetKeys.Mask0006843.keys6843_valid 14 ⟨7, 6843, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18267. -/
noncomputable def v18267 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0006843.keys6843
    EN.Certificate.ReplayTargetKeys.Mask0006843.keys6843_valid 15 ⟨7, 6843, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18268. -/
noncomputable def v18268 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0006843.keys6843
    EN.Certificate.ReplayTargetKeys.Mask0006843.keys6843_valid 16 ⟨7, 6843, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18269. -/
noncomputable def v18269 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0006843.keys6843
    EN.Certificate.ReplayTargetKeys.Mask0006843.keys6843_valid 17 ⟨7, 6843, 5, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18270. -/
noncomputable def v18270 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0006843.keys6843
    EN.Certificate.ReplayTargetKeys.Mask0006843.keys6843_valid 18 ⟨7, 6843, 5, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18271. -/
noncomputable def v18271 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0006843.keys6843
    EN.Certificate.ReplayTargetKeys.Mask0006843.keys6843_valid 19 ⟨7, 6843, 7, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18272. -/
noncomputable def v18272 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0006843.keys6843
    EN.Certificate.ReplayTargetKeys.Mask0006843.keys6843_valid 20 ⟨7, 6843, 7, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18273. -/
noncomputable def v18273 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0006843.keys6843
    EN.Certificate.ReplayTargetKeys.Mask0006843.keys6843_valid 21 ⟨7, 6843, 7, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18274. -/
noncomputable def v18274 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0006843.keys6843
    EN.Certificate.ReplayTargetKeys.Mask0006843.keys6843_valid 22 ⟨7, 6843, 7, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18275. -/
noncomputable def v18275 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0006843.keys6843
    EN.Certificate.ReplayTargetKeys.Mask0006843.keys6843_valid 23 ⟨7, 6843, 9, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18276. -/
noncomputable def v18276 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0006843.keys6843
    EN.Certificate.ReplayTargetKeys.Mask0006843.keys6843_valid 24 ⟨7, 6843, 9, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 6844. -/
noncomputable def group7Mask6844 : List PatternKey := [⟨7, 6844, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6844, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6844, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6844, 2,
    7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6844, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6844, 3, 3, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 6844, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6844, 3, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 6844, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6844, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 6844, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6844, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6844,
    5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6844, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6844, 5, 9, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 6844, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6844, 7, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 6844, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6844, 7, 12, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 6844, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6844, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_6844_valid : ∀ k ∈ group7Mask6844, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (6844 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 18277. -/
noncomputable def v18277 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6844 group7_6844_valid 0 ⟨7, 6844, 2, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18278. -/
noncomputable def v18278 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6844 group7_6844_valid 1 ⟨7, 6844, 2, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18279. -/
noncomputable def v18279 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6844 group7_6844_valid 2 ⟨7, 6844, 2, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18280. -/
noncomputable def v18280 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6844 group7_6844_valid 3 ⟨7, 6844, 2, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18281. -/
noncomputable def v18281 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6844 group7_6844_valid 4 ⟨7, 6844, 2, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18282. -/
noncomputable def v18282 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6844 group7_6844_valid 5 ⟨7, 6844, 3, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18283. -/
noncomputable def v18283 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6844 group7_6844_valid 6 ⟨7, 6844, 3, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18284. -/
noncomputable def v18284 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6844 group7_6844_valid 7 ⟨7, 6844, 3, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18285. -/
noncomputable def v18285 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6844 group7_6844_valid 8 ⟨7, 6844, 3, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18286. -/
noncomputable def v18286 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6844 group7_6844_valid 9 ⟨7, 6844, 3, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18287. -/
noncomputable def v18287 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6844 group7_6844_valid 10 ⟨7, 6844, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18288. -/
noncomputable def v18288 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6844 group7_6844_valid 11 ⟨7, 6844, 3, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18289. -/
noncomputable def v18289 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6844 group7_6844_valid 12 ⟨7, 6844, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18290. -/
noncomputable def v18290 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6844 group7_6844_valid 13 ⟨7, 6844, 5, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18291. -/
noncomputable def v18291 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6844 group7_6844_valid 14 ⟨7, 6844, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18292. -/
noncomputable def v18292 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6844 group7_6844_valid 15 ⟨7, 6844, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18293. -/
noncomputable def v18293 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6844 group7_6844_valid 16 ⟨7, 6844, 7, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18294. -/
noncomputable def v18294 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6844 group7_6844_valid 17 ⟨7, 6844, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18295. -/
noncomputable def v18295 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6844 group7_6844_valid 18 ⟨7, 6844, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18296. -/
noncomputable def v18296 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6844 group7_6844_valid 19 ⟨7, 6844, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18297. -/
noncomputable def v18297 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6844 group7_6844_valid 20 ⟨7, 6844, 9, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 6845. -/
noncomputable def group7Mask6845 : List PatternKey := [⟨7, 6845, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6845, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6845, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6845, 0,
    4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6845, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6845, 0, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 6845, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6845, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 6845, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6845, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 6845, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6845, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6845,
    2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6845, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6845, 2, 9, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 6845, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6845, 2, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 6845, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6845, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 6845, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6845, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6845,
    3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6845, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6845, 3, 12, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6845, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6845, 4, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 6845, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6845, 4, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 6845, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6845, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6845, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6845, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6845, 5,
    9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6845, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6845, 5, 12, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 6845, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6845, 7, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 6845, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6845, 7, 12, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 6845, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6845, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6845, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6845, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6845,
    11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6845, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_6845_valid : ∀ k ∈ group7Mask6845, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (6845 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 18298. -/
noncomputable def v18298 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6845 group7_6845_valid 0 ⟨7, 6845, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18299. -/
noncomputable def v18299 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6845 group7_6845_valid 1 ⟨7, 6845, 0, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18300. -/
noncomputable def v18300 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6845 group7_6845_valid 2 ⟨7, 6845, 0, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18301. -/
noncomputable def v18301 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6845 group7_6845_valid 3 ⟨7, 6845, 0, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18302. -/
noncomputable def v18302 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6845 group7_6845_valid 4 ⟨7, 6845, 0, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18303. -/
noncomputable def v18303 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6845 group7_6845_valid 5 ⟨7, 6845, 0, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18304. -/
noncomputable def v18304 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6845 group7_6845_valid 6 ⟨7, 6845, 0, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18305. -/
noncomputable def v18305 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6845 group7_6845_valid 7 ⟨7, 6845, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18306. -/
noncomputable def v18306 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6845 group7_6845_valid 8 ⟨7, 6845, 0, 12, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18307. -/
noncomputable def v18307 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6845 group7_6845_valid 9 ⟨7, 6845, 2, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18308. -/
noncomputable def v18308 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6845 group7_6845_valid 10 ⟨7, 6845, 2, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18309. -/
noncomputable def v18309 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6845 group7_6845_valid 11 ⟨7, 6845, 2, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18310. -/
noncomputable def v18310 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6845 group7_6845_valid 12 ⟨7, 6845, 2, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18311. -/
noncomputable def v18311 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6845 group7_6845_valid 13 ⟨7, 6845, 2, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18312. -/
noncomputable def v18312 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6845 group7_6845_valid 14 ⟨7, 6845, 2, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18313. -/
noncomputable def v18313 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6845 group7_6845_valid 15 ⟨7, 6845, 2, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18314. -/
noncomputable def v18314 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6845 group7_6845_valid 16 ⟨7, 6845, 2, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18315. -/
noncomputable def v18315 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6845 group7_6845_valid 17 ⟨7, 6845, 3, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18316. -/
noncomputable def v18316 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6845 group7_6845_valid 18 ⟨7, 6845, 3, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18317. -/
noncomputable def v18317 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6845 group7_6845_valid 19 ⟨7, 6845, 3, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18318. -/
noncomputable def v18318 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6845 group7_6845_valid 20 ⟨7, 6845, 3, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18319. -/
noncomputable def v18319 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6845 group7_6845_valid 21 ⟨7, 6845, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18320. -/
noncomputable def v18320 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6845 group7_6845_valid 22 ⟨7, 6845, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18321. -/
noncomputable def v18321 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6845 group7_6845_valid 23 ⟨7, 6845, 3, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18322. -/
noncomputable def v18322 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6845 group7_6845_valid 24 ⟨7, 6845, 4, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18323. -/
noncomputable def v18323 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6845 group7_6845_valid 25 ⟨7, 6845, 4, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18324. -/
noncomputable def v18324 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6845 group7_6845_valid 26 ⟨7, 6845, 4, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18325. -/
noncomputable def v18325 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6845 group7_6845_valid 27 ⟨7, 6845, 4, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18326. -/
noncomputable def v18326 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6845 group7_6845_valid 28 ⟨7, 6845, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18327. -/
noncomputable def v18327 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6845 group7_6845_valid 29 ⟨7, 6845, 4, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18328. -/
noncomputable def v18328 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6845 group7_6845_valid 30 ⟨7, 6845, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18329. -/
noncomputable def v18329 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6845 group7_6845_valid 31 ⟨7, 6845, 5, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18330. -/
noncomputable def v18330 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6845 group7_6845_valid 32 ⟨7, 6845, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18331. -/
noncomputable def v18331 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6845 group7_6845_valid 33 ⟨7, 6845, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18332. -/
noncomputable def v18332 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6845 group7_6845_valid 34 ⟨7, 6845, 5, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18333. -/
noncomputable def v18333 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6845 group7_6845_valid 35 ⟨7, 6845, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18334. -/
noncomputable def v18334 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6845 group7_6845_valid 36 ⟨7, 6845, 7, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18335. -/
noncomputable def v18335 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6845 group7_6845_valid 37 ⟨7, 6845, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18336. -/
noncomputable def v18336 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6845 group7_6845_valid 38 ⟨7, 6845, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18337. -/
noncomputable def v18337 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6845 group7_6845_valid 39 ⟨7, 6845, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18338. -/
noncomputable def v18338 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6845 group7_6845_valid 40 ⟨7, 6845, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18339. -/
noncomputable def v18339 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6845 group7_6845_valid 41 ⟨7, 6845, 9, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18340. -/
noncomputable def v18340 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6845 group7_6845_valid 42 ⟨7, 6845, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18341. -/
noncomputable def v18341 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6845 group7_6845_valid 43 ⟨7, 6845, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18342. -/
noncomputable def v18342 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6845 group7_6845_valid 44 ⟨7, 6845, 12, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 6847. -/
noncomputable def group7Mask6847 : List PatternKey := [⟨7, 6847, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6847, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6847, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6847, 0,
    3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6847, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6847, 0, 5, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 6847, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6847, 0, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 6847, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6847, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 6847, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6847, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6847,
    2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6847, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6847, 2, 9, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 6847, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6847, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 6847, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6847, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 6847, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6847, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6847,
    3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6847, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6847, 5, 7, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6847, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6847, 7, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 6847, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6847, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 6847, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6847, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6847, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_6847_valid : ∀ k ∈ group7Mask6847, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (6847 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 18343. -/
noncomputable def v18343 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6847 group7_6847_valid 0 ⟨7, 6847, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18344. -/
noncomputable def v18344 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6847 group7_6847_valid 1 ⟨7, 6847, 0, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18345. -/
noncomputable def v18345 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6847 group7_6847_valid 2 ⟨7, 6847, 0, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18346. -/
noncomputable def v18346 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6847 group7_6847_valid 3 ⟨7, 6847, 0, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18347. -/
noncomputable def v18347 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6847 group7_6847_valid 4 ⟨7, 6847, 0, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18348. -/
noncomputable def v18348 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6847 group7_6847_valid 5 ⟨7, 6847, 0, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18349. -/
noncomputable def v18349 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6847 group7_6847_valid 6 ⟨7, 6847, 0, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18350. -/
noncomputable def v18350 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6847 group7_6847_valid 7 ⟨7, 6847, 0, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18351. -/
noncomputable def v18351 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6847 group7_6847_valid 8 ⟨7, 6847, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18352. -/
noncomputable def v18352 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6847 group7_6847_valid 9 ⟨7, 6847, 0, 12, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18353. -/
noncomputable def v18353 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6847 group7_6847_valid 10 ⟨7, 6847, 2, 2, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18354. -/
noncomputable def v18354 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6847 group7_6847_valid 11 ⟨7, 6847, 2, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18355. -/
noncomputable def v18355 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6847 group7_6847_valid 12 ⟨7, 6847, 2, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18356. -/
noncomputable def v18356 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6847 group7_6847_valid 13 ⟨7, 6847, 2, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18357. -/
noncomputable def v18357 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6847 group7_6847_valid 14 ⟨7, 6847, 2, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18358. -/
noncomputable def v18358 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6847 group7_6847_valid 15 ⟨7, 6847, 3, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18359. -/
noncomputable def v18359 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6847 group7_6847_valid 16 ⟨7, 6847, 3, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18360. -/
noncomputable def v18360 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6847 group7_6847_valid 17 ⟨7, 6847, 3, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18361. -/
noncomputable def v18361 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6847 group7_6847_valid 18 ⟨7, 6847, 3, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18362. -/
noncomputable def v18362 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6847 group7_6847_valid 19 ⟨7, 6847, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18363. -/
noncomputable def v18363 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6847 group7_6847_valid 20 ⟨7, 6847, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18364. -/
noncomputable def v18364 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6847 group7_6847_valid 21 ⟨7, 6847, 3, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18365. -/
noncomputable def v18365 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6847 group7_6847_valid 22 ⟨7, 6847, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18366. -/
noncomputable def v18366 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6847 group7_6847_valid 23 ⟨7, 6847, 5, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18367. -/
noncomputable def v18367 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6847 group7_6847_valid 24 ⟨7, 6847, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18368. -/
noncomputable def v18368 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6847 group7_6847_valid 25 ⟨7, 6847, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18369. -/
noncomputable def v18369 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6847 group7_6847_valid 26 ⟨7, 6847, 7, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18370. -/
noncomputable def v18370 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6847 group7_6847_valid 27 ⟨7, 6847, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18371. -/
noncomputable def v18371 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6847 group7_6847_valid 28 ⟨7, 6847, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18372. -/
noncomputable def v18372 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6847 group7_6847_valid 29 ⟨7, 6847, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18373. -/
noncomputable def v18373 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6847 group7_6847_valid 30 ⟨7, 6847, 9, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 6887. -/
noncomputable def group7Mask6887 : List PatternKey := [⟨7, 6887, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6887, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6887, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6887, 0,
    5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6887, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6887, 0, 12, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 6887, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6887, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 6887, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6887, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 6887, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6887, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_6887_valid : ∀ k ∈ group7Mask6887, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (6887 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 18374. -/
noncomputable def v18374 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6887 group7_6887_valid 0 ⟨7, 6887, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18375. -/
noncomputable def v18375 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6887 group7_6887_valid 1 ⟨7, 6887, 0, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18376. -/
noncomputable def v18376 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6887 group7_6887_valid 2 ⟨7, 6887, 0, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18377. -/
noncomputable def v18377 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6887 group7_6887_valid 3 ⟨7, 6887, 0, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18378. -/
noncomputable def v18378 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6887 group7_6887_valid 4 ⟨7, 6887, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18379. -/
noncomputable def v18379 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6887 group7_6887_valid 5 ⟨7, 6887, 0, 12, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18380. -/
noncomputable def v18380 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6887 group7_6887_valid 6 ⟨7, 6887, 2, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18381. -/
noncomputable def v18381 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6887 group7_6887_valid 7 ⟨7, 6887, 2, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18382. -/
noncomputable def v18382 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6887 group7_6887_valid 8 ⟨7, 6887, 2, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18383. -/
noncomputable def v18383 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6887 group7_6887_valid 9 ⟨7, 6887, 2, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18384. -/
noncomputable def v18384 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6887 group7_6887_valid 10 ⟨7, 6887, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18385. -/
noncomputable def v18385 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6887 group7_6887_valid 11 ⟨7, 6887, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 6890. -/
noncomputable def group7Mask6890 : List PatternKey := [⟨7, 6890, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6890, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6890, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6890, 1,
    6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6890, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6890, 1, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 6890, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6890, 1, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 6890, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6890, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 6890, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6890, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6890,
    3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6890, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6890, 5, 5, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6890, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6890, 5, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 6890, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6890, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 6890, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_6890_valid : ∀ k ∈ group7Mask6890, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (6890 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 18386. -/
noncomputable def v18386 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6890 group7_6890_valid 0 ⟨7, 6890, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18387. -/
noncomputable def v18387 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6890 group7_6890_valid 1 ⟨7, 6890, 1, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18388. -/
noncomputable def v18388 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6890 group7_6890_valid 2 ⟨7, 6890, 1, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18389. -/
noncomputable def v18389 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6890 group7_6890_valid 3 ⟨7, 6890, 1, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18390. -/
noncomputable def v18390 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6890 group7_6890_valid 4 ⟨7, 6890, 1, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18391. -/
noncomputable def v18391 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6890 group7_6890_valid 5 ⟨7, 6890, 1, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18392. -/
noncomputable def v18392 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6890 group7_6890_valid 6 ⟨7, 6890, 1, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18393. -/
noncomputable def v18393 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6890 group7_6890_valid 7 ⟨7, 6890, 1, 12, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18394. -/
noncomputable def v18394 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6890 group7_6890_valid 8 ⟨7, 6890, 3, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18395. -/
noncomputable def v18395 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6890 group7_6890_valid 9 ⟨7, 6890, 3, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18396. -/
noncomputable def v18396 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6890 group7_6890_valid 10 ⟨7, 6890, 3, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18397. -/
noncomputable def v18397 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6890 group7_6890_valid 11 ⟨7, 6890, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18398. -/
noncomputable def v18398 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6890 group7_6890_valid 12 ⟨7, 6890, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18399. -/
noncomputable def v18399 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6890 group7_6890_valid 13 ⟨7, 6890, 3, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18400. -/
noncomputable def v18400 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6890 group7_6890_valid 14 ⟨7, 6890, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18401. -/
noncomputable def v18401 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6890 group7_6890_valid 15 ⟨7, 6890, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18402. -/
noncomputable def v18402 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6890 group7_6890_valid 16 ⟨7, 6890, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18403. -/
noncomputable def v18403 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6890 group7_6890_valid 17 ⟨7, 6890, 5, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18404. -/
noncomputable def v18404 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6890 group7_6890_valid 18 ⟨7, 6890, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18405. -/
noncomputable def v18405 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6890 group7_6890_valid 19 ⟨7, 6890, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 6891. -/
noncomputable def group7Mask6891 : List PatternKey := [⟨7, 6891, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6891, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6891, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6891, 0,
    5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6891, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6891, 1, 1, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 6891, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6891, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 6891, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6891, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 6891, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6891, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6891,
    1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6891, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6891, 3, 5, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6891, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6891, 3, 9, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 6891, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6891, 3, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 6891, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6891, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6891, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6891, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6891,
    11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6891, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_6891_valid : ∀ k ∈ group7Mask6891, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (6891 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 18406. -/
noncomputable def v18406 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6891 group7_6891_valid 0 ⟨7, 6891, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18407. -/
noncomputable def v18407 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6891 group7_6891_valid 1 ⟨7, 6891, 0, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18408. -/
noncomputable def v18408 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6891 group7_6891_valid 2 ⟨7, 6891, 0, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18409. -/
noncomputable def v18409 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6891 group7_6891_valid 3 ⟨7, 6891, 0, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18410. -/
noncomputable def v18410 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6891 group7_6891_valid 4 ⟨7, 6891, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18411. -/
noncomputable def v18411 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6891 group7_6891_valid 5 ⟨7, 6891, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18412. -/
noncomputable def v18412 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6891 group7_6891_valid 6 ⟨7, 6891, 1, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18413. -/
noncomputable def v18413 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6891 group7_6891_valid 7 ⟨7, 6891, 1, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18414. -/
noncomputable def v18414 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6891 group7_6891_valid 8 ⟨7, 6891, 1, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18415. -/
noncomputable def v18415 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6891 group7_6891_valid 9 ⟨7, 6891, 1, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18416. -/
noncomputable def v18416 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6891 group7_6891_valid 10 ⟨7, 6891, 1, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18417. -/
noncomputable def v18417 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6891 group7_6891_valid 11 ⟨7, 6891, 1, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18418. -/
noncomputable def v18418 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6891 group7_6891_valid 12 ⟨7, 6891, 1, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18419. -/
noncomputable def v18419 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6891 group7_6891_valid 13 ⟨7, 6891, 3, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18420. -/
noncomputable def v18420 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6891 group7_6891_valid 14 ⟨7, 6891, 3, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18421. -/
noncomputable def v18421 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6891 group7_6891_valid 15 ⟨7, 6891, 3, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18422. -/
noncomputable def v18422 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6891 group7_6891_valid 16 ⟨7, 6891, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18423. -/
noncomputable def v18423 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6891 group7_6891_valid 17 ⟨7, 6891, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18424. -/
noncomputable def v18424 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6891 group7_6891_valid 18 ⟨7, 6891, 3, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18425. -/
noncomputable def v18425 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6891 group7_6891_valid 19 ⟨7, 6891, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18426. -/
noncomputable def v18426 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6891 group7_6891_valid 20 ⟨7, 6891, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18427. -/
noncomputable def v18427 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6891 group7_6891_valid 21 ⟨7, 6891, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18428. -/
noncomputable def v18428 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6891 group7_6891_valid 22 ⟨7, 6891, 5, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18429. -/
noncomputable def v18429 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6891 group7_6891_valid 23 ⟨7, 6891, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18430. -/
noncomputable def v18430 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6891 group7_6891_valid 24 ⟨7, 6891, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 6892. -/
noncomputable def group7Mask6892 : List PatternKey := [⟨7, 6892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6892, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6892, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6892, 2,
    6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6892, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6892, 2, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 6892, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6892, 2, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 6892, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6892, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 6892, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6892, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6892,
    3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6892, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6892, 3, 12, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6892, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6892, 5, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 6892, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6892, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 6892, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6892, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6892, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6892, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6892, 6,
    9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6892, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6892, 6, 12, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 6892, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6892, 7, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 6892, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6892, 7, 12, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 6892, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6892, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6892, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6892, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6892,
    11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6892, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_6892_valid : ∀ k ∈ group7Mask6892, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (6892 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 18431. -/
noncomputable def v18431 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6892 group7_6892_valid 0 ⟨7, 6892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18432. -/
noncomputable def v18432 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6892 group7_6892_valid 1 ⟨7, 6892, 2, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18433. -/
noncomputable def v18433 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6892 group7_6892_valid 2 ⟨7, 6892, 2, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18434. -/
noncomputable def v18434 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6892 group7_6892_valid 3 ⟨7, 6892, 2, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18435. -/
noncomputable def v18435 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6892 group7_6892_valid 4 ⟨7, 6892, 2, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18436. -/
noncomputable def v18436 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6892 group7_6892_valid 5 ⟨7, 6892, 2, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18437. -/
noncomputable def v18437 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6892 group7_6892_valid 6 ⟨7, 6892, 2, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18438. -/
noncomputable def v18438 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6892 group7_6892_valid 7 ⟨7, 6892, 2, 12, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18439. -/
noncomputable def v18439 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6892 group7_6892_valid 8 ⟨7, 6892, 3, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18440. -/
noncomputable def v18440 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6892 group7_6892_valid 9 ⟨7, 6892, 3, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18441. -/
noncomputable def v18441 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6892 group7_6892_valid 10 ⟨7, 6892, 3, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18442. -/
noncomputable def v18442 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6892 group7_6892_valid 11 ⟨7, 6892, 3, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18443. -/
noncomputable def v18443 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6892 group7_6892_valid 12 ⟨7, 6892, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18444. -/
noncomputable def v18444 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6892 group7_6892_valid 13 ⟨7, 6892, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18445. -/
noncomputable def v18445 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6892 group7_6892_valid 14 ⟨7, 6892, 3, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18446. -/
noncomputable def v18446 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6892 group7_6892_valid 15 ⟨7, 6892, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18447. -/
noncomputable def v18447 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6892 group7_6892_valid 16 ⟨7, 6892, 5, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18448. -/
noncomputable def v18448 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6892 group7_6892_valid 17 ⟨7, 6892, 5, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18449. -/
noncomputable def v18449 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6892 group7_6892_valid 18 ⟨7, 6892, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18450. -/
noncomputable def v18450 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6892 group7_6892_valid 19 ⟨7, 6892, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18451. -/
noncomputable def v18451 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6892 group7_6892_valid 20 ⟨7, 6892, 5, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18452. -/
noncomputable def v18452 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6892 group7_6892_valid 21 ⟨7, 6892, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18453. -/
noncomputable def v18453 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6892 group7_6892_valid 22 ⟨7, 6892, 6, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18454. -/
noncomputable def v18454 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6892 group7_6892_valid 23 ⟨7, 6892, 6, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18455. -/
noncomputable def v18455 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6892 group7_6892_valid 24 ⟨7, 6892, 6, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18456. -/
noncomputable def v18456 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6892 group7_6892_valid 25 ⟨7, 6892, 6, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18457. -/
noncomputable def v18457 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6892 group7_6892_valid 26 ⟨7, 6892, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18458. -/
noncomputable def v18458 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6892 group7_6892_valid 27 ⟨7, 6892, 7, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18459. -/
noncomputable def v18459 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6892 group7_6892_valid 28 ⟨7, 6892, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18460. -/
noncomputable def v18460 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6892 group7_6892_valid 29 ⟨7, 6892, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18461. -/
noncomputable def v18461 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6892 group7_6892_valid 30 ⟨7, 6892, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18462. -/
noncomputable def v18462 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6892 group7_6892_valid 31 ⟨7, 6892, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18463. -/
noncomputable def v18463 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6892 group7_6892_valid 32 ⟨7, 6892, 9, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18464. -/
noncomputable def v18464 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6892 group7_6892_valid 33 ⟨7, 6892, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18465. -/
noncomputable def v18465 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6892 group7_6892_valid 34 ⟨7, 6892, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18466. -/
noncomputable def v18466 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6892 group7_6892_valid 35 ⟨7, 6892, 12, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 6893. -/
noncomputable def group7Mask6893 : List PatternKey := [⟨7, 6893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6893, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6893, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6893, 0,
    5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6893, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6893, 0, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 6893, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6893, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 6893, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6893, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 6893, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6893, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6893,
    2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6893, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6893, 2, 9, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 6893, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6893, 2, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 6893, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6893, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 6893, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6893, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6893,
    3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6893, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6893, 3, 12, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6893, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6893, 5, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 6893, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6893, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 6893, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6893, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6893, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6893, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6893, 6,
    9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6893, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6893, 6, 12, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 6893, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6893, 7, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 6893, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6893, 7, 12, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 6893, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6893, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6893, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6893, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6893,
    11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6893, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_6893_valid : ∀ k ∈ group7Mask6893, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (6893 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 18467. -/
noncomputable def v18467 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6893 group7_6893_valid 0 ⟨7, 6893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18468. -/
noncomputable def v18468 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6893 group7_6893_valid 1 ⟨7, 6893, 0, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18469. -/
noncomputable def v18469 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6893 group7_6893_valid 2 ⟨7, 6893, 0, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18470. -/
noncomputable def v18470 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6893 group7_6893_valid 3 ⟨7, 6893, 0, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18471. -/
noncomputable def v18471 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6893 group7_6893_valid 4 ⟨7, 6893, 0, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18472. -/
noncomputable def v18472 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6893 group7_6893_valid 5 ⟨7, 6893, 0, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18473. -/
noncomputable def v18473 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6893 group7_6893_valid 6 ⟨7, 6893, 0, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18474. -/
noncomputable def v18474 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6893 group7_6893_valid 7 ⟨7, 6893, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18475. -/
noncomputable def v18475 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6893 group7_6893_valid 8 ⟨7, 6893, 0, 12, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18476. -/
noncomputable def v18476 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6893 group7_6893_valid 9 ⟨7, 6893, 2, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18477. -/
noncomputable def v18477 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6893 group7_6893_valid 10 ⟨7, 6893, 2, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18478. -/
noncomputable def v18478 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6893 group7_6893_valid 11 ⟨7, 6893, 2, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18479. -/
noncomputable def v18479 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6893 group7_6893_valid 12 ⟨7, 6893, 2, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18480. -/
noncomputable def v18480 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6893 group7_6893_valid 13 ⟨7, 6893, 2, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18481. -/
noncomputable def v18481 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6893 group7_6893_valid 14 ⟨7, 6893, 2, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18482. -/
noncomputable def v18482 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6893 group7_6893_valid 15 ⟨7, 6893, 2, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18483. -/
noncomputable def v18483 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6893 group7_6893_valid 16 ⟨7, 6893, 2, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18484. -/
noncomputable def v18484 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6893 group7_6893_valid 17 ⟨7, 6893, 3, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18485. -/
noncomputable def v18485 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6893 group7_6893_valid 18 ⟨7, 6893, 3, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18486. -/
noncomputable def v18486 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6893 group7_6893_valid 19 ⟨7, 6893, 3, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18487. -/
noncomputable def v18487 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6893 group7_6893_valid 20 ⟨7, 6893, 3, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18488. -/
noncomputable def v18488 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6893 group7_6893_valid 21 ⟨7, 6893, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18489. -/
noncomputable def v18489 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6893 group7_6893_valid 22 ⟨7, 6893, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18490. -/
noncomputable def v18490 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6893 group7_6893_valid 23 ⟨7, 6893, 3, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18491. -/
noncomputable def v18491 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6893 group7_6893_valid 24 ⟨7, 6893, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18492. -/
noncomputable def v18492 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6893 group7_6893_valid 25 ⟨7, 6893, 5, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18493. -/
noncomputable def v18493 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6893 group7_6893_valid 26 ⟨7, 6893, 5, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18494. -/
noncomputable def v18494 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6893 group7_6893_valid 27 ⟨7, 6893, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18495. -/
noncomputable def v18495 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6893 group7_6893_valid 28 ⟨7, 6893, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18496. -/
noncomputable def v18496 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6893 group7_6893_valid 29 ⟨7, 6893, 5, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18497. -/
noncomputable def v18497 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6893 group7_6893_valid 30 ⟨7, 6893, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18498. -/
noncomputable def v18498 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6893 group7_6893_valid 31 ⟨7, 6893, 6, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18499. -/
noncomputable def v18499 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6893 group7_6893_valid 32 ⟨7, 6893, 6, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18500. -/
noncomputable def v18500 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6893 group7_6893_valid 33 ⟨7, 6893, 6, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18501. -/
noncomputable def v18501 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6893 group7_6893_valid 34 ⟨7, 6893, 6, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18502. -/
noncomputable def v18502 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6893 group7_6893_valid 35 ⟨7, 6893, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18503. -/
noncomputable def v18503 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6893 group7_6893_valid 36 ⟨7, 6893, 7, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18504. -/
noncomputable def v18504 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6893 group7_6893_valid 37 ⟨7, 6893, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18505. -/
noncomputable def v18505 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6893 group7_6893_valid 38 ⟨7, 6893, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18506. -/
noncomputable def v18506 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6893 group7_6893_valid 39 ⟨7, 6893, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18507. -/
noncomputable def v18507 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6893 group7_6893_valid 40 ⟨7, 6893, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18508. -/
noncomputable def v18508 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6893 group7_6893_valid 41 ⟨7, 6893, 9, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18509. -/
noncomputable def v18509 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6893 group7_6893_valid 42 ⟨7, 6893, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18510. -/
noncomputable def v18510 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6893 group7_6893_valid 43 ⟨7, 6893, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18511. -/
noncomputable def v18511 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6893 group7_6893_valid 44 ⟨7, 6893, 12, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 6894. -/
noncomputable def group7Mask6894 : List PatternKey := [⟨7, 6894, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6894, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6894, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6894, 1,
    5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6894, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6894, 1, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 6894, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6894, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 6894, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6894, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 6894, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6894, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6894,
    2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6894, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6894, 2, 9, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 6894, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6894, 2, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 6894, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6894, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 6894, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6894, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6894,
    3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6894, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6894, 3, 12, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6894, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6894, 5, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 6894, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6894, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 6894, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6894, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6894, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6894, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6894, 6,
    9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6894, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6894, 6, 12, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 6894, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6894, 7, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 6894, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6894, 7, 12, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 6894, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6894, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6894, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6894, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6894,
    11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6894, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_6894_valid : ∀ k ∈ group7Mask6894, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (6894 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 18512. -/
noncomputable def v18512 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6894 group7_6894_valid 0 ⟨7, 6894, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18513. -/
noncomputable def v18513 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6894 group7_6894_valid 1 ⟨7, 6894, 1, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18514. -/
noncomputable def v18514 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6894 group7_6894_valid 2 ⟨7, 6894, 1, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18515. -/
noncomputable def v18515 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6894 group7_6894_valid 3 ⟨7, 6894, 1, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18516. -/
noncomputable def v18516 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6894 group7_6894_valid 4 ⟨7, 6894, 1, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18517. -/
noncomputable def v18517 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6894 group7_6894_valid 5 ⟨7, 6894, 1, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18518. -/
noncomputable def v18518 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6894 group7_6894_valid 6 ⟨7, 6894, 1, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18519. -/
noncomputable def v18519 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6894 group7_6894_valid 7 ⟨7, 6894, 1, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18520. -/
noncomputable def v18520 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6894 group7_6894_valid 8 ⟨7, 6894, 1, 12, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18521. -/
noncomputable def v18521 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6894 group7_6894_valid 9 ⟨7, 6894, 2, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18522. -/
noncomputable def v18522 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6894 group7_6894_valid 10 ⟨7, 6894, 2, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18523. -/
noncomputable def v18523 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6894 group7_6894_valid 11 ⟨7, 6894, 2, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18524. -/
noncomputable def v18524 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6894 group7_6894_valid 12 ⟨7, 6894, 2, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18525. -/
noncomputable def v18525 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6894 group7_6894_valid 13 ⟨7, 6894, 2, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18526. -/
noncomputable def v18526 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6894 group7_6894_valid 14 ⟨7, 6894, 2, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18527. -/
noncomputable def v18527 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6894 group7_6894_valid 15 ⟨7, 6894, 2, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18528. -/
noncomputable def v18528 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6894 group7_6894_valid 16 ⟨7, 6894, 2, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18529. -/
noncomputable def v18529 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6894 group7_6894_valid 17 ⟨7, 6894, 3, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18530. -/
noncomputable def v18530 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6894 group7_6894_valid 18 ⟨7, 6894, 3, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18531. -/
noncomputable def v18531 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6894 group7_6894_valid 19 ⟨7, 6894, 3, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18532. -/
noncomputable def v18532 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6894 group7_6894_valid 20 ⟨7, 6894, 3, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18533. -/
noncomputable def v18533 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6894 group7_6894_valid 21 ⟨7, 6894, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18534. -/
noncomputable def v18534 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6894 group7_6894_valid 22 ⟨7, 6894, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18535. -/
noncomputable def v18535 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6894 group7_6894_valid 23 ⟨7, 6894, 3, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18536. -/
noncomputable def v18536 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6894 group7_6894_valid 24 ⟨7, 6894, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18537. -/
noncomputable def v18537 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6894 group7_6894_valid 25 ⟨7, 6894, 5, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18538. -/
noncomputable def v18538 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6894 group7_6894_valid 26 ⟨7, 6894, 5, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18539. -/
noncomputable def v18539 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6894 group7_6894_valid 27 ⟨7, 6894, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18540. -/
noncomputable def v18540 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6894 group7_6894_valid 28 ⟨7, 6894, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18541. -/
noncomputable def v18541 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6894 group7_6894_valid 29 ⟨7, 6894, 5, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18542. -/
noncomputable def v18542 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6894 group7_6894_valid 30 ⟨7, 6894, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18543. -/
noncomputable def v18543 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6894 group7_6894_valid 31 ⟨7, 6894, 6, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18544. -/
noncomputable def v18544 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6894 group7_6894_valid 32 ⟨7, 6894, 6, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18545. -/
noncomputable def v18545 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6894 group7_6894_valid 33 ⟨7, 6894, 6, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18546. -/
noncomputable def v18546 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6894 group7_6894_valid 34 ⟨7, 6894, 6, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18547. -/
noncomputable def v18547 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6894 group7_6894_valid 35 ⟨7, 6894, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18548. -/
noncomputable def v18548 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6894 group7_6894_valid 36 ⟨7, 6894, 7, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18549. -/
noncomputable def v18549 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6894 group7_6894_valid 37 ⟨7, 6894, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18550. -/
noncomputable def v18550 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6894 group7_6894_valid 38 ⟨7, 6894, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18551. -/
noncomputable def v18551 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6894 group7_6894_valid 39 ⟨7, 6894, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18552. -/
noncomputable def v18552 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6894 group7_6894_valid 40 ⟨7, 6894, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18553. -/
noncomputable def v18553 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6894 group7_6894_valid 41 ⟨7, 6894, 9, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18554. -/
noncomputable def v18554 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6894 group7_6894_valid 42 ⟨7, 6894, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18555. -/
noncomputable def v18555 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6894 group7_6894_valid 43 ⟨7, 6894, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18556. -/
noncomputable def v18556 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6894 group7_6894_valid 44 ⟨7, 6894, 12, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 6895. -/
noncomputable def group7Mask6895 : List PatternKey := [⟨7, 6895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6895, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6895, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6895, 0,
    3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6895, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6895, 0, 6, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 6895, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6895, 0, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 6895, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6895, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 6895, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6895, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6895,
    1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6895, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6895, 1, 6, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 6895, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6895, 1, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 6895, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6895, 1, 12, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 6895, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6895, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6895, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6895, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6895, 2,
    7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6895, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6895, 2, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 6895, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6895, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 6895, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6895, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 6895, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6895, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6895,
    3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6895, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6895, 5, 5, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6895, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6895, 5, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 6895, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6895, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 6895, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6895, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6895, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6895, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6895, 6,
    11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6895, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6895, 7, 7, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 6895, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6895, 7, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 6895, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6895, 9, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 6895, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6895, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6895, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6895, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6895,
    12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_6895_valid : ∀ k ∈ group7Mask6895, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (6895 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 18557. -/
noncomputable def v18557 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6895 group7_6895_valid 0 ⟨7, 6895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18558. -/
noncomputable def v18558 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6895 group7_6895_valid 1 ⟨7, 6895, 0, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18559. -/
noncomputable def v18559 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6895 group7_6895_valid 2 ⟨7, 6895, 0, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18560. -/
noncomputable def v18560 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6895 group7_6895_valid 3 ⟨7, 6895, 0, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18561. -/
noncomputable def v18561 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6895 group7_6895_valid 4 ⟨7, 6895, 0, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18562. -/
noncomputable def v18562 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6895 group7_6895_valid 5 ⟨7, 6895, 0, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18563. -/
noncomputable def v18563 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6895 group7_6895_valid 6 ⟨7, 6895, 0, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18564. -/
noncomputable def v18564 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6895 group7_6895_valid 7 ⟨7, 6895, 0, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18565. -/
noncomputable def v18565 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6895 group7_6895_valid 8 ⟨7, 6895, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18566. -/
noncomputable def v18566 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6895 group7_6895_valid 9 ⟨7, 6895, 0, 12, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18567. -/
noncomputable def v18567 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6895 group7_6895_valid 10 ⟨7, 6895, 1, 1, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18568. -/
noncomputable def v18568 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6895 group7_6895_valid 11 ⟨7, 6895, 1, 2, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18569. -/
noncomputable def v18569 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6895 group7_6895_valid 12 ⟨7, 6895, 1, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18570. -/
noncomputable def v18570 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6895 group7_6895_valid 13 ⟨7, 6895, 1, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18571. -/
noncomputable def v18571 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6895 group7_6895_valid 14 ⟨7, 6895, 1, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18572. -/
noncomputable def v18572 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6895 group7_6895_valid 15 ⟨7, 6895, 1, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18573. -/
noncomputable def v18573 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6895 group7_6895_valid 16 ⟨7, 6895, 1, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18574. -/
noncomputable def v18574 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6895 group7_6895_valid 17 ⟨7, 6895, 1, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18575. -/
noncomputable def v18575 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6895 group7_6895_valid 18 ⟨7, 6895, 1, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18576. -/
noncomputable def v18576 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6895 group7_6895_valid 19 ⟨7, 6895, 2, 2, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18577. -/
noncomputable def v18577 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6895 group7_6895_valid 20 ⟨7, 6895, 2, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18578. -/
noncomputable def v18578 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6895 group7_6895_valid 21 ⟨7, 6895, 2, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18579. -/
noncomputable def v18579 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6895 group7_6895_valid 22 ⟨7, 6895, 2, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18580. -/
noncomputable def v18580 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6895 group7_6895_valid 23 ⟨7, 6895, 2, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18581. -/
noncomputable def v18581 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6895 group7_6895_valid 24 ⟨7, 6895, 2, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18582. -/
noncomputable def v18582 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6895 group7_6895_valid 25 ⟨7, 6895, 2, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18583. -/
noncomputable def v18583 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6895 group7_6895_valid 26 ⟨7, 6895, 2, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18584. -/
noncomputable def v18584 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6895 group7_6895_valid 27 ⟨7, 6895, 3, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18585. -/
noncomputable def v18585 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6895 group7_6895_valid 28 ⟨7, 6895, 3, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18586. -/
noncomputable def v18586 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6895 group7_6895_valid 29 ⟨7, 6895, 3, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18587. -/
noncomputable def v18587 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6895 group7_6895_valid 30 ⟨7, 6895, 3, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18588. -/
noncomputable def v18588 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6895 group7_6895_valid 31 ⟨7, 6895, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18589. -/
noncomputable def v18589 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6895 group7_6895_valid 32 ⟨7, 6895, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18590. -/
noncomputable def v18590 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6895 group7_6895_valid 33 ⟨7, 6895, 3, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18591. -/
noncomputable def v18591 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6895 group7_6895_valid 34 ⟨7, 6895, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18592. -/
noncomputable def v18592 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6895 group7_6895_valid 35 ⟨7, 6895, 5, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18593. -/
noncomputable def v18593 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6895 group7_6895_valid 36 ⟨7, 6895, 5, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18594. -/
noncomputable def v18594 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6895 group7_6895_valid 37 ⟨7, 6895, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18595. -/
noncomputable def v18595 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6895 group7_6895_valid 38 ⟨7, 6895, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18596. -/
noncomputable def v18596 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6895 group7_6895_valid 39 ⟨7, 6895, 5, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18597. -/
noncomputable def v18597 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6895 group7_6895_valid 40 ⟨7, 6895, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18598. -/
noncomputable def v18598 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6895 group7_6895_valid 41 ⟨7, 6895, 6, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18599. -/
noncomputable def v18599 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6895 group7_6895_valid 42 ⟨7, 6895, 6, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18600. -/
noncomputable def v18600 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6895 group7_6895_valid 43 ⟨7, 6895, 6, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18601. -/
noncomputable def v18601 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6895 group7_6895_valid 44 ⟨7, 6895, 6, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18602. -/
noncomputable def v18602 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6895 group7_6895_valid 45 ⟨7, 6895, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18603. -/
noncomputable def v18603 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6895 group7_6895_valid 46 ⟨7, 6895, 7, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18604. -/
noncomputable def v18604 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6895 group7_6895_valid 47 ⟨7, 6895, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18605. -/
noncomputable def v18605 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6895 group7_6895_valid 48 ⟨7, 6895, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18606. -/
noncomputable def v18606 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6895 group7_6895_valid 49 ⟨7, 6895, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18607. -/
noncomputable def v18607 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6895 group7_6895_valid 50 ⟨7, 6895, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18608. -/
noncomputable def v18608 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6895 group7_6895_valid 51 ⟨7, 6895, 9, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18609. -/
noncomputable def v18609 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6895 group7_6895_valid 52 ⟨7, 6895, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18610. -/
noncomputable def v18610 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6895 group7_6895_valid 53 ⟨7, 6895, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18611. -/
noncomputable def v18611 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6895 group7_6895_valid 54 ⟨7, 6895, 12, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 6904. -/
noncomputable def group7Mask6904 : List PatternKey := [⟨7, 6904, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6904, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6904, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6904, 3,
    6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6904, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6904, 3, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 6904, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6904, 3, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 6904, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6904, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 6904, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6904, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6904,
    6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6904, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6904, 6, 9, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 6904, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6904, 7, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 6904, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6904, 7, 12, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 6904, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6904, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_6904_valid : ∀ k ∈ group7Mask6904, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (6904 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 18612. -/
noncomputable def v18612 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6904 group7_6904_valid 0 ⟨7, 6904, 3, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18613. -/
noncomputable def v18613 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6904 group7_6904_valid 1 ⟨7, 6904, 3, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18614. -/
noncomputable def v18614 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6904 group7_6904_valid 2 ⟨7, 6904, 3, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18615. -/
noncomputable def v18615 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6904 group7_6904_valid 3 ⟨7, 6904, 3, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18616. -/
noncomputable def v18616 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6904 group7_6904_valid 4 ⟨7, 6904, 3, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18617. -/
noncomputable def v18617 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6904 group7_6904_valid 5 ⟨7, 6904, 3, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18618. -/
noncomputable def v18618 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6904 group7_6904_valid 6 ⟨7, 6904, 3, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18619. -/
noncomputable def v18619 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6904 group7_6904_valid 7 ⟨7, 6904, 3, 12, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18620. -/
noncomputable def v18620 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6904 group7_6904_valid 8 ⟨7, 6904, 5, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18621. -/
noncomputable def v18621 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6904 group7_6904_valid 9 ⟨7, 6904, 5, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18622. -/
noncomputable def v18622 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6904 group7_6904_valid 10 ⟨7, 6904, 5, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18623. -/
noncomputable def v18623 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6904 group7_6904_valid 11 ⟨7, 6904, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18624. -/
noncomputable def v18624 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6904 group7_6904_valid 12 ⟨7, 6904, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18625. -/
noncomputable def v18625 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6904 group7_6904_valid 13 ⟨7, 6904, 6, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18626. -/
noncomputable def v18626 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6904 group7_6904_valid 14 ⟨7, 6904, 6, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18627. -/
noncomputable def v18627 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6904 group7_6904_valid 15 ⟨7, 6904, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18628. -/
noncomputable def v18628 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6904 group7_6904_valid 16 ⟨7, 6904, 7, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18629. -/
noncomputable def v18629 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6904 group7_6904_valid 17 ⟨7, 6904, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18630. -/
noncomputable def v18630 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6904 group7_6904_valid 18 ⟨7, 6904, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18631. -/
noncomputable def v18631 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6904 group7_6904_valid 19 ⟨7, 6904, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18632. -/
noncomputable def v18632 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6904 group7_6904_valid 20 ⟨7, 6904, 9, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
end EN.Certificate.SharedKeys
