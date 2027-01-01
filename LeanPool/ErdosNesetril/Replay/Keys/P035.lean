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
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0007866
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0007930
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0007931

/-! Certify the serialized canonical keys of the patterns used in the replay. -/

@[expose] public section

namespace EN.Certificate.SharedKeys
/-- The canonical keys on 7 active vertices and adjacency mask 7805. -/
noncomputable def group7Mask7805 : List PatternKey := [⟨7, 7805, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7805, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7805, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7805, 0,
    6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7805, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7805, 0, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7805, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7805, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7805, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7805, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 7805, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7805, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7805,
    2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7805, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7805, 4, 5, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7805, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7805, 4, 9, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 7805, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7805, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 7805, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7805, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7805, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7805, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7805, 9,
    10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7805, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7805, 11, 11, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7805, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_7805_valid : ∀ k ∈ group7Mask7805, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (7805 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 19952. -/
noncomputable def v19952 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7805 group7_7805_valid 0 ⟨7, 7805, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19953. -/
noncomputable def v19953 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7805 group7_7805_valid 1 ⟨7, 7805, 0, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19954. -/
noncomputable def v19954 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7805 group7_7805_valid 2 ⟨7, 7805, 0, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19955. -/
noncomputable def v19955 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7805 group7_7805_valid 3 ⟨7, 7805, 0, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19956. -/
noncomputable def v19956 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7805 group7_7805_valid 4 ⟨7, 7805, 0, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19957. -/
noncomputable def v19957 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7805 group7_7805_valid 5 ⟨7, 7805, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19958. -/
noncomputable def v19958 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7805 group7_7805_valid 6 ⟨7, 7805, 2, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19959. -/
noncomputable def v19959 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7805 group7_7805_valid 7 ⟨7, 7805, 2, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19960. -/
noncomputable def v19960 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7805 group7_7805_valid 8 ⟨7, 7805, 2, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19961. -/
noncomputable def v19961 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7805 group7_7805_valid 9 ⟨7, 7805, 2, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19962. -/
noncomputable def v19962 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7805 group7_7805_valid 10 ⟨7, 7805, 2, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19963. -/
noncomputable def v19963 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7805 group7_7805_valid 11 ⟨7, 7805, 2, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19964. -/
noncomputable def v19964 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7805 group7_7805_valid 12 ⟨7, 7805, 2, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19965. -/
noncomputable def v19965 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7805 group7_7805_valid 13 ⟨7, 7805, 4, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19966. -/
noncomputable def v19966 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7805 group7_7805_valid 14 ⟨7, 7805, 4, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19967. -/
noncomputable def v19967 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7805 group7_7805_valid 15 ⟨7, 7805, 4, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19968. -/
noncomputable def v19968 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7805 group7_7805_valid 16 ⟨7, 7805, 4, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19969. -/
noncomputable def v19969 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7805 group7_7805_valid 17 ⟨7, 7805, 4, 10, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19970. -/
noncomputable def v19970 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7805 group7_7805_valid 18 ⟨7, 7805, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19971. -/
noncomputable def v19971 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7805 group7_7805_valid 19 ⟨7, 7805, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19972. -/
noncomputable def v19972 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7805 group7_7805_valid 20 ⟨7, 7805, 6, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19973. -/
noncomputable def v19973 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7805 group7_7805_valid 21 ⟨7, 7805, 6, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19974. -/
noncomputable def v19974 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7805 group7_7805_valid 22 ⟨7, 7805, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19975. -/
noncomputable def v19975 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7805 group7_7805_valid 23 ⟨7, 7805, 9, 10, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19976. -/
noncomputable def v19976 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7805 group7_7805_valid 24 ⟨7, 7805, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19977. -/
noncomputable def v19977 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7805 group7_7805_valid 25 ⟨7, 7805, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19978. -/
noncomputable def v19978 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7805 group7_7805_valid 26 ⟨7, 7805, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 7807. -/
noncomputable def group7Mask7807 : List PatternKey := [⟨7, 7807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7807, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7807, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7807, 0,
    4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7807, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7807, 0, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 7807, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7807, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 7807, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7807, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 7807, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7807, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7807,
    2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7807, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7807, 6, 6, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7807, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7807, 9, 9, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 7807, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7807, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩]
theorem group7_7807_valid : ∀ k ∈ group7Mask7807, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (7807 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 19979. -/
noncomputable def v19979 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7807 group7_7807_valid 0 ⟨7, 7807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19980. -/
noncomputable def v19980 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7807 group7_7807_valid 1 ⟨7, 7807, 0, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19981. -/
noncomputable def v19981 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7807 group7_7807_valid 2 ⟨7, 7807, 0, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19982. -/
noncomputable def v19982 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7807 group7_7807_valid 3 ⟨7, 7807, 0, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19983. -/
noncomputable def v19983 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7807 group7_7807_valid 4 ⟨7, 7807, 0, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19984. -/
noncomputable def v19984 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7807 group7_7807_valid 5 ⟨7, 7807, 0, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19985. -/
noncomputable def v19985 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7807 group7_7807_valid 6 ⟨7, 7807, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19986. -/
noncomputable def v19986 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7807 group7_7807_valid 7 ⟨7, 7807, 2, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19987. -/
noncomputable def v19987 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7807 group7_7807_valid 8 ⟨7, 7807, 2, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19988. -/
noncomputable def v19988 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7807 group7_7807_valid 9 ⟨7, 7807, 2, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19989. -/
noncomputable def v19989 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7807 group7_7807_valid 10 ⟨7, 7807, 2, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19990. -/
noncomputable def v19990 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7807 group7_7807_valid 11 ⟨7, 7807, 2, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19991. -/
noncomputable def v19991 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7807 group7_7807_valid 12 ⟨7, 7807, 2, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19992. -/
noncomputable def v19992 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7807 group7_7807_valid 13 ⟨7, 7807, 2, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19993. -/
noncomputable def v19993 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7807 group7_7807_valid 14 ⟨7, 7807, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19994. -/
noncomputable def v19994 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7807 group7_7807_valid 15 ⟨7, 7807, 6, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19995. -/
noncomputable def v19995 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7807 group7_7807_valid 16 ⟨7, 7807, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19996. -/
noncomputable def v19996 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7807 group7_7807_valid 17 ⟨7, 7807, 9, 10, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19997. -/
noncomputable def v19997 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7807 group7_7807_valid 18 ⟨7, 7807, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 7860. -/
noncomputable def group7Mask7860 : List PatternKey := [⟨7, 7860, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7860, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7860, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7860, 2,
    9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7860, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7860, 2, 12, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7860, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7860, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7860, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7860, 4, 10, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 7860, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7860, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7860, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7860, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7860,
    12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_7860_valid : ∀ k ∈ group7Mask7860, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (7860 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 19998. -/
noncomputable def v19998 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7860 group7_7860_valid 0 ⟨7, 7860, 2, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19999. -/
noncomputable def v19999 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7860 group7_7860_valid 1 ⟨7, 7860, 2, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20000. -/
noncomputable def v20000 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7860 group7_7860_valid 2 ⟨7, 7860, 2, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20001. -/
noncomputable def v20001 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7860 group7_7860_valid 3 ⟨7, 7860, 2, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20002. -/
noncomputable def v20002 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7860 group7_7860_valid 4 ⟨7, 7860, 2, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20003. -/
noncomputable def v20003 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7860 group7_7860_valid 5 ⟨7, 7860, 2, 12, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20004. -/
noncomputable def v20004 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7860 group7_7860_valid 6 ⟨7, 7860, 4, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20005. -/
noncomputable def v20005 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7860 group7_7860_valid 7 ⟨7, 7860, 4, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20006. -/
noncomputable def v20006 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7860 group7_7860_valid 8 ⟨7, 7860, 4, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20007. -/
noncomputable def v20007 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7860 group7_7860_valid 9 ⟨7, 7860, 4, 10, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20008. -/
noncomputable def v20008 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7860 group7_7860_valid 10 ⟨7, 7860, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20009. -/
noncomputable def v20009 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7860 group7_7860_valid 11 ⟨7, 7860, 4, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20010. -/
noncomputable def v20010 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7860 group7_7860_valid 12 ⟨7, 7860, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20011. -/
noncomputable def v20011 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7860 group7_7860_valid 13 ⟨7, 7860, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20012. -/
noncomputable def v20012 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7860 group7_7860_valid 14 ⟨7, 7860, 12, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 7861. -/
noncomputable def group7Mask7861 : List PatternKey := [⟨7, 7861, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7861, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7861, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7861, 0,
    11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7861, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7861, 2, 2, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7861, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7861, 2, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7861, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7861, 2, 11, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 7861, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7861, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7861, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7861, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7861, 4,
    10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7861, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7861, 4, 12, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7861, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7861, 11, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 7861, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_7861_valid : ∀ k ∈ group7Mask7861, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (7861 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 20013. -/
noncomputable def v20013 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7861 group7_7861_valid 0 ⟨7, 7861, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20014. -/
noncomputable def v20014 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7861 group7_7861_valid 1 ⟨7, 7861, 0, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20015. -/
noncomputable def v20015 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7861 group7_7861_valid 2 ⟨7, 7861, 0, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20016. -/
noncomputable def v20016 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7861 group7_7861_valid 3 ⟨7, 7861, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20017. -/
noncomputable def v20017 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7861 group7_7861_valid 4 ⟨7, 7861, 0, 12, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20018. -/
noncomputable def v20018 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7861 group7_7861_valid 5 ⟨7, 7861, 2, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20019. -/
noncomputable def v20019 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7861 group7_7861_valid 6 ⟨7, 7861, 2, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20020. -/
noncomputable def v20020 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7861 group7_7861_valid 7 ⟨7, 7861, 2, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20021. -/
noncomputable def v20021 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7861 group7_7861_valid 8 ⟨7, 7861, 2, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20022. -/
noncomputable def v20022 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7861 group7_7861_valid 9 ⟨7, 7861, 2, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20023. -/
noncomputable def v20023 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7861 group7_7861_valid 10 ⟨7, 7861, 2, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20024. -/
noncomputable def v20024 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7861 group7_7861_valid 11 ⟨7, 7861, 4, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20025. -/
noncomputable def v20025 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7861 group7_7861_valid 12 ⟨7, 7861, 4, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20026. -/
noncomputable def v20026 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7861 group7_7861_valid 13 ⟨7, 7861, 4, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20027. -/
noncomputable def v20027 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7861 group7_7861_valid 14 ⟨7, 7861, 4, 10, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20028. -/
noncomputable def v20028 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7861 group7_7861_valid 15 ⟨7, 7861, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20029. -/
noncomputable def v20029 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7861 group7_7861_valid 16 ⟨7, 7861, 4, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20030. -/
noncomputable def v20030 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7861 group7_7861_valid 17 ⟨7, 7861, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20031. -/
noncomputable def v20031 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7861 group7_7861_valid 18 ⟨7, 7861, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20032. -/
noncomputable def v20032 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7861 group7_7861_valid 19 ⟨7, 7861, 12, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 7862. -/
noncomputable def group7Mask7862 : List PatternKey := [⟨7, 7862, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7862, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7862, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7862, 1,
    7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7862, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7862, 1, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7862, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7862, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7862, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7862, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 7862, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7862, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7862,
    2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7862, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7862, 4, 5, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7862, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7862, 4, 9, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 7862, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7862, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 7862, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7862, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7862, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7862, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7862, 7,
    12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7862, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7862, 9, 10, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7862, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7862, 9, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7862, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7862, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 7862, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_7862_valid : ∀ k ∈ group7Mask7862, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (7862 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 20033. -/
noncomputable def v20033 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7862 group7_7862_valid 0 ⟨7, 7862, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20034. -/
noncomputable def v20034 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7862 group7_7862_valid 1 ⟨7, 7862, 1, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20035. -/
noncomputable def v20035 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7862 group7_7862_valid 2 ⟨7, 7862, 1, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20036. -/
noncomputable def v20036 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7862 group7_7862_valid 3 ⟨7, 7862, 1, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20037. -/
noncomputable def v20037 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7862 group7_7862_valid 4 ⟨7, 7862, 1, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20038. -/
noncomputable def v20038 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7862 group7_7862_valid 5 ⟨7, 7862, 1, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20039. -/
noncomputable def v20039 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7862 group7_7862_valid 6 ⟨7, 7862, 1, 12, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20040. -/
noncomputable def v20040 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7862 group7_7862_valid 7 ⟨7, 7862, 2, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20041. -/
noncomputable def v20041 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7862 group7_7862_valid 8 ⟨7, 7862, 2, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20042. -/
noncomputable def v20042 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7862 group7_7862_valid 9 ⟨7, 7862, 2, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20043. -/
noncomputable def v20043 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7862 group7_7862_valid 10 ⟨7, 7862, 2, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20044. -/
noncomputable def v20044 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7862 group7_7862_valid 11 ⟨7, 7862, 2, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20045. -/
noncomputable def v20045 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7862 group7_7862_valid 12 ⟨7, 7862, 2, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20046. -/
noncomputable def v20046 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7862 group7_7862_valid 13 ⟨7, 7862, 4, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20047. -/
noncomputable def v20047 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7862 group7_7862_valid 14 ⟨7, 7862, 4, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20048. -/
noncomputable def v20048 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7862 group7_7862_valid 15 ⟨7, 7862, 4, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20049. -/
noncomputable def v20049 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7862 group7_7862_valid 16 ⟨7, 7862, 4, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20050. -/
noncomputable def v20050 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7862 group7_7862_valid 17 ⟨7, 7862, 4, 10, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20051. -/
noncomputable def v20051 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7862 group7_7862_valid 18 ⟨7, 7862, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20052. -/
noncomputable def v20052 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7862 group7_7862_valid 19 ⟨7, 7862, 4, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20053. -/
noncomputable def v20053 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7862 group7_7862_valid 20 ⟨7, 7862, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20054. -/
noncomputable def v20054 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7862 group7_7862_valid 21 ⟨7, 7862, 7, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20055. -/
noncomputable def v20055 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7862 group7_7862_valid 22 ⟨7, 7862, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20056. -/
noncomputable def v20056 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7862 group7_7862_valid 23 ⟨7, 7862, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20057. -/
noncomputable def v20057 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7862 group7_7862_valid 24 ⟨7, 7862, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20058. -/
noncomputable def v20058 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7862 group7_7862_valid 25 ⟨7, 7862, 9, 10, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20059. -/
noncomputable def v20059 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7862 group7_7862_valid 26 ⟨7, 7862, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20060. -/
noncomputable def v20060 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7862 group7_7862_valid 27 ⟨7, 7862, 9, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20061. -/
noncomputable def v20061 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7862 group7_7862_valid 28 ⟨7, 7862, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20062. -/
noncomputable def v20062 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7862 group7_7862_valid 29 ⟨7, 7862, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20063. -/
noncomputable def v20063 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7862 group7_7862_valid 30 ⟨7, 7862, 12, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 7863. -/
noncomputable def group7Mask7863 : List PatternKey := [⟨7, 7863, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7863, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7863, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7863, 0,
    4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7863, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7863, 0, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 7863, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7863, 0, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 7863, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7863, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 7863, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7863, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7863,
    1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7863, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7863, 1, 12, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7863, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7863, 2, 4, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 7863, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7863, 2, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 7863, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7863, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7863, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7863, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7863, 4,
    7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7863, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7863, 4, 10, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7863, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7863, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7863, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7863, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 7863, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7863, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7863, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7863, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7863, 9,
    11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7863, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7863, 11, 11, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7863, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7863, 12, 12, #[0, 0,
    0, 0, 0, 0, 0]⟩]
theorem group7_7863_valid : ∀ k ∈ group7Mask7863, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (7863 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 20064. -/
noncomputable def v20064 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7863 group7_7863_valid 0 ⟨7, 7863, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20065. -/
noncomputable def v20065 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7863 group7_7863_valid 1 ⟨7, 7863, 0, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20066. -/
noncomputable def v20066 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7863 group7_7863_valid 2 ⟨7, 7863, 0, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20067. -/
noncomputable def v20067 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7863 group7_7863_valid 3 ⟨7, 7863, 0, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20068. -/
noncomputable def v20068 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7863 group7_7863_valid 4 ⟨7, 7863, 0, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20069. -/
noncomputable def v20069 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7863 group7_7863_valid 5 ⟨7, 7863, 0, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20070. -/
noncomputable def v20070 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7863 group7_7863_valid 6 ⟨7, 7863, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20071. -/
noncomputable def v20071 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7863 group7_7863_valid 7 ⟨7, 7863, 0, 12, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20072. -/
noncomputable def v20072 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7863 group7_7863_valid 8 ⟨7, 7863, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20073. -/
noncomputable def v20073 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7863 group7_7863_valid 9 ⟨7, 7863, 1, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20074. -/
noncomputable def v20074 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7863 group7_7863_valid 10 ⟨7, 7863, 1, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20075. -/
noncomputable def v20075 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7863 group7_7863_valid 11 ⟨7, 7863, 1, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20076. -/
noncomputable def v20076 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7863 group7_7863_valid 12 ⟨7, 7863, 1, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20077. -/
noncomputable def v20077 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7863 group7_7863_valid 13 ⟨7, 7863, 1, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20078. -/
noncomputable def v20078 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7863 group7_7863_valid 14 ⟨7, 7863, 1, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20079. -/
noncomputable def v20079 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7863 group7_7863_valid 15 ⟨7, 7863, 2, 2, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20080. -/
noncomputable def v20080 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7863 group7_7863_valid 16 ⟨7, 7863, 2, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20081. -/
noncomputable def v20081 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7863 group7_7863_valid 17 ⟨7, 7863, 2, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20082. -/
noncomputable def v20082 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7863 group7_7863_valid 18 ⟨7, 7863, 2, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20083. -/
noncomputable def v20083 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7863 group7_7863_valid 19 ⟨7, 7863, 2, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20084. -/
noncomputable def v20084 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7863 group7_7863_valid 20 ⟨7, 7863, 2, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20085. -/
noncomputable def v20085 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7863 group7_7863_valid 21 ⟨7, 7863, 4, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20086. -/
noncomputable def v20086 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7863 group7_7863_valid 22 ⟨7, 7863, 4, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20087. -/
noncomputable def v20087 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7863 group7_7863_valid 23 ⟨7, 7863, 4, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20088. -/
noncomputable def v20088 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7863 group7_7863_valid 24 ⟨7, 7863, 4, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20089. -/
noncomputable def v20089 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7863 group7_7863_valid 25 ⟨7, 7863, 4, 10, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20090. -/
noncomputable def v20090 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7863 group7_7863_valid 26 ⟨7, 7863, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20091. -/
noncomputable def v20091 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7863 group7_7863_valid 27 ⟨7, 7863, 4, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20092. -/
noncomputable def v20092 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7863 group7_7863_valid 28 ⟨7, 7863, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20093. -/
noncomputable def v20093 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7863 group7_7863_valid 29 ⟨7, 7863, 7, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20094. -/
noncomputable def v20094 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7863 group7_7863_valid 30 ⟨7, 7863, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20095. -/
noncomputable def v20095 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7863 group7_7863_valid 31 ⟨7, 7863, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20096. -/
noncomputable def v20096 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7863 group7_7863_valid 32 ⟨7, 7863, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20097. -/
noncomputable def v20097 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7863 group7_7863_valid 33 ⟨7, 7863, 9, 10, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20098. -/
noncomputable def v20098 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7863 group7_7863_valid 34 ⟨7, 7863, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20099. -/
noncomputable def v20099 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7863 group7_7863_valid 35 ⟨7, 7863, 9, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20100. -/
noncomputable def v20100 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7863 group7_7863_valid 36 ⟨7, 7863, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20101. -/
noncomputable def v20101 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7863 group7_7863_valid 37 ⟨7, 7863, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20102. -/
noncomputable def v20102 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7863 group7_7863_valid 38 ⟨7, 7863, 12, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 7864. -/
noncomputable def group7Mask7864 : List PatternKey := [⟨7, 7864, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7864, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7864, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7864, 3,
    9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7864, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7864, 3, 12, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7864, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7864, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7864, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7864, 4, 10, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 7864, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7864, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7864, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7864, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_7864_valid : ∀ k ∈ group7Mask7864, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (7864 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 20103. -/
noncomputable def v20103 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7864 group7_7864_valid 0 ⟨7, 7864, 3, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20104. -/
noncomputable def v20104 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7864 group7_7864_valid 1 ⟨7, 7864, 3, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20105. -/
noncomputable def v20105 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7864 group7_7864_valid 2 ⟨7, 7864, 3, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20106. -/
noncomputable def v20106 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7864 group7_7864_valid 3 ⟨7, 7864, 3, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20107. -/
noncomputable def v20107 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7864 group7_7864_valid 4 ⟨7, 7864, 3, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20108. -/
noncomputable def v20108 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7864 group7_7864_valid 5 ⟨7, 7864, 3, 12, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20109. -/
noncomputable def v20109 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7864 group7_7864_valid 6 ⟨7, 7864, 4, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20110. -/
noncomputable def v20110 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7864 group7_7864_valid 7 ⟨7, 7864, 4, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20111. -/
noncomputable def v20111 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7864 group7_7864_valid 8 ⟨7, 7864, 4, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20112. -/
noncomputable def v20112 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7864 group7_7864_valid 9 ⟨7, 7864, 4, 10, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20113. -/
noncomputable def v20113 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7864 group7_7864_valid 10 ⟨7, 7864, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20114. -/
noncomputable def v20114 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7864 group7_7864_valid 11 ⟨7, 7864, 4, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20115. -/
noncomputable def v20115 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7864 group7_7864_valid 12 ⟨7, 7864, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20116. -/
noncomputable def v20116 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7864 group7_7864_valid 13 ⟨7, 7864, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 7865. -/
noncomputable def group7Mask7865 : List PatternKey := [⟨7, 7865, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7865, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7865, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7865, 0,
    11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7865, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7865, 3, 4, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7865, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7865, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7865, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7865, 3, 12, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 7865, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7865, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7865, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7865, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7865, 4,
    11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7865, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7865, 11, 11, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7865, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_7865_valid : ∀ k ∈ group7Mask7865, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (7865 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 20117. -/
noncomputable def v20117 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7865 group7_7865_valid 0 ⟨7, 7865, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20118. -/
noncomputable def v20118 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7865 group7_7865_valid 1 ⟨7, 7865, 0, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20119. -/
noncomputable def v20119 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7865 group7_7865_valid 2 ⟨7, 7865, 0, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20120. -/
noncomputable def v20120 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7865 group7_7865_valid 3 ⟨7, 7865, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20121. -/
noncomputable def v20121 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7865 group7_7865_valid 4 ⟨7, 7865, 3, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20122. -/
noncomputable def v20122 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7865 group7_7865_valid 5 ⟨7, 7865, 3, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20123. -/
noncomputable def v20123 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7865 group7_7865_valid 6 ⟨7, 7865, 3, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20124. -/
noncomputable def v20124 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7865 group7_7865_valid 7 ⟨7, 7865, 3, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20125. -/
noncomputable def v20125 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7865 group7_7865_valid 8 ⟨7, 7865, 3, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20126. -/
noncomputable def v20126 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7865 group7_7865_valid 9 ⟨7, 7865, 3, 12, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20127. -/
noncomputable def v20127 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7865 group7_7865_valid 10 ⟨7, 7865, 4, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20128. -/
noncomputable def v20128 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7865 group7_7865_valid 11 ⟨7, 7865, 4, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20129. -/
noncomputable def v20129 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7865 group7_7865_valid 12 ⟨7, 7865, 4, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20130. -/
noncomputable def v20130 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7865 group7_7865_valid 13 ⟨7, 7865, 4, 10, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20131. -/
noncomputable def v20131 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7865 group7_7865_valid 14 ⟨7, 7865, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20132. -/
noncomputable def v20132 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7865 group7_7865_valid 15 ⟨7, 7865, 4, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20133. -/
noncomputable def v20133 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7865 group7_7865_valid 16 ⟨7, 7865, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20134. -/
noncomputable def v20134 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7865 group7_7865_valid 17 ⟨7, 7865, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20135. -/
noncomputable def v20135 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866
    EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866_valid 0 ⟨7, 7866, 1, 1, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20136. -/
noncomputable def v20136 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866
    EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866_valid 1 ⟨7, 7866, 1, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20137. -/
noncomputable def v20137 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866
    EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866_valid 2 ⟨7, 7866, 1, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20138. -/
noncomputable def v20138 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866
    EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866_valid 3 ⟨7, 7866, 1, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20139. -/
noncomputable def v20139 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866
    EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866_valid 4 ⟨7, 7866, 1, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20140. -/
noncomputable def v20140 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866
    EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866_valid 5 ⟨7, 7866, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20141. -/
noncomputable def v20141 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866
    EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866_valid 6 ⟨7, 7866, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20142. -/
noncomputable def v20142 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866
    EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866_valid 7 ⟨7, 7866, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20143. -/
noncomputable def v20143 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866
    EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866_valid 8 ⟨7, 7866, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20144. -/
noncomputable def v20144 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866
    EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866_valid 9 ⟨7, 7866, 3, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20145. -/
noncomputable def v20145 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866
    EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866_valid 10 ⟨7, 7866, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20146. -/
noncomputable def v20146 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866
    EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866_valid 11 ⟨7, 7866, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20147. -/
noncomputable def v20147 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866
    EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866_valid 12 ⟨7, 7866, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20148. -/
noncomputable def v20148 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866
    EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866_valid 13 ⟨7, 7866, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20149. -/
noncomputable def v20149 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866
    EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866_valid 14 ⟨7, 7866, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20150. -/
noncomputable def v20150 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866
    EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866_valid 15 ⟨7, 7866, 4, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20151. -/
noncomputable def v20151 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866
    EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866_valid 16 ⟨7, 7866, 4, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20152. -/
noncomputable def v20152 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866
    EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866_valid 17 ⟨7, 7866, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20153. -/
noncomputable def v20153 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866
    EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866_valid 18 ⟨7, 7866, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20154. -/
noncomputable def v20154 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866
    EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866_valid 19 ⟨7, 7866, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20155. -/
noncomputable def v20155 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866
    EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866_valid 20 ⟨7, 7866, 7, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20156. -/
noncomputable def v20156 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866
    EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866_valid 21 ⟨7, 7866, 7, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20157. -/
noncomputable def v20157 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866
    EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866_valid 22 ⟨7, 7866, 7, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20158. -/
noncomputable def v20158 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866
    EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866_valid 23 ⟨7, 7866, 7, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20159. -/
noncomputable def v20159 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866
    EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866_valid 24 ⟨7, 7866, 9, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20160. -/
noncomputable def v20160 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866
    EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866_valid 25 ⟨7, 7866, 9, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20161. -/
noncomputable def v20161 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866
    EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866_valid 26 ⟨7, 7866, 9, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20162. -/
noncomputable def v20162 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866
    EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866_valid 27 ⟨7, 7866, 9, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20163. -/
noncomputable def v20163 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866
    EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866_valid 28 ⟨7, 7866, 11, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20164. -/
noncomputable def v20164 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866
    EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866_valid 29 ⟨7, 7866, 11, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20165. -/
noncomputable def v20165 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866
    EN.Certificate.ReplayTargetKeys.Mask0007866.keys7866_valid 30 ⟨7, 7866, 12, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 7867. -/
noncomputable def group7Mask7867 : List PatternKey := [⟨7, 7867, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7867, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7867, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7867, 0,
    4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7867, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7867, 0, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 7867, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7867, 0, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 7867, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7867, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 7867, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7867, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7867,
    1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7867, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7867, 1, 12, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7867, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7867, 3, 4, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 7867, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7867, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 7867, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7867, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7867, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7867, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7867, 4,
    7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7867, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7867, 4, 10, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7867, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7867, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7867, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7867, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 7867, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7867, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7867, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7867, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7867, 9,
    11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7867, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7867, 11, 11, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7867, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7867, 12, 12, #[0, 0,
    0, 0, 0, 0, 0]⟩]
theorem group7_7867_valid : ∀ k ∈ group7Mask7867, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (7867 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 20166. -/
noncomputable def v20166 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7867 group7_7867_valid 0 ⟨7, 7867, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20167. -/
noncomputable def v20167 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7867 group7_7867_valid 1 ⟨7, 7867, 0, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20168. -/
noncomputable def v20168 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7867 group7_7867_valid 2 ⟨7, 7867, 0, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20169. -/
noncomputable def v20169 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7867 group7_7867_valid 3 ⟨7, 7867, 0, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20170. -/
noncomputable def v20170 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7867 group7_7867_valid 4 ⟨7, 7867, 0, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20171. -/
noncomputable def v20171 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7867 group7_7867_valid 5 ⟨7, 7867, 0, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20172. -/
noncomputable def v20172 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7867 group7_7867_valid 6 ⟨7, 7867, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20173. -/
noncomputable def v20173 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7867 group7_7867_valid 7 ⟨7, 7867, 0, 12, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20174. -/
noncomputable def v20174 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7867 group7_7867_valid 8 ⟨7, 7867, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20175. -/
noncomputable def v20175 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7867 group7_7867_valid 9 ⟨7, 7867, 1, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20176. -/
noncomputable def v20176 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7867 group7_7867_valid 10 ⟨7, 7867, 1, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20177. -/
noncomputable def v20177 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7867 group7_7867_valid 11 ⟨7, 7867, 1, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20178. -/
noncomputable def v20178 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7867 group7_7867_valid 12 ⟨7, 7867, 1, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20179. -/
noncomputable def v20179 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7867 group7_7867_valid 13 ⟨7, 7867, 1, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20180. -/
noncomputable def v20180 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7867 group7_7867_valid 14 ⟨7, 7867, 1, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20181. -/
noncomputable def v20181 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7867 group7_7867_valid 15 ⟨7, 7867, 3, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20182. -/
noncomputable def v20182 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7867 group7_7867_valid 16 ⟨7, 7867, 3, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20183. -/
noncomputable def v20183 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7867 group7_7867_valid 17 ⟨7, 7867, 3, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20184. -/
noncomputable def v20184 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7867 group7_7867_valid 18 ⟨7, 7867, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20185. -/
noncomputable def v20185 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7867 group7_7867_valid 19 ⟨7, 7867, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20186. -/
noncomputable def v20186 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7867 group7_7867_valid 20 ⟨7, 7867, 3, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20187. -/
noncomputable def v20187 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7867 group7_7867_valid 21 ⟨7, 7867, 4, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20188. -/
noncomputable def v20188 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7867 group7_7867_valid 22 ⟨7, 7867, 4, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20189. -/
noncomputable def v20189 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7867 group7_7867_valid 23 ⟨7, 7867, 4, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20190. -/
noncomputable def v20190 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7867 group7_7867_valid 24 ⟨7, 7867, 4, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20191. -/
noncomputable def v20191 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7867 group7_7867_valid 25 ⟨7, 7867, 4, 10, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20192. -/
noncomputable def v20192 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7867 group7_7867_valid 26 ⟨7, 7867, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20193. -/
noncomputable def v20193 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7867 group7_7867_valid 27 ⟨7, 7867, 4, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20194. -/
noncomputable def v20194 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7867 group7_7867_valid 28 ⟨7, 7867, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20195. -/
noncomputable def v20195 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7867 group7_7867_valid 29 ⟨7, 7867, 7, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20196. -/
noncomputable def v20196 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7867 group7_7867_valid 30 ⟨7, 7867, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20197. -/
noncomputable def v20197 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7867 group7_7867_valid 31 ⟨7, 7867, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20198. -/
noncomputable def v20198 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7867 group7_7867_valid 32 ⟨7, 7867, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20199. -/
noncomputable def v20199 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7867 group7_7867_valid 33 ⟨7, 7867, 9, 10, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20200. -/
noncomputable def v20200 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7867 group7_7867_valid 34 ⟨7, 7867, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20201. -/
noncomputable def v20201 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7867 group7_7867_valid 35 ⟨7, 7867, 9, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20202. -/
noncomputable def v20202 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7867 group7_7867_valid 36 ⟨7, 7867, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20203. -/
noncomputable def v20203 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7867 group7_7867_valid 37 ⟨7, 7867, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20204. -/
noncomputable def v20204 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7867 group7_7867_valid 38 ⟨7, 7867, 12, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 7868. -/
noncomputable def group7Mask7868 : List PatternKey := [⟨7, 7868, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7868, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7868, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7868, 2,
    7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7868, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7868, 2, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7868, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7868, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7868, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7868, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 7868, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7868, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7868,
    3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7868, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7868, 4, 5, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7868, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7868, 4, 9, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 7868, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7868, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 7868, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7868, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7868, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7868, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7868, 7,
    12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7868, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7868, 9, 10, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7868, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7868, 9, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7868, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7868, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 7868, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_7868_valid : ∀ k ∈ group7Mask7868, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (7868 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 20205. -/
noncomputable def v20205 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7868 group7_7868_valid 0 ⟨7, 7868, 2, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20206. -/
noncomputable def v20206 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7868 group7_7868_valid 1 ⟨7, 7868, 2, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20207. -/
noncomputable def v20207 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7868 group7_7868_valid 2 ⟨7, 7868, 2, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20208. -/
noncomputable def v20208 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7868 group7_7868_valid 3 ⟨7, 7868, 2, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20209. -/
noncomputable def v20209 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7868 group7_7868_valid 4 ⟨7, 7868, 2, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20210. -/
noncomputable def v20210 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7868 group7_7868_valid 5 ⟨7, 7868, 2, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20211. -/
noncomputable def v20211 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7868 group7_7868_valid 6 ⟨7, 7868, 2, 12, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20212. -/
noncomputable def v20212 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7868 group7_7868_valid 7 ⟨7, 7868, 3, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20213. -/
noncomputable def v20213 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7868 group7_7868_valid 8 ⟨7, 7868, 3, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20214. -/
noncomputable def v20214 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7868 group7_7868_valid 9 ⟨7, 7868, 3, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20215. -/
noncomputable def v20215 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7868 group7_7868_valid 10 ⟨7, 7868, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20216. -/
noncomputable def v20216 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7868 group7_7868_valid 11 ⟨7, 7868, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20217. -/
noncomputable def v20217 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7868 group7_7868_valid 12 ⟨7, 7868, 3, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20218. -/
noncomputable def v20218 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7868 group7_7868_valid 13 ⟨7, 7868, 4, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20219. -/
noncomputable def v20219 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7868 group7_7868_valid 14 ⟨7, 7868, 4, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20220. -/
noncomputable def v20220 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7868 group7_7868_valid 15 ⟨7, 7868, 4, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20221. -/
noncomputable def v20221 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7868 group7_7868_valid 16 ⟨7, 7868, 4, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20222. -/
noncomputable def v20222 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7868 group7_7868_valid 17 ⟨7, 7868, 4, 10, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20223. -/
noncomputable def v20223 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7868 group7_7868_valid 18 ⟨7, 7868, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20224. -/
noncomputable def v20224 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7868 group7_7868_valid 19 ⟨7, 7868, 4, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20225. -/
noncomputable def v20225 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7868 group7_7868_valid 20 ⟨7, 7868, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20226. -/
noncomputable def v20226 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7868 group7_7868_valid 21 ⟨7, 7868, 7, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20227. -/
noncomputable def v20227 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7868 group7_7868_valid 22 ⟨7, 7868, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20228. -/
noncomputable def v20228 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7868 group7_7868_valid 23 ⟨7, 7868, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20229. -/
noncomputable def v20229 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7868 group7_7868_valid 24 ⟨7, 7868, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20230. -/
noncomputable def v20230 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7868 group7_7868_valid 25 ⟨7, 7868, 9, 10, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20231. -/
noncomputable def v20231 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7868 group7_7868_valid 26 ⟨7, 7868, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20232. -/
noncomputable def v20232 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7868 group7_7868_valid 27 ⟨7, 7868, 9, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20233. -/
noncomputable def v20233 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7868 group7_7868_valid 28 ⟨7, 7868, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20234. -/
noncomputable def v20234 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7868 group7_7868_valid 29 ⟨7, 7868, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20235. -/
noncomputable def v20235 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7868 group7_7868_valid 30 ⟨7, 7868, 12, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 7869. -/
noncomputable def group7Mask7869 : List PatternKey := [⟨7, 7869, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7869, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7869, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7869, 0,
    4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7869, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7869, 0, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 7869, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7869, 0, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 7869, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7869, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 7869, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7869, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7869,
    2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7869, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7869, 2, 12, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7869, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7869, 3, 4, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 7869, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7869, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 7869, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7869, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7869, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7869, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7869, 4,
    7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7869, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7869, 4, 10, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7869, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7869, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7869, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7869, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 7869, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7869, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7869, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7869, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7869, 9,
    11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7869, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7869, 11, 11, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7869, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7869, 12, 12, #[0, 0,
    0, 0, 0, 0, 0]⟩]
theorem group7_7869_valid : ∀ k ∈ group7Mask7869, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (7869 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 20236. -/
noncomputable def v20236 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7869 group7_7869_valid 0 ⟨7, 7869, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20237. -/
noncomputable def v20237 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7869 group7_7869_valid 1 ⟨7, 7869, 0, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20238. -/
noncomputable def v20238 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7869 group7_7869_valid 2 ⟨7, 7869, 0, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20239. -/
noncomputable def v20239 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7869 group7_7869_valid 3 ⟨7, 7869, 0, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20240. -/
noncomputable def v20240 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7869 group7_7869_valid 4 ⟨7, 7869, 0, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20241. -/
noncomputable def v20241 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7869 group7_7869_valid 5 ⟨7, 7869, 0, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20242. -/
noncomputable def v20242 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7869 group7_7869_valid 6 ⟨7, 7869, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20243. -/
noncomputable def v20243 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7869 group7_7869_valid 7 ⟨7, 7869, 0, 12, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20244. -/
noncomputable def v20244 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7869 group7_7869_valid 8 ⟨7, 7869, 2, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20245. -/
noncomputable def v20245 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7869 group7_7869_valid 9 ⟨7, 7869, 2, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20246. -/
noncomputable def v20246 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7869 group7_7869_valid 10 ⟨7, 7869, 2, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20247. -/
noncomputable def v20247 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7869 group7_7869_valid 11 ⟨7, 7869, 2, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20248. -/
noncomputable def v20248 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7869 group7_7869_valid 12 ⟨7, 7869, 2, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20249. -/
noncomputable def v20249 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7869 group7_7869_valid 13 ⟨7, 7869, 2, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20250. -/
noncomputable def v20250 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7869 group7_7869_valid 14 ⟨7, 7869, 2, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20251. -/
noncomputable def v20251 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7869 group7_7869_valid 15 ⟨7, 7869, 3, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20252. -/
noncomputable def v20252 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7869 group7_7869_valid 16 ⟨7, 7869, 3, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20253. -/
noncomputable def v20253 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7869 group7_7869_valid 17 ⟨7, 7869, 3, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20254. -/
noncomputable def v20254 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7869 group7_7869_valid 18 ⟨7, 7869, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20255. -/
noncomputable def v20255 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7869 group7_7869_valid 19 ⟨7, 7869, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20256. -/
noncomputable def v20256 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7869 group7_7869_valid 20 ⟨7, 7869, 3, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20257. -/
noncomputable def v20257 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7869 group7_7869_valid 21 ⟨7, 7869, 4, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20258. -/
noncomputable def v20258 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7869 group7_7869_valid 22 ⟨7, 7869, 4, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20259. -/
noncomputable def v20259 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7869 group7_7869_valid 23 ⟨7, 7869, 4, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20260. -/
noncomputable def v20260 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7869 group7_7869_valid 24 ⟨7, 7869, 4, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20261. -/
noncomputable def v20261 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7869 group7_7869_valid 25 ⟨7, 7869, 4, 10, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20262. -/
noncomputable def v20262 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7869 group7_7869_valid 26 ⟨7, 7869, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20263. -/
noncomputable def v20263 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7869 group7_7869_valid 27 ⟨7, 7869, 4, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20264. -/
noncomputable def v20264 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7869 group7_7869_valid 28 ⟨7, 7869, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20265. -/
noncomputable def v20265 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7869 group7_7869_valid 29 ⟨7, 7869, 7, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20266. -/
noncomputable def v20266 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7869 group7_7869_valid 30 ⟨7, 7869, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20267. -/
noncomputable def v20267 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7869 group7_7869_valid 31 ⟨7, 7869, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20268. -/
noncomputable def v20268 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7869 group7_7869_valid 32 ⟨7, 7869, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20269. -/
noncomputable def v20269 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7869 group7_7869_valid 33 ⟨7, 7869, 9, 10, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20270. -/
noncomputable def v20270 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7869 group7_7869_valid 34 ⟨7, 7869, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20271. -/
noncomputable def v20271 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7869 group7_7869_valid 35 ⟨7, 7869, 9, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20272. -/
noncomputable def v20272 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7869 group7_7869_valid 36 ⟨7, 7869, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20273. -/
noncomputable def v20273 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7869 group7_7869_valid 37 ⟨7, 7869, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20274. -/
noncomputable def v20274 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7869 group7_7869_valid 38 ⟨7, 7869, 12, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 7870. -/
noncomputable def group7Mask7870 : List PatternKey := [⟨7, 7870, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7870, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7870, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7870, 1,
    4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7870, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7870, 1, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 7870, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7870, 1, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 7870, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7870, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 7870, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7870, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7870,
    2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7870, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7870, 2, 12, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7870, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7870, 3, 4, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 7870, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7870, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 7870, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7870, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7870, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7870, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7870, 4,
    7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7870, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7870, 4, 10, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7870, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7870, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7870, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7870, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 7870, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7870, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7870, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7870, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7870, 9,
    11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7870, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7870, 11, 11, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7870, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7870, 12, 12, #[0, 0,
    0, 0, 0, 0, 0]⟩]
theorem group7_7870_valid : ∀ k ∈ group7Mask7870, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (7870 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 20275. -/
noncomputable def v20275 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7870 group7_7870_valid 0 ⟨7, 7870, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20276. -/
noncomputable def v20276 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7870 group7_7870_valid 1 ⟨7, 7870, 1, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20277. -/
noncomputable def v20277 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7870 group7_7870_valid 2 ⟨7, 7870, 1, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20278. -/
noncomputable def v20278 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7870 group7_7870_valid 3 ⟨7, 7870, 1, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20279. -/
noncomputable def v20279 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7870 group7_7870_valid 4 ⟨7, 7870, 1, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20280. -/
noncomputable def v20280 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7870 group7_7870_valid 5 ⟨7, 7870, 1, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20281. -/
noncomputable def v20281 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7870 group7_7870_valid 6 ⟨7, 7870, 1, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20282. -/
noncomputable def v20282 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7870 group7_7870_valid 7 ⟨7, 7870, 1, 12, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20283. -/
noncomputable def v20283 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7870 group7_7870_valid 8 ⟨7, 7870, 2, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20284. -/
noncomputable def v20284 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7870 group7_7870_valid 9 ⟨7, 7870, 2, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20285. -/
noncomputable def v20285 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7870 group7_7870_valid 10 ⟨7, 7870, 2, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20286. -/
noncomputable def v20286 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7870 group7_7870_valid 11 ⟨7, 7870, 2, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20287. -/
noncomputable def v20287 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7870 group7_7870_valid 12 ⟨7, 7870, 2, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20288. -/
noncomputable def v20288 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7870 group7_7870_valid 13 ⟨7, 7870, 2, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20289. -/
noncomputable def v20289 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7870 group7_7870_valid 14 ⟨7, 7870, 2, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20290. -/
noncomputable def v20290 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7870 group7_7870_valid 15 ⟨7, 7870, 3, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20291. -/
noncomputable def v20291 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7870 group7_7870_valid 16 ⟨7, 7870, 3, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20292. -/
noncomputable def v20292 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7870 group7_7870_valid 17 ⟨7, 7870, 3, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20293. -/
noncomputable def v20293 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7870 group7_7870_valid 18 ⟨7, 7870, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20294. -/
noncomputable def v20294 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7870 group7_7870_valid 19 ⟨7, 7870, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20295. -/
noncomputable def v20295 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7870 group7_7870_valid 20 ⟨7, 7870, 3, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20296. -/
noncomputable def v20296 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7870 group7_7870_valid 21 ⟨7, 7870, 4, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20297. -/
noncomputable def v20297 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7870 group7_7870_valid 22 ⟨7, 7870, 4, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20298. -/
noncomputable def v20298 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7870 group7_7870_valid 23 ⟨7, 7870, 4, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20299. -/
noncomputable def v20299 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7870 group7_7870_valid 24 ⟨7, 7870, 4, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20300. -/
noncomputable def v20300 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7870 group7_7870_valid 25 ⟨7, 7870, 4, 10, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20301. -/
noncomputable def v20301 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7870 group7_7870_valid 26 ⟨7, 7870, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20302. -/
noncomputable def v20302 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7870 group7_7870_valid 27 ⟨7, 7870, 4, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20303. -/
noncomputable def v20303 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7870 group7_7870_valid 28 ⟨7, 7870, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20304. -/
noncomputable def v20304 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7870 group7_7870_valid 29 ⟨7, 7870, 7, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20305. -/
noncomputable def v20305 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7870 group7_7870_valid 30 ⟨7, 7870, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20306. -/
noncomputable def v20306 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7870 group7_7870_valid 31 ⟨7, 7870, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20307. -/
noncomputable def v20307 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7870 group7_7870_valid 32 ⟨7, 7870, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20308. -/
noncomputable def v20308 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7870 group7_7870_valid 33 ⟨7, 7870, 9, 10, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20309. -/
noncomputable def v20309 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7870 group7_7870_valid 34 ⟨7, 7870, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20310. -/
noncomputable def v20310 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7870 group7_7870_valid 35 ⟨7, 7870, 9, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20311. -/
noncomputable def v20311 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7870 group7_7870_valid 36 ⟨7, 7870, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20312. -/
noncomputable def v20312 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7870 group7_7870_valid 37 ⟨7, 7870, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20313. -/
noncomputable def v20313 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7870 group7_7870_valid 38 ⟨7, 7870, 12, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 7871. -/
noncomputable def group7Mask7871 : List PatternKey := [⟨7, 7871, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7871, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7871, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7871, 0,
    3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7871, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7871, 0, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 7871, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7871, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 7871, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7871, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 7871, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7871, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7871,
    1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7871, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7871, 1, 9, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7871, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7871, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7871, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7871, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 7871, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7871, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7871,
    2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7871, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7871, 2, 12, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7871, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7871, 3, 4, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 7871, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7871, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 7871, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7871, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7871, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7871, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7871, 4,
    7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7871, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7871, 4, 10, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7871, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7871, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7871, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7871, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 7871, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7871, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7871, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7871, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7871, 9,
    11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7871, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7871, 11, 11, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7871, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7871, 12, 12, #[0, 0,
    0, 0, 0, 0, 0]⟩]
theorem group7_7871_valid : ∀ k ∈ group7Mask7871, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (7871 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 20314. -/
noncomputable def v20314 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7871 group7_7871_valid 0 ⟨7, 7871, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20315. -/
noncomputable def v20315 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7871 group7_7871_valid 1 ⟨7, 7871, 0, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20316. -/
noncomputable def v20316 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7871 group7_7871_valid 2 ⟨7, 7871, 0, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20317. -/
noncomputable def v20317 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7871 group7_7871_valid 3 ⟨7, 7871, 0, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20318. -/
noncomputable def v20318 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7871 group7_7871_valid 4 ⟨7, 7871, 0, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20319. -/
noncomputable def v20319 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7871 group7_7871_valid 5 ⟨7, 7871, 0, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20320. -/
noncomputable def v20320 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7871 group7_7871_valid 6 ⟨7, 7871, 0, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20321. -/
noncomputable def v20321 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7871 group7_7871_valid 7 ⟨7, 7871, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20322. -/
noncomputable def v20322 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7871 group7_7871_valid 8 ⟨7, 7871, 0, 12, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20323. -/
noncomputable def v20323 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7871 group7_7871_valid 9 ⟨7, 7871, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20324. -/
noncomputable def v20324 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7871 group7_7871_valid 10 ⟨7, 7871, 1, 2, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20325. -/
noncomputable def v20325 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7871 group7_7871_valid 11 ⟨7, 7871, 1, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20326. -/
noncomputable def v20326 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7871 group7_7871_valid 12 ⟨7, 7871, 1, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20327. -/
noncomputable def v20327 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7871 group7_7871_valid 13 ⟨7, 7871, 1, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20328. -/
noncomputable def v20328 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7871 group7_7871_valid 14 ⟨7, 7871, 1, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20329. -/
noncomputable def v20329 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7871 group7_7871_valid 15 ⟨7, 7871, 1, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20330. -/
noncomputable def v20330 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7871 group7_7871_valid 16 ⟨7, 7871, 1, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20331. -/
noncomputable def v20331 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7871 group7_7871_valid 17 ⟨7, 7871, 2, 2, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20332. -/
noncomputable def v20332 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7871 group7_7871_valid 18 ⟨7, 7871, 2, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20333. -/
noncomputable def v20333 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7871 group7_7871_valid 19 ⟨7, 7871, 2, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20334. -/
noncomputable def v20334 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7871 group7_7871_valid 20 ⟨7, 7871, 2, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20335. -/
noncomputable def v20335 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7871 group7_7871_valid 21 ⟨7, 7871, 2, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20336. -/
noncomputable def v20336 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7871 group7_7871_valid 22 ⟨7, 7871, 2, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20337. -/
noncomputable def v20337 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7871 group7_7871_valid 23 ⟨7, 7871, 2, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20338. -/
noncomputable def v20338 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7871 group7_7871_valid 24 ⟨7, 7871, 3, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20339. -/
noncomputable def v20339 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7871 group7_7871_valid 25 ⟨7, 7871, 3, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20340. -/
noncomputable def v20340 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7871 group7_7871_valid 26 ⟨7, 7871, 3, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20341. -/
noncomputable def v20341 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7871 group7_7871_valid 27 ⟨7, 7871, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20342. -/
noncomputable def v20342 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7871 group7_7871_valid 28 ⟨7, 7871, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20343. -/
noncomputable def v20343 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7871 group7_7871_valid 29 ⟨7, 7871, 3, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20344. -/
noncomputable def v20344 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7871 group7_7871_valid 30 ⟨7, 7871, 4, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20345. -/
noncomputable def v20345 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7871 group7_7871_valid 31 ⟨7, 7871, 4, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20346. -/
noncomputable def v20346 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7871 group7_7871_valid 32 ⟨7, 7871, 4, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20347. -/
noncomputable def v20347 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7871 group7_7871_valid 33 ⟨7, 7871, 4, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20348. -/
noncomputable def v20348 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7871 group7_7871_valid 34 ⟨7, 7871, 4, 10, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20349. -/
noncomputable def v20349 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7871 group7_7871_valid 35 ⟨7, 7871, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20350. -/
noncomputable def v20350 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7871 group7_7871_valid 36 ⟨7, 7871, 4, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20351. -/
noncomputable def v20351 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7871 group7_7871_valid 37 ⟨7, 7871, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20352. -/
noncomputable def v20352 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7871 group7_7871_valid 38 ⟨7, 7871, 7, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20353. -/
noncomputable def v20353 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7871 group7_7871_valid 39 ⟨7, 7871, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20354. -/
noncomputable def v20354 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7871 group7_7871_valid 40 ⟨7, 7871, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20355. -/
noncomputable def v20355 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7871 group7_7871_valid 41 ⟨7, 7871, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20356. -/
noncomputable def v20356 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7871 group7_7871_valid 42 ⟨7, 7871, 9, 10, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20357. -/
noncomputable def v20357 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7871 group7_7871_valid 43 ⟨7, 7871, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20358. -/
noncomputable def v20358 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7871 group7_7871_valid 44 ⟨7, 7871, 9, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20359. -/
noncomputable def v20359 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7871 group7_7871_valid 45 ⟨7, 7871, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20360. -/
noncomputable def v20360 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7871 group7_7871_valid 46 ⟨7, 7871, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20361. -/
noncomputable def v20361 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7871 group7_7871_valid 47 ⟨7, 7871, 12, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 7926. -/
noncomputable def group7Mask7926 : List PatternKey := [⟨7, 7926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7926, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7926, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7926, 1,
    6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7926, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7926, 1, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 7926, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7926, 1, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 7926, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7926, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 7926, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7926, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7926,
    2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7926, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7926, 4, 4, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7926, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7926, 4, 9, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 7926, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7926, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 7926, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7926, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 7926, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7926, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_7926_valid : ∀ k ∈ group7Mask7926, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (7926 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 20362. -/
noncomputable def v20362 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7926 group7_7926_valid 0 ⟨7, 7926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20363. -/
noncomputable def v20363 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7926 group7_7926_valid 1 ⟨7, 7926, 1, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20364. -/
noncomputable def v20364 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7926 group7_7926_valid 2 ⟨7, 7926, 1, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20365. -/
noncomputable def v20365 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7926 group7_7926_valid 3 ⟨7, 7926, 1, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20366. -/
noncomputable def v20366 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7926 group7_7926_valid 4 ⟨7, 7926, 1, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20367. -/
noncomputable def v20367 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7926 group7_7926_valid 5 ⟨7, 7926, 1, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20368. -/
noncomputable def v20368 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7926 group7_7926_valid 6 ⟨7, 7926, 1, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20369. -/
noncomputable def v20369 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7926 group7_7926_valid 7 ⟨7, 7926, 1, 12, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20370. -/
noncomputable def v20370 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7926 group7_7926_valid 8 ⟨7, 7926, 2, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20371. -/
noncomputable def v20371 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7926 group7_7926_valid 9 ⟨7, 7926, 2, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20372. -/
noncomputable def v20372 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7926 group7_7926_valid 10 ⟨7, 7926, 2, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20373. -/
noncomputable def v20373 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7926 group7_7926_valid 11 ⟨7, 7926, 2, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20374. -/
noncomputable def v20374 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7926 group7_7926_valid 12 ⟨7, 7926, 2, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20375. -/
noncomputable def v20375 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7926 group7_7926_valid 13 ⟨7, 7926, 2, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20376. -/
noncomputable def v20376 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7926 group7_7926_valid 14 ⟨7, 7926, 4, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20377. -/
noncomputable def v20377 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7926 group7_7926_valid 15 ⟨7, 7926, 4, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20378. -/
noncomputable def v20378 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7926 group7_7926_valid 16 ⟨7, 7926, 4, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20379. -/
noncomputable def v20379 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7926 group7_7926_valid 17 ⟨7, 7926, 4, 10, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20380. -/
noncomputable def v20380 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7926 group7_7926_valid 18 ⟨7, 7926, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20381. -/
noncomputable def v20381 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7926 group7_7926_valid 19 ⟨7, 7926, 4, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20382. -/
noncomputable def v20382 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7926 group7_7926_valid 20 ⟨7, 7926, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20383. -/
noncomputable def v20383 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7926 group7_7926_valid 21 ⟨7, 7926, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20384. -/
noncomputable def v20384 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7926 group7_7926_valid 22 ⟨7, 7926, 12, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 7927. -/
noncomputable def group7Mask7927 : List PatternKey := [⟨7, 7927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7927, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7927, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7927, 0,
    4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7927, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7927, 0, 12, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7927, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7927, 1, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7927, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7927, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 7927, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7927, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7927,
    1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7927, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7927, 2, 2, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7927, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7927, 2, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 7927, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7927, 2, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 7927, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7927, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7927, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7927, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7927, 4,
    10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7927, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7927, 4, 12, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7927, 11, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 7927, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_7927_valid : ∀ k ∈ group7Mask7927, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (7927 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 20385. -/
noncomputable def v20385 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7927 group7_7927_valid 0 ⟨7, 7927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20386. -/
noncomputable def v20386 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7927 group7_7927_valid 1 ⟨7, 7927, 0, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20387. -/
noncomputable def v20387 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7927 group7_7927_valid 2 ⟨7, 7927, 0, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20388. -/
noncomputable def v20388 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7927 group7_7927_valid 3 ⟨7, 7927, 0, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20389. -/
noncomputable def v20389 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7927 group7_7927_valid 4 ⟨7, 7927, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20390. -/
noncomputable def v20390 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7927 group7_7927_valid 5 ⟨7, 7927, 0, 12, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20391. -/
noncomputable def v20391 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7927 group7_7927_valid 6 ⟨7, 7927, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20392. -/
noncomputable def v20392 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7927 group7_7927_valid 7 ⟨7, 7927, 1, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20393. -/
noncomputable def v20393 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7927 group7_7927_valid 8 ⟨7, 7927, 1, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20394. -/
noncomputable def v20394 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7927 group7_7927_valid 9 ⟨7, 7927, 1, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20395. -/
noncomputable def v20395 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7927 group7_7927_valid 10 ⟨7, 7927, 1, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20396. -/
noncomputable def v20396 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7927 group7_7927_valid 11 ⟨7, 7927, 1, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20397. -/
noncomputable def v20397 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7927 group7_7927_valid 12 ⟨7, 7927, 1, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20398. -/
noncomputable def v20398 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7927 group7_7927_valid 13 ⟨7, 7927, 1, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20399. -/
noncomputable def v20399 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7927 group7_7927_valid 14 ⟨7, 7927, 2, 2, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20400. -/
noncomputable def v20400 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7927 group7_7927_valid 15 ⟨7, 7927, 2, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20401. -/
noncomputable def v20401 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7927 group7_7927_valid 16 ⟨7, 7927, 2, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20402. -/
noncomputable def v20402 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7927 group7_7927_valid 17 ⟨7, 7927, 2, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20403. -/
noncomputable def v20403 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7927 group7_7927_valid 18 ⟨7, 7927, 2, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20404. -/
noncomputable def v20404 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7927 group7_7927_valid 19 ⟨7, 7927, 2, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20405. -/
noncomputable def v20405 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7927 group7_7927_valid 20 ⟨7, 7927, 4, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20406. -/
noncomputable def v20406 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7927 group7_7927_valid 21 ⟨7, 7927, 4, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20407. -/
noncomputable def v20407 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7927 group7_7927_valid 22 ⟨7, 7927, 4, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20408. -/
noncomputable def v20408 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7927 group7_7927_valid 23 ⟨7, 7927, 4, 10, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20409. -/
noncomputable def v20409 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7927 group7_7927_valid 24 ⟨7, 7927, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20410. -/
noncomputable def v20410 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7927 group7_7927_valid 25 ⟨7, 7927, 4, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20411. -/
noncomputable def v20411 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7927 group7_7927_valid 26 ⟨7, 7927, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20412. -/
noncomputable def v20412 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7927 group7_7927_valid 27 ⟨7, 7927, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20413. -/
noncomputable def v20413 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7927 group7_7927_valid 28 ⟨7, 7927, 12, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20414. -/
noncomputable def v20414 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007930.keys7930
    EN.Certificate.ReplayTargetKeys.Mask0007930.keys7930_valid 0 ⟨7, 7930, 1, 1, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20415. -/
noncomputable def v20415 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007930.keys7930
    EN.Certificate.ReplayTargetKeys.Mask0007930.keys7930_valid 1 ⟨7, 7930, 1, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20416. -/
noncomputable def v20416 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007930.keys7930
    EN.Certificate.ReplayTargetKeys.Mask0007930.keys7930_valid 2 ⟨7, 7930, 1, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20417. -/
noncomputable def v20417 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007930.keys7930
    EN.Certificate.ReplayTargetKeys.Mask0007930.keys7930_valid 3 ⟨7, 7930, 1, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20418. -/
noncomputable def v20418 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007930.keys7930
    EN.Certificate.ReplayTargetKeys.Mask0007930.keys7930_valid 4 ⟨7, 7930, 1, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20419. -/
noncomputable def v20419 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007930.keys7930
    EN.Certificate.ReplayTargetKeys.Mask0007930.keys7930_valid 5 ⟨7, 7930, 1, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20420. -/
noncomputable def v20420 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007930.keys7930
    EN.Certificate.ReplayTargetKeys.Mask0007930.keys7930_valid 6 ⟨7, 7930, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20421. -/
noncomputable def v20421 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007930.keys7930
    EN.Certificate.ReplayTargetKeys.Mask0007930.keys7930_valid 7 ⟨7, 7930, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20422. -/
noncomputable def v20422 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007930.keys7930
    EN.Certificate.ReplayTargetKeys.Mask0007930.keys7930_valid 8 ⟨7, 7930, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20423. -/
noncomputable def v20423 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007930.keys7930
    EN.Certificate.ReplayTargetKeys.Mask0007930.keys7930_valid 9 ⟨7, 7930, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20424. -/
noncomputable def v20424 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007930.keys7930
    EN.Certificate.ReplayTargetKeys.Mask0007930.keys7930_valid 10 ⟨7, 7930, 3, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20425. -/
noncomputable def v20425 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007930.keys7930
    EN.Certificate.ReplayTargetKeys.Mask0007930.keys7930_valid 11 ⟨7, 7930, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20426. -/
noncomputable def v20426 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007930.keys7930
    EN.Certificate.ReplayTargetKeys.Mask0007930.keys7930_valid 12 ⟨7, 7930, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20427. -/
noncomputable def v20427 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007930.keys7930
    EN.Certificate.ReplayTargetKeys.Mask0007930.keys7930_valid 13 ⟨7, 7930, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20428. -/
noncomputable def v20428 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007930.keys7930
    EN.Certificate.ReplayTargetKeys.Mask0007930.keys7930_valid 14 ⟨7, 7930, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20429. -/
noncomputable def v20429 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007930.keys7930
    EN.Certificate.ReplayTargetKeys.Mask0007930.keys7930_valid 15 ⟨7, 7930, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20430. -/
noncomputable def v20430 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007930.keys7930
    EN.Certificate.ReplayTargetKeys.Mask0007930.keys7930_valid 16 ⟨7, 7930, 4, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20431. -/
noncomputable def v20431 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007930.keys7930
    EN.Certificate.ReplayTargetKeys.Mask0007930.keys7930_valid 17 ⟨7, 7930, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20432. -/
noncomputable def v20432 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007930.keys7930
    EN.Certificate.ReplayTargetKeys.Mask0007930.keys7930_valid 18 ⟨7, 7930, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20433. -/
noncomputable def v20433 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007930.keys7930
    EN.Certificate.ReplayTargetKeys.Mask0007930.keys7930_valid 19 ⟨7, 7930, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20434. -/
noncomputable def v20434 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007930.keys7930
    EN.Certificate.ReplayTargetKeys.Mask0007930.keys7930_valid 20 ⟨7, 7930, 11, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20435. -/
noncomputable def v20435 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007930.keys7930
    EN.Certificate.ReplayTargetKeys.Mask0007930.keys7930_valid 21 ⟨7, 7930, 11, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20436. -/
noncomputable def v20436 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007931.keys7931
    EN.Certificate.ReplayTargetKeys.Mask0007931.keys7931_valid 0 ⟨7, 7931, 0, 0, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20437. -/
noncomputable def v20437 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007931.keys7931
    EN.Certificate.ReplayTargetKeys.Mask0007931.keys7931_valid 1 ⟨7, 7931, 0, 1, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20438. -/
noncomputable def v20438 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007931.keys7931
    EN.Certificate.ReplayTargetKeys.Mask0007931.keys7931_valid 2 ⟨7, 7931, 0, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20439. -/
noncomputable def v20439 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007931.keys7931
    EN.Certificate.ReplayTargetKeys.Mask0007931.keys7931_valid 3 ⟨7, 7931, 0, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20440. -/
noncomputable def v20440 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007931.keys7931
    EN.Certificate.ReplayTargetKeys.Mask0007931.keys7931_valid 4 ⟨7, 7931, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20441. -/
noncomputable def v20441 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007931.keys7931
    EN.Certificate.ReplayTargetKeys.Mask0007931.keys7931_valid 5 ⟨7, 7931, 1, 1, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20442. -/
noncomputable def v20442 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007931.keys7931
    EN.Certificate.ReplayTargetKeys.Mask0007931.keys7931_valid 6 ⟨7, 7931, 1, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20443. -/
noncomputable def v20443 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007931.keys7931
    EN.Certificate.ReplayTargetKeys.Mask0007931.keys7931_valid 7 ⟨7, 7931, 1, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20444. -/
noncomputable def v20444 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007931.keys7931
    EN.Certificate.ReplayTargetKeys.Mask0007931.keys7931_valid 8 ⟨7, 7931, 1, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20445. -/
noncomputable def v20445 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007931.keys7931
    EN.Certificate.ReplayTargetKeys.Mask0007931.keys7931_valid 9 ⟨7, 7931, 1, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20446. -/
noncomputable def v20446 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007931.keys7931
    EN.Certificate.ReplayTargetKeys.Mask0007931.keys7931_valid 10 ⟨7, 7931, 1, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20447. -/
noncomputable def v20447 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007931.keys7931
    EN.Certificate.ReplayTargetKeys.Mask0007931.keys7931_valid 11 ⟨7, 7931, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20448. -/
noncomputable def v20448 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007931.keys7931
    EN.Certificate.ReplayTargetKeys.Mask0007931.keys7931_valid 12 ⟨7, 7931, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20449. -/
noncomputable def v20449 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007931.keys7931
    EN.Certificate.ReplayTargetKeys.Mask0007931.keys7931_valid 13 ⟨7, 7931, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20450. -/
noncomputable def v20450 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007931.keys7931
    EN.Certificate.ReplayTargetKeys.Mask0007931.keys7931_valid 14 ⟨7, 7931, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20451. -/
noncomputable def v20451 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007931.keys7931
    EN.Certificate.ReplayTargetKeys.Mask0007931.keys7931_valid 15 ⟨7, 7931, 3, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20452. -/
noncomputable def v20452 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007931.keys7931
    EN.Certificate.ReplayTargetKeys.Mask0007931.keys7931_valid 16 ⟨7, 7931, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20453. -/
noncomputable def v20453 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007931.keys7931
    EN.Certificate.ReplayTargetKeys.Mask0007931.keys7931_valid 17 ⟨7, 7931, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20454. -/
noncomputable def v20454 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007931.keys7931
    EN.Certificate.ReplayTargetKeys.Mask0007931.keys7931_valid 18 ⟨7, 7931, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20455. -/
noncomputable def v20455 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007931.keys7931
    EN.Certificate.ReplayTargetKeys.Mask0007931.keys7931_valid 19 ⟨7, 7931, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20456. -/
noncomputable def v20456 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007931.keys7931
    EN.Certificate.ReplayTargetKeys.Mask0007931.keys7931_valid 20 ⟨7, 7931, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20457. -/
noncomputable def v20457 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007931.keys7931
    EN.Certificate.ReplayTargetKeys.Mask0007931.keys7931_valid 21 ⟨7, 7931, 4, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20458. -/
noncomputable def v20458 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007931.keys7931
    EN.Certificate.ReplayTargetKeys.Mask0007931.keys7931_valid 22 ⟨7, 7931, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20459. -/
noncomputable def v20459 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007931.keys7931
    EN.Certificate.ReplayTargetKeys.Mask0007931.keys7931_valid 23 ⟨7, 7931, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20460. -/
noncomputable def v20460 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007931.keys7931
    EN.Certificate.ReplayTargetKeys.Mask0007931.keys7931_valid 24 ⟨7, 7931, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20461. -/
noncomputable def v20461 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007931.keys7931
    EN.Certificate.ReplayTargetKeys.Mask0007931.keys7931_valid 25 ⟨7, 7931, 11, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20462. -/
noncomputable def v20462 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007931.keys7931
    EN.Certificate.ReplayTargetKeys.Mask0007931.keys7931_valid 26 ⟨7, 7931, 11, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 7932. -/
noncomputable def group7Mask7932 : List PatternKey := [⟨7, 7932, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7932, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7932, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7932, 2,
    6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7932, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7932, 2, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 7932, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7932, 2, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 7932, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7932, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 7932, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7932, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7932,
    3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7932, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7932, 3, 12, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7932, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7932, 4, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 7932, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7932, 4, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 7932, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7932, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7932, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7932, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7932, 6,
    6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7932, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7932, 6, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 7932, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7932, 6, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 7932, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7932, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 7932, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7932, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7932,
    9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7932, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7932, 9, 11, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7932, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7932, 11, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 7932, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7932, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩]
theorem group7_7932_valid : ∀ k ∈ group7Mask7932, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (7932 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 20463. -/
noncomputable def v20463 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7932 group7_7932_valid 0 ⟨7, 7932, 2, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20464. -/
noncomputable def v20464 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7932 group7_7932_valid 1 ⟨7, 7932, 2, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20465. -/
noncomputable def v20465 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7932 group7_7932_valid 2 ⟨7, 7932, 2, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20466. -/
noncomputable def v20466 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7932 group7_7932_valid 3 ⟨7, 7932, 2, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20467. -/
noncomputable def v20467 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7932 group7_7932_valid 4 ⟨7, 7932, 2, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20468. -/
noncomputable def v20468 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7932 group7_7932_valid 5 ⟨7, 7932, 2, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20469. -/
noncomputable def v20469 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7932 group7_7932_valid 6 ⟨7, 7932, 2, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20470. -/
noncomputable def v20470 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7932 group7_7932_valid 7 ⟨7, 7932, 2, 12, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20471. -/
noncomputable def v20471 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7932 group7_7932_valid 8 ⟨7, 7932, 3, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20472. -/
noncomputable def v20472 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7932 group7_7932_valid 9 ⟨7, 7932, 3, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20473. -/
noncomputable def v20473 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7932 group7_7932_valid 10 ⟨7, 7932, 3, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20474. -/
noncomputable def v20474 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7932 group7_7932_valid 11 ⟨7, 7932, 3, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20475. -/
noncomputable def v20475 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7932 group7_7932_valid 12 ⟨7, 7932, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20476. -/
noncomputable def v20476 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7932 group7_7932_valid 13 ⟨7, 7932, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20477. -/
noncomputable def v20477 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7932 group7_7932_valid 14 ⟨7, 7932, 3, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20478. -/
noncomputable def v20478 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7932 group7_7932_valid 15 ⟨7, 7932, 4, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20479. -/
noncomputable def v20479 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7932 group7_7932_valid 16 ⟨7, 7932, 4, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20480. -/
noncomputable def v20480 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7932 group7_7932_valid 17 ⟨7, 7932, 4, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20481. -/
noncomputable def v20481 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7932 group7_7932_valid 18 ⟨7, 7932, 4, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20482. -/
noncomputable def v20482 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7932 group7_7932_valid 19 ⟨7, 7932, 4, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20483. -/
noncomputable def v20483 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7932 group7_7932_valid 20 ⟨7, 7932, 4, 10, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20484. -/
noncomputable def v20484 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7932 group7_7932_valid 21 ⟨7, 7932, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20485. -/
noncomputable def v20485 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7932 group7_7932_valid 22 ⟨7, 7932, 4, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20486. -/
noncomputable def v20486 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7932 group7_7932_valid 23 ⟨7, 7932, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20487. -/
noncomputable def v20487 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7932 group7_7932_valid 24 ⟨7, 7932, 6, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20488. -/
noncomputable def v20488 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7932 group7_7932_valid 25 ⟨7, 7932, 6, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20489. -/
noncomputable def v20489 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7932 group7_7932_valid 26 ⟨7, 7932, 6, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20490. -/
noncomputable def v20490 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7932 group7_7932_valid 27 ⟨7, 7932, 6, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20491. -/
noncomputable def v20491 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7932 group7_7932_valid 28 ⟨7, 7932, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20492. -/
noncomputable def v20492 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7932 group7_7932_valid 29 ⟨7, 7932, 7, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20493. -/
noncomputable def v20493 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7932 group7_7932_valid 30 ⟨7, 7932, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20494. -/
noncomputable def v20494 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7932 group7_7932_valid 31 ⟨7, 7932, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20495. -/
noncomputable def v20495 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7932 group7_7932_valid 32 ⟨7, 7932, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20496. -/
noncomputable def v20496 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7932 group7_7932_valid 33 ⟨7, 7932, 9, 10, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20497. -/
noncomputable def v20497 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7932 group7_7932_valid 34 ⟨7, 7932, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20498. -/
noncomputable def v20498 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7932 group7_7932_valid 35 ⟨7, 7932, 9, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20499. -/
noncomputable def v20499 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7932 group7_7932_valid 36 ⟨7, 7932, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20500. -/
noncomputable def v20500 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7932 group7_7932_valid 37 ⟨7, 7932, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20501. -/
noncomputable def v20501 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7932 group7_7932_valid 38 ⟨7, 7932, 12, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 7933. -/
noncomputable def group7Mask7933 : List PatternKey := [⟨7, 7933, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7933, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7933, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7933, 0,
    4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7933, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7933, 0, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 7933, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7933, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 7933, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7933, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 7933, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7933, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7933,
    2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7933, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7933, 2, 9, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7933, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7933, 2, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7933, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7933, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 7933, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7933, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7933,
    3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7933, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7933, 3, 12, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7933, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7933, 4, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 7933, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7933, 4, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 7933, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7933, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7933, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7933, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7933, 6,
    6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7933, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7933, 6, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 7933, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7933, 6, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 7933, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7933, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 7933, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7933, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7933,
    9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7933, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7933, 9, 11, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7933, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7933, 11, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 7933, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7933, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩]
theorem group7_7933_valid : ∀ k ∈ group7Mask7933, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (7933 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 20502. -/
noncomputable def v20502 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7933 group7_7933_valid 0 ⟨7, 7933, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20503. -/
noncomputable def v20503 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7933 group7_7933_valid 1 ⟨7, 7933, 0, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20504. -/
noncomputable def v20504 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7933 group7_7933_valid 2 ⟨7, 7933, 0, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20505. -/
noncomputable def v20505 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7933 group7_7933_valid 3 ⟨7, 7933, 0, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20506. -/
noncomputable def v20506 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7933 group7_7933_valid 4 ⟨7, 7933, 0, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20507. -/
noncomputable def v20507 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7933 group7_7933_valid 5 ⟨7, 7933, 0, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20508. -/
noncomputable def v20508 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7933 group7_7933_valid 6 ⟨7, 7933, 0, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20509. -/
noncomputable def v20509 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7933 group7_7933_valid 7 ⟨7, 7933, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20510. -/
noncomputable def v20510 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7933 group7_7933_valid 8 ⟨7, 7933, 0, 12, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20511. -/
noncomputable def v20511 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7933 group7_7933_valid 9 ⟨7, 7933, 2, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20512. -/
noncomputable def v20512 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7933 group7_7933_valid 10 ⟨7, 7933, 2, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20513. -/
noncomputable def v20513 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7933 group7_7933_valid 11 ⟨7, 7933, 2, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20514. -/
noncomputable def v20514 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7933 group7_7933_valid 12 ⟨7, 7933, 2, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20515. -/
noncomputable def v20515 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7933 group7_7933_valid 13 ⟨7, 7933, 2, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20516. -/
noncomputable def v20516 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7933 group7_7933_valid 14 ⟨7, 7933, 2, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20517. -/
noncomputable def v20517 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7933 group7_7933_valid 15 ⟨7, 7933, 2, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20518. -/
noncomputable def v20518 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7933 group7_7933_valid 16 ⟨7, 7933, 2, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20519. -/
noncomputable def v20519 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7933 group7_7933_valid 17 ⟨7, 7933, 3, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20520. -/
noncomputable def v20520 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7933 group7_7933_valid 18 ⟨7, 7933, 3, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20521. -/
noncomputable def v20521 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7933 group7_7933_valid 19 ⟨7, 7933, 3, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20522. -/
noncomputable def v20522 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7933 group7_7933_valid 20 ⟨7, 7933, 3, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20523. -/
noncomputable def v20523 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7933 group7_7933_valid 21 ⟨7, 7933, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20524. -/
noncomputable def v20524 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7933 group7_7933_valid 22 ⟨7, 7933, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20525. -/
noncomputable def v20525 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7933 group7_7933_valid 23 ⟨7, 7933, 3, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20526. -/
noncomputable def v20526 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7933 group7_7933_valid 24 ⟨7, 7933, 4, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20527. -/
noncomputable def v20527 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7933 group7_7933_valid 25 ⟨7, 7933, 4, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20528. -/
noncomputable def v20528 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7933 group7_7933_valid 26 ⟨7, 7933, 4, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20529. -/
noncomputable def v20529 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7933 group7_7933_valid 27 ⟨7, 7933, 4, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20530. -/
noncomputable def v20530 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7933 group7_7933_valid 28 ⟨7, 7933, 4, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20531. -/
noncomputable def v20531 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7933 group7_7933_valid 29 ⟨7, 7933, 4, 10, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20532. -/
noncomputable def v20532 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7933 group7_7933_valid 30 ⟨7, 7933, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20533. -/
noncomputable def v20533 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7933 group7_7933_valid 31 ⟨7, 7933, 4, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20534. -/
noncomputable def v20534 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7933 group7_7933_valid 32 ⟨7, 7933, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20535. -/
noncomputable def v20535 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7933 group7_7933_valid 33 ⟨7, 7933, 6, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20536. -/
noncomputable def v20536 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7933 group7_7933_valid 34 ⟨7, 7933, 6, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20537. -/
noncomputable def v20537 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7933 group7_7933_valid 35 ⟨7, 7933, 6, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20538. -/
noncomputable def v20538 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7933 group7_7933_valid 36 ⟨7, 7933, 6, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20539. -/
noncomputable def v20539 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7933 group7_7933_valid 37 ⟨7, 7933, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20540. -/
noncomputable def v20540 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7933 group7_7933_valid 38 ⟨7, 7933, 7, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20541. -/
noncomputable def v20541 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7933 group7_7933_valid 39 ⟨7, 7933, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20542. -/
noncomputable def v20542 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7933 group7_7933_valid 40 ⟨7, 7933, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20543. -/
noncomputable def v20543 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7933 group7_7933_valid 41 ⟨7, 7933, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20544. -/
noncomputable def v20544 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7933 group7_7933_valid 42 ⟨7, 7933, 9, 10, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20545. -/
noncomputable def v20545 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7933 group7_7933_valid 43 ⟨7, 7933, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20546. -/
noncomputable def v20546 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7933 group7_7933_valid 44 ⟨7, 7933, 9, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20547. -/
noncomputable def v20547 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7933 group7_7933_valid 45 ⟨7, 7933, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20548. -/
noncomputable def v20548 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7933 group7_7933_valid 46 ⟨7, 7933, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20549. -/
noncomputable def v20549 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7933 group7_7933_valid 47 ⟨7, 7933, 12, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 7934. -/
noncomputable def group7Mask7934 : List PatternKey := [⟨7, 7934, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7934, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934, 1,
    4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934, 1, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 7934, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 7934, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 7934, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934,
    2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934, 2, 9, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934, 2, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7934, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 7934, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934,
    3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934, 3, 12, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934, 4, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 7934, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934, 4, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 7934, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7934, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934, 6,
    6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934, 6, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 7934, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934, 6, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 7934, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 7934, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934,
    9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934, 9, 11, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934, 11, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 7934, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩]
theorem group7_7934_valid : ∀ k ∈ group7Mask7934, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (7934 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 20550. -/
noncomputable def v20550 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7934 group7_7934_valid 0 ⟨7, 7934, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20551. -/
noncomputable def v20551 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7934 group7_7934_valid 1 ⟨7, 7934, 1, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20552. -/
noncomputable def v20552 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7934 group7_7934_valid 2 ⟨7, 7934, 1, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20553. -/
noncomputable def v20553 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7934 group7_7934_valid 3 ⟨7, 7934, 1, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20554. -/
noncomputable def v20554 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7934 group7_7934_valid 4 ⟨7, 7934, 1, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20555. -/
noncomputable def v20555 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7934 group7_7934_valid 5 ⟨7, 7934, 1, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20556. -/
noncomputable def v20556 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7934 group7_7934_valid 6 ⟨7, 7934, 1, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20557. -/
noncomputable def v20557 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7934 group7_7934_valid 7 ⟨7, 7934, 1, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20558. -/
noncomputable def v20558 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7934 group7_7934_valid 8 ⟨7, 7934, 1, 12, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20559. -/
noncomputable def v20559 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7934 group7_7934_valid 9 ⟨7, 7934, 2, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20560. -/
noncomputable def v20560 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7934 group7_7934_valid 10 ⟨7, 7934, 2, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20561. -/
noncomputable def v20561 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7934 group7_7934_valid 11 ⟨7, 7934, 2, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20562. -/
noncomputable def v20562 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7934 group7_7934_valid 12 ⟨7, 7934, 2, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20563. -/
noncomputable def v20563 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7934 group7_7934_valid 13 ⟨7, 7934, 2, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20564. -/
noncomputable def v20564 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7934 group7_7934_valid 14 ⟨7, 7934, 2, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20565. -/
noncomputable def v20565 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7934 group7_7934_valid 15 ⟨7, 7934, 2, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20566. -/
noncomputable def v20566 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7934 group7_7934_valid 16 ⟨7, 7934, 2, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20567. -/
noncomputable def v20567 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7934 group7_7934_valid 17 ⟨7, 7934, 3, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20568. -/
noncomputable def v20568 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7934 group7_7934_valid 18 ⟨7, 7934, 3, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20569. -/
noncomputable def v20569 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7934 group7_7934_valid 19 ⟨7, 7934, 3, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20570. -/
noncomputable def v20570 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7934 group7_7934_valid 20 ⟨7, 7934, 3, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20571. -/
noncomputable def v20571 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7934 group7_7934_valid 21 ⟨7, 7934, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20572. -/
noncomputable def v20572 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7934 group7_7934_valid 22 ⟨7, 7934, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20573. -/
noncomputable def v20573 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7934 group7_7934_valid 23 ⟨7, 7934, 3, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20574. -/
noncomputable def v20574 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7934 group7_7934_valid 24 ⟨7, 7934, 4, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20575. -/
noncomputable def v20575 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7934 group7_7934_valid 25 ⟨7, 7934, 4, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20576. -/
noncomputable def v20576 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7934 group7_7934_valid 26 ⟨7, 7934, 4, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20577. -/
noncomputable def v20577 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7934 group7_7934_valid 27 ⟨7, 7934, 4, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20578. -/
noncomputable def v20578 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7934 group7_7934_valid 28 ⟨7, 7934, 4, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20579. -/
noncomputable def v20579 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7934 group7_7934_valid 29 ⟨7, 7934, 4, 10, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20580. -/
noncomputable def v20580 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7934 group7_7934_valid 30 ⟨7, 7934, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20581. -/
noncomputable def v20581 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7934 group7_7934_valid 31 ⟨7, 7934, 4, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20582. -/
noncomputable def v20582 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7934 group7_7934_valid 32 ⟨7, 7934, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20583. -/
noncomputable def v20583 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7934 group7_7934_valid 33 ⟨7, 7934, 6, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20584. -/
noncomputable def v20584 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7934 group7_7934_valid 34 ⟨7, 7934, 6, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20585. -/
noncomputable def v20585 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7934 group7_7934_valid 35 ⟨7, 7934, 6, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20586. -/
noncomputable def v20586 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7934 group7_7934_valid 36 ⟨7, 7934, 6, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20587. -/
noncomputable def v20587 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7934 group7_7934_valid 37 ⟨7, 7934, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20588. -/
noncomputable def v20588 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7934 group7_7934_valid 38 ⟨7, 7934, 7, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20589. -/
noncomputable def v20589 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7934 group7_7934_valid 39 ⟨7, 7934, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20590. -/
noncomputable def v20590 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7934 group7_7934_valid 40 ⟨7, 7934, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20591. -/
noncomputable def v20591 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7934 group7_7934_valid 41 ⟨7, 7934, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20592. -/
noncomputable def v20592 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7934 group7_7934_valid 42 ⟨7, 7934, 9, 10, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20593. -/
noncomputable def v20593 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7934 group7_7934_valid 43 ⟨7, 7934, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20594. -/
noncomputable def v20594 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7934 group7_7934_valid 44 ⟨7, 7934, 9, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20595. -/
noncomputable def v20595 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7934 group7_7934_valid 45 ⟨7, 7934, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20596. -/
noncomputable def v20596 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7934 group7_7934_valid 46 ⟨7, 7934, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 20597. -/
noncomputable def v20597 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7934 group7_7934_valid 47 ⟨7, 7934, 12, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
end EN.Certificate.SharedKeys
