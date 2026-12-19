/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.KernelRfl

meta import LeanPool.ErdosNesetril.Replay.DegreeTransfer.Literal
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.VerifiedPattern
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.ReusableChecks
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.P001
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.P002
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.P003
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.R002
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.R003
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreePattern
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedTerms
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMasks
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum4
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008



public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size5Mask00511
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.Keys.P002
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P031

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section

/- ENReplay.Batches.Degree.B0084 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows05376


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00561 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-223435) 16777216, degreeTerms% "00561 1;00562 -\
    1;02237 -1;02858 -1;02895 -1;03320 -1;03210 -1;03558 -1;03572 -1;03681 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00562 P001.0478;02237 P002.0814;02858 P002.0778;02895 P002.0772;03320 P003.1007;03210 P002.078\
    1;03558 P002.0779;03572 P002.0774;03681 P002.0775"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00561 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-799957) 33554432, degreeTerms% "00561 1;00567 -\
    1;01511 -1;01771 -1;02895 -1;03320 -1;02872 -1;03302 -1;03572 -1;03681 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00567 P001.0478;01511 P002.0768;01771 P002.0909;02872 P002.0770;03302 P002.0771;02895 P002.077\
    2;03320 P003.1007;03572 P002.0774;03681 P002.0775"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00561 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-547493) 33554432, degreeTerms% "00561 1;00564 -\
    1;02098 -1;02816 -1;03210 -1;03558 -1;02872 -1;03302 -1;03572 -1;03681 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00564 P001.0478;02098 P002.0780;02816 P002.0777;02872 P002.0770;03302 P002.0771;03210 P002.078\
    1;03558 P002.0779;03572 P002.0774;03681 P002.0775"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02228 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-2395333) 67108864, degreeTerms% "02228 1;02232 \
    -1;05275 -1;06597 -1;07491 -1;09046 -1;08815 -1;09309 -1;12094 -1;12215 -1;09826 -1;12613 -1;1\
    0988 -1;13406 -1;13609 -1;13812 -1;14035 -1;14311 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02232 P003.0966;05275 P003.0983;06597 P003.0968;07491 P003.0984;09046 P003.0970;08815 P003.098\
    5;09309 P003.0972;12094 P003.0986;12215 P003.0974;09826 P003.0987;12613 P003.0976;10988 P003.0\
    988;13406 P003.0978;13609 P003.0989;13812 P003.0980;14035 P003.0990;14311 P003.0982"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02228 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (6897) 4194304, degreeTerms% "02228 1;02237 -1;04\
    629 -1;06597 -1;06610 -1;09046 -1;06790 -1;09309 -1;09334 -1;12215 -1;12432 -1;12613 -1;12626 \
    -1;13406 -1;13020 -1;13812 -1;13817 -1;14311 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02237 P003.0966;04629 P003.0967;06597 P003.0968;06610 P003.0969;09046 P003.0970;06790 P003.097\
    1;09309 P003.0972;09334 P003.0973;12215 P003.0974;12432 P003.0975;12613 P003.0976;12626 P003.1\
    002;13406 P003.0978;13020 P003.0979;13812 P003.0980;13817 P003.1009;14311 P003.0982"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02228 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-26517) 33554432, degreeTerms% "02228 1;0223\
    1 -1;05301 -1;07491 -1;06610 -1;09046 -1;08855 -1;12094 -1;09334 -1;12215 -1;09839 -1;1098\
    8 -1;12626 -1;13406 -1;13614 -1;14035 -1;13817 -1;14311 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02231 P003.0966;05301 P003.0991;06610 P003.0969;07491 P003.0984;09046 P003.0970;08855 P003.099\
    2;09334 P003.0973;12094 P003.0986;12215 P003.0974;09839 P003.0993;12626 P003.1002;10988 P003.0\
    988;13406 P003.0978;13614 P003.1011;13817 P003.1009;14035 P003.0990;14311 P003.0982"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02228 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-405975) 33554432, degreeTerms% "02228 1;02230 -\
    1;05861 -1;08815 -1;06790 -1;09309 -1;08855 -1;12094 -1;09334 -1;12215 -1;12792 -1;13609 -1;13\
    020 -1;13812 -1;13614 -1;14035 -1;13817 -1;14311 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02230 P003.0966;05861 P003.1006;06790 P003.0971;08815 P003.0985;09309 P003.0972;08855 P003.099\
    2;09334 P003.0973;12094 P003.0986;12215 P003.0974;12792 P003.1003;13020 P003.0979;13609 P003.0\
    989;13812 P003.0980;13614 P003.1011;13817 P003.1009;14035 P003.0990;14311 P003.0982"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02228 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2529805) 67108864, degreeTerms% "02228 1;02229 \
    -1;08614 -1;09826 -1;12432 -1;12613 -1;09839 -1;10988 -1;12626 -1;13406 -1;12792 -1;13609 -1;1\
    3020 -1;13812 -1;13614 -1;14035 -1;13817 -1;14311 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02229 P003.0966;08614 P003.0997;12432 P003.0975;09826 P003.0987;12613 P003.0976;09839 P003.099\
    3;12626 P003.1002;10988 P003.0988;13406 P003.0978;12792 P003.1003;13020 P003.0979;13609 P003.0\
    989;13812 P003.0980;13614 P003.1011;13817 P003.1009;14035 P003.0990;14311 P003.0982"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01465 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1499317) 67108864, degreeTerms% "01465 1;01479 \
    -1;04134 -1;05709 -1;04379 -1;06827 -1;05695 -1;08491 -1;06819 -1;09371 -1;07309 -1;10080 -1;0\
    7886 -1;10755 -1;10064 -1;11309 -1;10739 -1;11644 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01479 P002.0776;04134 P002.0782;04379 R003.1004;05695 P002.0784;06819 P002.0785;05709 P002.078\
    6;06827 R003.1005;08491 P002.0788;09371 P002.0789;07309 P002.0790;07886 P002.0791;10064 P002.0\
    792;10739 P002.0793;10080 P002.0794;10755 P002.0795;11309 P002.0796;11644 P002.0797"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01465 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-68987) 8388608, degreeTerms% "01465 1;01467 -1;\
    05274 -1;05709 -1;06421 -1;06827 -1;08354 -1;08491 -1;09186 -1;09371 -1;09823 -1;10080 -1;1043\
    5 -1;10755 -1;11084 -1;11309 -1;11489 -1;11644 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01467 P002.0776;05274 P002.0816;05709 P002.0786;06421 P002.0800;06827 R003.1005;08354 P002.080\
    8;08491 P002.0788;09186 P002.0801;09371 P002.0789;09823 P002.0812;10080 P002.0794;10435 P002.0\
    804;10755 P002.0795;11084 P002.0810;11309 P002.0796;11489 P002.0805;11644 P002.0797"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01465 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-339013) 33554432, degreeTerms% "01465 1;01474 \
    -1;04262 -1;04379 -1;06421 -1;06827 -1;06412 -1;06819 -1;09186 -1;09371 -1;07638 -1;07886 -1;1\
    0435 -1;10755 -1;10419 -1;10739 -1;11489 -1;11644 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01474 P002.0776;04262 P002.0798;04379 R003.1004;06412 P002.0799;06819 P002.0785;06421 P002.080\
    0;06827 R003.1005;09186 P002.0801;09371 P002.0789;07638 P002.0802;07886 P002.0791;10419 P002.0\
    803;10739 P002.0793;10435 P002.0804;10755 P002.0795;11489 P002.0805;11644 P002.0797"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01465 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-90909) 67108864, degreeTerms% "01465 1;01470 -\
    1;05223 -1;05695 -1;08354 -1;08491 -1;06412 -1;06819 -1;09186 -1;09371 -1;09807 -1;10064 -1;11\
    084 -1;11309 -1;10419 -1;10739 -1;11489 -1;11644 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01470 P002.0776;05223 P002.0807;05695 P002.0784;06412 P002.0799;06819 P002.0785;08354 P002.080\
    8;08491 P002.0788;09186 P002.0801;09371 P002.0789;09807 P002.0809;10064 P002.0792;10419 P002.0\
    803;10739 P002.0793;11084 P002.0810;11309 P002.0796;11489 P002.0805;11644 P002.0797"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01465 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-960307) 33554432, degreeTerms% "01465 1;01466 \
    -1;07110 -1;07309 -1;09823 -1;10080 -1;07638 -1;07886 -1;10435 -1;10755 -1;09807 -1;10064 -1;1\
    1084 -1;11309 -1;10419 -1;10739 -1;11489 -1;11644 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01466 P002.0776;07110 P002.0811;07309 P002.0790;07638 P002.0802;07886 P002.0791;09807 P002.080\
    9;10064 P002.0792;10419 P002.0803;10739 P002.0793;09823 P002.0812;10080 P002.0794;10435 P002.0\
    804;10755 P002.0795;11084 P002.0810;11309 P002.0796;11489 P002.0805;11644 P002.0797"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05269 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1262631) 67108864, degreeTerms% "05269 1;0\
    5275 -1;16312 -1;16979 -1;17082 -1;18569 -1;18165 -1;18894 -1;21998 -1;22622 -1;18301 -1;2\
    2274 -1;19227 -1;22845 -1;25706 -1;25932 -1;26229 -1;26929 -1;24198 -1;24259 -1;24805 -1;2\
    6484 -1;26577 -1;26698 -1;28212 -1;28977 -1;27567 -1;28380 -1;27881 -1;29048 -1;29183 -1;2\
    9327 -1;29471 -1;29640 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05275 R002.0936;16312 R002.0937;16979 R002.0938;17082 R002.0939;18569 R002.0940;18165 R002.094\
    1;18894 R002.0942;21998 R002.0943;22622 R002.0944;18301 R002.0945;22274 R002.0946;19227 R002.0\
    947;22845 R002.0948;25706 R002.0949;25932 R002.0950;26229 R002.0951;26929 R002.0952;24198 R002\
    .0953;24259 R002.0954;24805 R002.0955;26484 R002.0956;26577 R002.0957;26698 R002.0958;28212 R0\
    02.0959;28977 R003.0960;27567 R003.0961;28380 R003.0962;27881 R003.0963;29048 R003.0964;29183 \
    R003.0965;29327 R003.0966;29471 R003.0967;29640 R003.0968"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05269 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (136115) 67108864, degreeTerms% "05269 1;05274 -\
    1;16457 -1;16979 -1;18412 -1;18569 -1;18498 -1;18894 -1;22554 -1;22622 -1;22110 -1;22274 -1;22\
    756 -1;22845 -1;25876 -1;25932 -1;26851 -1;26929 -1;22266 -1;24259 -1;25819 -1;26484 -1;26142 \
    -1;26698 -1;28931 -1;28977 -1;28314 -1;28380 -1;29005 -1;29048 -1;29249 -1;29327 -1;29549 -1;2\
    9640 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05274 R002.0936;16457 R003.0969;16979 R002.0938;18412 R003.0970;18569 R002.0940;18498 R003.097\
    1;18894 R002.0942;22554 R003.0972;22622 R002.0944;22110 R003.0973;22274 R002.0946;22756 R003.0\
    974;22845 R002.0948;25876 R003.0975;25932 R002.0950;26851 R003.0976;26929 R002.0952;22266 R003\
    .0977;24259 R002.0954;25819 R003.0978;26484 R002.0956;26142 R003.0979;26698 R002.0958;28931 R0\
    03.0980;28977 R003.0960;28314 R003.0981;28380 R003.0962;29005 R003.0982;29048 R003.0964;29249 \
    R003.0983;29327 R003.0966;29549 R003.0984;29640 R003.0968"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05269 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (109311) 8388608, degreeTerms% "05269 1;0527\
    3 -1;16877 -1;17082 -1;18412 -1;18569 -1;21868 -1;21998 -1;22554 -1;22622 -1;19055 -1;1922\
    7 -1;22756 -1;22845 -1;26163 -1;26229 -1;26851 -1;26929 -1;24651 -1;24805 -1;25819 -1;2648\
    4 -1;28146 -1;28212 -1;28931 -1;28977 -1;27815 -1;27881 -1;29005 -1;29048 -1;29393 -1;2947\
    1 -1;29549 -1;29640 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05273 R002.0936;16877 R003.0985;17082 R002.0939;18412 R003.0970;18569 R002.0940;21868 R003.098\
    6;21998 R002.0943;22554 R003.0972;22622 R002.0944;19055 R003.0987;19227 R002.0947;22756 R003.0\
    974;22845 R002.0948;26163 R003.0988;26229 R002.0951;26851 R003.0976;26929 R002.0952;24651 R003\
    .0989;24805 R002.0955;25819 R003.0978;26484 R002.0956;28146 R003.0990;28212 R002.0959;28931 R0\
    03.0980;28977 R003.0960;27815 R003.0991;27881 R003.0963;29005 R003.0982;29048 R003.0964;29393 \
    R003.0992;29471 R003.0967;29549 R003.0984;29640 R003.0968"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 2 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7,
    row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows05376
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05392


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05269 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-412169) 33554432, degreeTerms% "05269 1;05272 -\
    1;17944 -1;18165 -1;18498 -1;18894 -1;21868 -1;21998 -1;22554 -1;22622 -1;25670 -1;25706 -1;25\
    876 -1;25932 -1;26163 -1;26229 -1;26851 -1;26929 -1;26008 -1;26577 -1;26142 -1;26698 -1;28146 \
    -1;28212 -1;28931 -1;28977 -1;29117 -1;29183 -1;29249 -1;29327 -1;29393 -1;29471 -1;29549 -1;2\
    9640 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05272 R002.0936;17944 R003.1008;18165 R002.0941;18498 R003.0971;18894 R002.0942;21868 R003.098\
    6;21998 R002.0943;22554 R003.0972;22622 R002.0944;25670 R003.1009;25706 R002.0949;25876 R003.0\
    975;25932 R002.0950;26163 R003.0988;26229 R002.0951;26851 R003.0976;26929 R002.0952;26008 R003\
    .0995;26577 R002.0957;26142 R003.0979;26698 R002.0958;28146 R003.0990;28212 R002.0959;28931 R0\
    03.0980;28977 R003.0960;29117 R003.0996;29183 R003.0965;29249 R003.0983;29327 R003.0966;29393 \
    R003.0992;29471 R003.0967;29549 R003.0984;29640 R003.0968"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05269 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-3487) 262144, degreeTerms% "05269 1;05271 -1;18\
    121 -1;18301 -1;22110 -1;22274 -1;19055 -1;19227 -1;22756 -1;22845 -1;25670 -1;25706 -1;25876 \
    -1;25932 -1;26163 -1;26229 -1;26851 -1;26929 -1;27512 -1;27567 -1;28314 -1;28380 -1;27815 -1;2\
    7881 -1;29005 -1;29048 -1;29117 -1;29183 -1;29249 -1;29327 -1;29393 -1;29471 -1;29549 -1;2964\
    0 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05271 R002.0936;18121 R003.0997;18301 R002.0945;22110 R003.0973;22274 R002.0946;19055 R003.098\
    7;19227 R002.0947;22756 R003.0974;22845 R002.0948;25670 R003.1009;25706 R002.0949;25876 R003.0\
    975;25932 R002.0950;26163 R003.0988;26229 R002.0951;26851 R003.0976;26929 R002.0952;27512 R003\
    .0998;27567 R003.0961;28314 R003.0981;28380 R003.0962;27815 R003.0991;27881 R003.0963;29005 R0\
    03.0982;29048 R003.0964;29117 R003.0996;29183 R003.0965;29249 R003.0983;29327 R003.0966;29393 \
    R003.0992;29471 R003.0967;29549 R003.0984;29640 R003.0968"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05269 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1052323) 67108864, degreeTerms% "05269 1;05\
    270 -1;21853 -1;24198 -1;22266 -1;24259 -1;24651 -1;24805 -1;25819 -1;26484 -1;26008 -1;26\
    577 -1;26142 -1;26698 -1;28146 -1;28212 -1;28931 -1;28977 -1;27512 -1;27567 -1;28314 -1;28\
    380 -1;27815 -1;27881 -1;29005 -1;29048 -1;29117 -1;29183 -1;29249 -1;29327 -1;29393 -1;29\
    471 -1;29549 -1;29640 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05270 R002.0936;21853 R003.0999;24198 R002.0953;22266 R003.0977;24259 R002.0954;24651 R003.098\
    9;24805 R002.0955;25819 R003.0978;26484 R002.0956;26008 R003.0995;26577 R002.0957;26142 R003.0\
    979;26698 R002.0958;28146 R003.0990;28212 R002.0959;28931 R003.0980;28977 R003.0960;27512 R003\
    .0998;27567 R003.0961;28314 R003.0981;28380 R003.0962;27815 R003.0991;27881 R003.0963;29005 R0\
    03.0982;29048 R003.0964;29117 R003.0996;29183 R003.0965;29249 R003.0983;29327 R003.0966;29393 \
    R003.0992;29471 R003.0967;29549 R003.0984;29640 R003.0968"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01486 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (50583) 67108864, degreeTerms% "01486 1;01496 -1;\
    04141 -1;05716 -1;04385 -1;06833 -1;05714 -1;08496 -1;06832 -1;09378 -1;07303 -1;10073 -1;0788\
    0 -1;10748 -1;10071 -1;11316 -1;10746 -1;11651 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01496 P002.0776;04141 P002.0782;04385 R003.1004;05714 P002.0784;06832 P002.0785;05716 P002.078\
    6;06833 R003.1005;08496 P002.0788;09378 P002.0789;07303 P002.0790;07880 P002.0791;10071 P002.0\
    792;10746 P002.0793;10073 P002.0794;10748 P002.0795;11316 P002.0796;11651 P002.0797"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01486 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (14403) 16777216, degreeTerms% "01486 1;01488 -1;\
    05281 -1;05716 -1;06428 -1;06833 -1;08402 -1;08496 -1;09193 -1;09378 -1;09816 -1;10073 -1;1042\
    8 -1;10748 -1;11091 -1;11316 -1;11496 -1;11651 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01488 P002.0776;05281 P002.0816;05716 P002.0786;06428 P002.0800;06833 R003.1005;08402 P002.080\
    8;08496 P002.0788;09193 P002.0801;09378 P002.0789;09816 P002.0812;10073 P002.0794;10428 P002.0\
    804;10748 P002.0795;11091 P002.0810;11316 P002.0796;11496 P002.0805;11651 P002.0797"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01486 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-104957) 8388608, degreeTerms% "01486 1;0149\
    2 -1;04269 -1;04385 -1;06428 -1;06833 -1;06426 -1;06832 -1;09193 -1;09378 -1;07632 -1;0788\
    0 -1;10428 -1;10748 -1;10426 -1;10746 -1;11496 -1;11651 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01492 P002.0776;04269 P002.0798;04385 R003.1004;06426 P002.0799;06832 P002.0785;06428 P002.080\
    0;06833 R003.1005;09193 P002.0801;09378 P002.0789;07632 P002.0802;07880 P002.0791;10426 P002.0\
    803;10746 P002.0793;10428 P002.0804;10748 P002.0795;11496 P002.0805;11651 P002.0797"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01486 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-773241) 67108864, degreeTerms% "01486 1;01489 -\
    1;05279 -1;05714 -1;08402 -1;08496 -1;06426 -1;06832 -1;09193 -1;09378 -1;09814 -1;10071 -1;11\
    091 -1;11316 -1;10426 -1;10746 -1;11496 -1;11651 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01489 P002.0776;05279 P002.0807;05714 P002.0784;06426 P002.0799;06832 P002.0785;08402 P002.080\
    8;08496 P002.0788;09193 P002.0801;09378 P002.0789;09814 P002.0809;10071 P002.0792;10426 P002.0\
    803;10746 P002.0793;11091 P002.0810;11316 P002.0796;11496 P002.0805;11651 P002.0797"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01486 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-712295) 67108864, degreeTerms% "01486 1;01487 -\
    1;07104 -1;07303 -1;09816 -1;10073 -1;07632 -1;07880 -1;10428 -1;10748 -1;09814 -1;10071 -1;11\
    091 -1;11316 -1;10426 -1;10746 -1;11496 -1;11651 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01487 P002.0776;07104 P002.0811;07303 P002.0790;07632 P002.0802;07880 P002.0791;09814 P002.080\
    9;10071 P002.0792;10426 P002.0803;10746 P002.0793;09816 P002.0812;10073 P002.0794;10428 P002.0\
    804;10748 P002.0795;11091 P002.0810;11316 P002.0796;11496 P002.0805;11651 P002.0797"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05276 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (529121) 33554432, degreeTerms% "05276 1;0528\
    2 -1;16313 -1;16981 -1;17083 -1;18570 -1;18174 -1;18901 -1;21999 -1;22623 -1;18302 -1;2227\
    5 -1;19228 -1;22846 -1;25707 -1;25933 -1;26230 -1;26930 -1;24197 -1;24258 -1;24804 -1;2648\
    3 -1;26583 -1;26704 -1;28213 -1;28978 -1;27568 -1;28381 -1;27882 -1;29049 -1;29184 -1;2932\
    8 -1;29472 -1;29641 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05282 R002.0936;16313 R002.0937;16981 R002.0938;17083 R002.0939;18570 R002.0940;18174 R002.094\
    1;18901 R002.0942;21999 R002.0943;22623 R002.0944;18302 R002.0945;22275 R002.0946;19228 R002.0\
    947;22846 R002.0948;25707 R003.1006;25933 R003.1007;26230 R002.0951;26930 R002.0952;24197 R002\
    .0953;24258 R002.0954;24804 R002.0955;26483 R002.0956;26583 R002.0957;26704 R002.0958;28213 R0\
    02.0959;28978 R003.0960;27568 R003.0961;28381 R003.0962;27882 R003.0963;29049 R003.0964;29184 \
    R003.0965;29328 R003.0966;29472 R003.0967;29641 R003.0968"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05276 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-693747) 67108864, degreeTerms% "05276 1;05281 -\
    1;16458 -1;16981 -1;18413 -1;18570 -1;18503 -1;18901 -1;22555 -1;22623 -1;22111 -1;22275 -1;22\
    757 -1;22846 -1;25885 -1;25933 -1;26852 -1;26930 -1;22258 -1;24258 -1;25818 -1;26483 -1;26147 \
    -1;26704 -1;28932 -1;28978 -1;28315 -1;28381 -1;29006 -1;29049 -1;29250 -1;29328 -1;29550 -1;2\
    9641 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05281 R002.0936;16458 R003.0969;16981 R002.0938;18413 R003.0970;18570 R002.0940;18503 R003.097\
    1;18901 R002.0942;22555 R003.0972;22623 R002.0944;22111 R003.0973;22275 R002.0946;22757 R003.0\
    974;22846 R002.0948;25885 R003.0975;25933 R003.1007;26852 R003.0976;26930 R002.0952;22258 R003\
    .0977;24258 R002.0954;25818 R003.0978;26483 R002.0956;26147 R003.0979;26704 R002.0958;28932 R0\
    03.0980;28978 R003.0960;28315 R003.0981;28381 R003.0962;29006 R003.0982;29049 R003.0964;29250 \
    R003.0983;29328 R003.0966;29550 R003.0984;29641 R003.0968"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05276 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (67425) 8388608, degreeTerms% "05276 1;0528\
    0 -1;16878 -1;17083 -1;18413 -1;18570 -1;21869 -1;21999 -1;22555 -1;22623 -1;19056 -1;1922\
    8 -1;22757 -1;22846 -1;26164 -1;26230 -1;26852 -1;26930 -1;24650 -1;24804 -1;25818 -1;2648\
    3 -1;28147 -1;28213 -1;28932 -1;28978 -1;27816 -1;27882 -1;29006 -1;29049 -1;29394 -1;2947\
    2 -1;29550 -1;29641 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05280 R002.0936;16878 R003.0985;17083 R002.0939;18413 R003.0970;18570 R002.0940;21869 R003.098\
    6;21999 R002.0943;22555 R003.0972;22623 R002.0944;19056 R003.0987;19228 R002.0947;22757 R003.0\
    974;22846 R002.0948;26164 R003.0988;26230 R002.0951;26852 R003.0976;26930 R002.0952;24650 R003\
    .0989;24804 R002.0955;25818 R003.0978;26483 R002.0956;28147 R003.0990;28213 R002.0959;28932 R0\
    03.0980;28978 R003.0960;27816 R003.0991;27882 R003.0963;29006 R003.0982;29049 R003.0964;29394 \
    R003.0992;29472 R003.0967;29550 R003.0984;29641 R003.0968"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05276 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-122557) 8388608, degreeTerms% "05276 1;05279 -\
    1;17951 -1;18174 -1;18503 -1;18901 -1;21869 -1;21999 -1;22555 -1;22623 -1;25678 -1;25707 -1;25\
    885 -1;25933 -1;26164 -1;26230 -1;26852 -1;26930 -1;26013 -1;26583 -1;26147 -1;26704 -1;28147 \
    -1;28213 -1;28932 -1;28978 -1;29118 -1;29184 -1;29250 -1;29328 -1;29394 -1;29472 -1;29550 -1;2\
    9641 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05279 R002.0936;17951 R003.0993;18174 R002.0941;18503 R003.0971;18901 R002.0942;21869 R003.098\
    6;21999 R002.0943;22555 R003.0972;22623 R002.0944;25678 R003.0994;25707 R003.1006;25885 R003.0\
    975;25933 R003.1007;26164 R003.0988;26230 R002.0951;26852 R003.0976;26930 R002.0952;26013 R003\
    .0995;26583 R002.0957;26147 R003.0979;26704 R002.0958;28147 R003.0990;28213 R002.0959;28932 R0\
    03.0980;28978 R003.0960;29118 R003.0996;29184 R003.0965;29250 R003.0983;29328 R003.0966;29394 \
    R003.0992;29472 R003.0967;29550 R003.0984;29641 R003.0968"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05276 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-80239) 8388608, degreeTerms% "05276 1;0527\
    8 -1;18122 -1;18302 -1;22111 -1;22275 -1;19056 -1;19228 -1;22757 -1;22846 -1;25678 -1;2570\
    7 -1;25885 -1;25933 -1;26164 -1;26230 -1;26852 -1;26930 -1;27513 -1;27568 -1;28315 -1;2838\
    1 -1;27816 -1;27882 -1;29006 -1;29049 -1;29118 -1;29184 -1;29250 -1;29328 -1;29394 -1;2947\
    2 -1;29550 -1;29641 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05278 R002.0936;18122 R003.0997;18302 R002.0945;22111 R003.0973;22275 R002.0946;19056 R003.098\
    7;19228 R002.0947;22757 R003.0974;22846 R002.0948;25678 R003.0994;25707 R003.1006;25885 R003.0\
    975;25933 R003.1007;26164 R003.0988;26230 R002.0951;26852 R003.0976;26930 R002.0952;27513 R003\
    .0998;27568 R003.0961;28315 R003.0981;28381 R003.0962;27816 R003.0991;27882 R003.0963;29006 R0\
    03.0982;29049 R003.0964;29118 R003.0996;29184 R003.0965;29250 R003.0983;29328 R003.0966;29394 \
    R003.0992;29472 R003.0967;29550 R003.0984;29641 R003.0968"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05276 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-179015) 67108864, degreeTerms% "05276 1;05\
    277 -1;21845 -1;24197 -1;22258 -1;24258 -1;24650 -1;24804 -1;25818 -1;26483 -1;26013 -1;26\
    583 -1;26147 -1;26704 -1;28147 -1;28213 -1;28932 -1;28978 -1;27513 -1;27568 -1;28315 -1;28\
    381 -1;27816 -1;27882 -1;29006 -1;29049 -1;29118 -1;29184 -1;29250 -1;29328 -1;29394 -1;29\
    472 -1;29550 -1;29641 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05277 R002.0936;21845 R003.0999;24197 R002.0953;22258 R003.0977;24258 R002.0954;24650 R003.098\
    9;24804 R002.0955;25818 R003.0978;26483 R002.0956;26013 R003.0995;26583 R002.0957;26147 R003.0\
    979;26704 R002.0958;28147 R003.0990;28213 R002.0959;28932 R003.0980;28978 R003.0960;27513 R003\
    .0998;27568 R003.0961;28315 R003.0981;28381 R003.0962;27816 R003.0991;27882 R003.0963;29006 R0\
    03.0982;29049 R003.0964;29118 R003.0996;29184 R003.0965;29250 R003.0983;29328 R003.0966;29394 \
    R003.0992;29472 R003.0967;29550 R003.0984;29641 R003.0968"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00553 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-143321) 33554432, degreeTerms% "00553 1;00558 \
    -1;01517 -1;02879 -1;01768 -1;03299 -1;02898 -1;03578 -1;03315 -1;03677 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00558 P001.0478;01517 P002.0768;01768 P002.0769;02879 P002.0770;03299 P002.0771;02898 P002.077\
    2;03315 P002.0773;03578 P002.0774;03677 P002.0775"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00553 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-732593) 67108864, degreeTerms% "00553 1;00555 \
    -1;02104 -1;02879 -1;02814 -1;03299 -1;03214 -1;03578 -1;03556 -1;03677 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00555 P001.0478;02104 P002.0780;02814 P002.0777;02879 P002.0770;03299 P002.0771;03214 P002.078\
    1;03556 P002.0813;03578 P002.0774;03677 P002.0775"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 2 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7,
    row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows05392
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05408


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00553 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-299299) 16777216, degreeTerms% "00553 1;00568 -\
    1;01475 -1;01768 -1;02814 -1;03299 -1;02851 -1;03315 -1;03556 -1;03677 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00568 P001.0478;01475 P002.0776;01768 P002.0769;02814 P002.0777;03299 P002.0771;02851 P002.077\
    8;03315 P002.0773;03556 P002.0813;03677 P002.0775"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00553 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-8665685) 67108864, degreeTerms% "00553 1;00554 \
    -1;02226 -1;02898 -1;03214 -1;03578 -1;02851 -1;03315 -1;03556 -1;03677 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00554 P001.0478;02226 P002.0814;02851 P002.0778;02898 P002.0772;03315 P002.0773;03214 P002.078\
    1;03556 P002.0813;03578 P002.0774;03677 P002.0775"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02092 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-295307) 67108864, degreeTerms% "02092 1;02095 -\
    1;05289 -1;06485 -1;07483 -1;08939 -1;08738 -1;09249 -1;12039 -1;12159 -1;09833 -1;12620 -1;10\
    981 -1;13399 -1;13556 -1;13759 -1;13988 -1;14264 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02095 P003.0966;05289 P003.0991;06485 P003.0969;07483 P003.0984;08939 P003.0970;08738 P003.099\
    2;09249 P003.0973;12039 P003.0986;12159 P003.0974;09833 P003.0993;12620 P003.1002;10981 P003.0\
    988;13399 P003.0978;13556 P003.0994;13759 P003.0981;13988 P003.0990;14264 P003.0982"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02092 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-160029) 8388608, degreeTerms% "02092 1;0210\
    4 -1;04581 -1;06485 -1;06435 -1;08939 -1;06706 -1;09249 -1;09206 -1;12159 -1;12392 -1;1262\
    0 -1;12598 -1;13399 -1;12924 -1;13759 -1;13710 -1;14264 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02104 P003.0966;04581 P003.0967;06435 P003.0968;06485 P003.0969;08939 P003.0970;06706 P003.097\
    1;09206 P003.0972;09249 P003.0973;12159 P003.0974;12392 P003.0975;12598 P003.0976;12620 P003.1\
    002;13399 P003.0978;12924 P003.0979;13710 P003.0980;13759 P003.0981;14264 P003.0982"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02092 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (87813) 67108864, degreeTerms% "02092 1;02099 -1;\
    05224 -1;07483 -1;06435 -1;08939 -1;08687 -1;12039 -1;09206 -1;12159 -1;09811 -1;10981 -1;1259\
    8 -1;13399 -1;13507 -1;13988 -1;13710 -1;14264 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02099 P003.0966;05224 P003.0983;06435 P003.0968;07483 P003.0984;08939 P003.0970;08687 P003.098\
    5;09206 P003.0972;12039 P003.0986;12159 P003.0974;09811 P003.0987;12598 P003.0976;10981 P003.0\
    988;13399 P003.0978;13507 P003.0989;13710 P003.0980;13988 P003.0990;14264 P003.0982"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02092 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-133891) 33554432, degreeTerms% "02092 1;02094 -\
    1;05860 -1;08738 -1;06706 -1;09249 -1;08687 -1;12039 -1;09206 -1;12159 -1;12791 -1;13556 -1;12\
    924 -1;13759 -1;13507 -1;13988 -1;13710 -1;14264 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02094 P003.0966;05860 P003.0995;06706 P003.0971;08687 P003.0985;09206 P003.0972;08738 P003.099\
    2;09249 P003.0973;12039 P003.0986;12159 P003.0974;12791 P003.0996;12924 P003.0979;13507 P003.0\
    989;13710 P003.0980;13556 P003.0994;13759 P003.0981;13988 P003.0990;14264 P003.0982"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02092 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-21385) 8388608, degreeTerms% "02092 1;02093 -1;\
    08606 -1;09833 -1;12392 -1;12620 -1;09811 -1;10981 -1;12598 -1;13399 -1;12791 -1;13556 -1;1292\
    4 -1;13759 -1;13507 -1;13988 -1;13710 -1;14264 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02093 P003.0966;08606 P003.0997;12392 P003.0975;09811 P003.0987;12598 P003.0976;09833 P003.099\
    3;12620 P003.1002;10981 P003.0988;13399 P003.0978;12791 P003.0996;12924 P003.0979;13507 P003.0\
    989;13710 P003.0980;13556 P003.0994;13759 P003.0981;13988 P003.0990;14264 P003.0982"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01505 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-683977) 33554432, degreeTerms% "01505 1;01517 -\
    1;04147 -1;05723 -1;04391 -1;06840 -1;05728 -1;08503 -1;06845 -1;09391 -1;07316 -1;10087 -1;07\
    900 -1;10769 -1;10092 -1;11336 -1;10774 -1;11676 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01517 P002.0776;04147 P002.0782;04391 P002.0783;05723 P002.0784;06840 P002.0785;05728 P002.078\
    6;06845 P002.0787;08503 P002.0788;09391 P002.0789;07316 P002.0790;07900 P002.0791;10087 P002.0\
    792;10769 P002.0793;10092 P002.0794;10774 P002.0795;11336 P002.0796;11676 P002.0797"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01505 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-901467) 67108864, degreeTerms% "01505 1;01508 -\
    1;05288 -1;05723 -1;06435 -1;06840 -1;08409 -1;08503 -1;09206 -1;09391 -1;09830 -1;10087 -1;10\
    449 -1;10769 -1;11111 -1;11336 -1;11521 -1;11676 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01508 P002.0776;05288 P002.0807;05723 P002.0784;06435 P002.0799;06840 P002.0785;08409 P002.080\
    8;08503 P002.0788;09206 P002.0801;09391 P002.0789;09830 P002.0809;10087 P002.0792;10449 P002.0\
    803;10769 P002.0793;11111 P002.0810;11336 P002.0796;11521 P002.0805;11676 P002.0797"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01505 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (56941) 4194304, degreeTerms% "01505 1;01512 -1;0\
    4263 -1;04391 -1;06435 -1;06840 -1;06447 -1;06845 -1;09206 -1;09391 -1;07639 -1;07900 -1;1044\
    9 -1;10769 -1;10454 -1;10774 -1;11521 -1;11676 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01512 P002.0776;04263 P002.0818;04391 P002.0783;06435 P002.0799;06840 P002.0785;06447 P002.080\
    0;06845 P002.0787;09206 P002.0801;09391 P002.0789;07639 P002.0819;07900 P002.0791;10449 P002.0\
    803;10769 P002.0793;10454 P002.0804;10774 P002.0795;11521 P002.0805;11676 P002.0797"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01505 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (141223) 8388608, degreeTerms% "01505 1;0150\
    7 -1;05300 -1;05728 -1;08409 -1;08503 -1;06447 -1;06845 -1;09206 -1;09391 -1;09835 -1;1009\
    2 -1;11111 -1;11336 -1;10454 -1;10774 -1;11521 -1;11676 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01507 P002.0776;05300 P002.0816;05728 P002.0786;06447 P002.0800;06845 P002.0787;08409 P002.080\
    8;08503 P002.0788;09206 P002.0801;09391 P002.0789;09835 P002.0812;10092 P002.0794;10454 P002.0\
    804;10774 P002.0795;11111 P002.0810;11336 P002.0796;11521 P002.0805;11676 P002.0797"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01505 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-155249) 67108864, degreeTerms% "01505 1;01506 \
    -1;07118 -1;07316 -1;09830 -1;10087 -1;07639 -1;07900 -1;10449 -1;10769 -1;09835 -1;10092 -1;1\
    1111 -1;11336 -1;10454 -1;10774 -1;11521 -1;11676 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01506 P002.0776;07118 P002.0811;07316 P002.0790;07639 P002.0819;07900 P002.0791;09830 P002.080\
    9;10087 P002.0792;10449 P002.0803;10769 P002.0793;09835 P002.0812;10092 P002.0794;10454 P002.0\
    804;10774 P002.0795;11111 P002.0810;11336 P002.0796;11521 P002.0805;11676 P002.0797"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05283 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (7551) 8388608, degreeTerms% "05283 1;05289 \
    -1;16314 -1;16982 -1;17084 -1;18571 -1;18175 -1;18902 -1;22000 -1;22624 -1;18303 -1;22276 \
    -1;19229 -1;22847 -1;25710 -1;25937 -1;26234 -1;26935 -1;24185 -1;24246 -1;24806 -1;26469 \
    -1;26556 -1;26677 -1;28217 -1;28982 -1;27571 -1;28385 -1;27886 -1;29054 -1;29185 -1;29329 \
    -1;29473 -1;29642 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05289 R002.0936;16314 R002.0937;16982 R002.0938;17084 R002.0939;18571 R002.0940;18175 R002.094\
    1;18902 R002.0942;22000 R002.0943;22624 R002.0944;18303 R002.0945;22276 R002.0946;19229 R002.0\
    947;22847 R002.0948;25710 R003.1006;25937 R003.1007;26234 R002.0951;26935 R002.0952;24185 R002\
    .0953;24246 R002.0954;24806 R002.0955;26469 R002.0956;26556 R002.0957;26677 R002.0958;28217 R0\
    02.0959;28982 R003.0960;27571 R003.0961;28385 R003.0962;27886 R003.0963;29054 R003.0964;29185 \
    R003.0965;29329 R003.0966;29473 R003.0967;29642 R003.0968"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05283 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-146451) 33554432, degreeTerms% "05283 1;05\
    288 -1;16446 -1;16982 -1;18414 -1;18571 -1;18480 -1;18902 -1;22556 -1;22624 -1;22112 -1;22\
    276 -1;22758 -1;22847 -1;25887 -1;25937 -1;26857 -1;26935 -1;22240 -1;24246 -1;25796 -1;26\
    469 -1;26129 -1;26677 -1;28936 -1;28982 -1;28319 -1;28385 -1;29011 -1;29054 -1;29251 -1;29\
    329 -1;29551 -1;29642 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05288 R002.0936;16446 R003.0969;16982 R002.0938;18414 R003.0970;18571 R002.0940;18480 R003.097\
    1;18902 R002.0942;22556 R003.0972;22624 R002.0944;22112 R003.0973;22276 R002.0946;22758 R003.0\
    974;22847 R002.0948;25887 R003.0975;25937 R003.1007;26857 R003.0976;26935 R002.0952;22240 R003\
    .0977;24246 R002.0954;25796 R003.0978;26469 R002.0956;26129 R003.0979;26677 R002.0958;28936 R0\
    03.0980;28982 R003.0960;28319 R003.0981;28385 R003.0962;29011 R003.0982;29054 R003.0964;29251 \
    R003.0983;29329 R003.0966;29551 R003.0984;29642 R003.0968"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05283 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-100811) 33554432, degreeTerms% "05283 1;05\
    287 -1;16876 -1;17084 -1;18414 -1;18571 -1;21870 -1;22000 -1;22556 -1;22624 -1;19057 -1;19\
    229 -1;22758 -1;22847 -1;26168 -1;26234 -1;26857 -1;26935 -1;24649 -1;24806 -1;25796 -1;26\
    469 -1;28151 -1;28217 -1;28936 -1;28982 -1;27820 -1;27886 -1;29011 -1;29054 -1;29395 -1;29\
    473 -1;29551 -1;29642 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05287 R002.0936;16876 R003.1010;17084 R002.0939;18414 R003.0970;18571 R002.0940;21870 R003.098\
    6;22000 R002.0943;22556 R003.0972;22624 R002.0944;19057 R003.0987;19229 R002.0947;22758 R003.0\
    974;22847 R002.0948;26168 R003.0988;26234 R002.0951;26857 R003.0976;26935 R002.0952;24649 R003\
    .1011;24806 R002.0955;25796 R003.0978;26469 R002.0956;28151 R003.0990;28217 R002.0959;28936 R0\
    03.0980;28982 R003.0960;27820 R003.0991;27886 R003.0963;29011 R003.0982;29054 R003.0964;29395 \
    R003.0992;29473 R003.0967;29551 R003.0984;29642 R003.0968"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05283 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-912969) 67108864, degreeTerms% "05283 1;05\
    286 -1;17952 -1;18175 -1;18480 -1;18902 -1;21870 -1;22000 -1;22556 -1;22624 -1;25679 -1;25\
    710 -1;25887 -1;25937 -1;26168 -1;26234 -1;26857 -1;26935 -1;25995 -1;26556 -1;26129 -1;26\
    677 -1;28151 -1;28217 -1;28936 -1;28982 -1;29119 -1;29185 -1;29251 -1;29329 -1;29395 -1;29\
    473 -1;29551 -1;29642 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05286 R002.0936;17952 R003.0993;18175 R002.0941;18480 R003.0971;18902 R002.0942;21870 R003.098\
    6;22000 R002.0943;22556 R003.0972;22624 R002.0944;25679 R003.0994;25710 R003.1006;25887 R003.0\
    975;25937 R003.1007;26168 R003.0988;26234 R002.0951;26857 R003.0976;26935 R002.0952;25995 R003\
    .0995;26556 R002.0957;26129 R003.0979;26677 R002.0958;28151 R003.0990;28217 R002.0959;28936 R0\
    03.0980;28982 R003.0960;29119 R003.0996;29185 R003.0965;29251 R003.0983;29329 R003.0966;29395 \
    R003.0992;29473 R003.0967;29551 R003.0984;29642 R003.0968"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses15 row15 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 3 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7,
    row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows05408
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05424


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05283 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-277781) 67108864, degreeTerms% "05283 1;05285 -\
    1;18125 -1;18303 -1;22112 -1;22276 -1;19057 -1;19229 -1;22758 -1;22847 -1;25679 -1;25710 -1;25\
    887 -1;25937 -1;26168 -1;26234 -1;26857 -1;26935 -1;27516 -1;27571 -1;28319 -1;28385 -1;27820 \
    -1;27886 -1;29011 -1;29054 -1;29119 -1;29185 -1;29251 -1;29329 -1;29395 -1;29473 -1;29551 -1;2\
    9642 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05285 R002.0936;18125 R003.0997;18303 R002.0945;22112 R003.0973;22276 R002.0946;19057 R003.098\
    7;19229 R002.0947;22758 R003.0974;22847 R002.0948;25679 R003.0994;25710 R003.1006;25887 R003.0\
    975;25937 R003.1007;26168 R003.0988;26234 R002.0951;26857 R003.0976;26935 R002.0952;27516 R003\
    .0998;27571 R003.0961;28319 R003.0981;28385 R003.0962;27820 R003.0991;27886 R003.0963;29011 R0\
    03.0982;29054 R003.0964;29119 R003.0996;29185 R003.0965;29251 R003.0983;29329 R003.0966;29395 \
    R003.0992;29473 R003.0967;29551 R003.0984;29642 R003.0968"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05283 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-510561) 67108864, degreeTerms% "05283 1;05284 -\
    1;21834 -1;24185 -1;22240 -1;24246 -1;24649 -1;24806 -1;25796 -1;26469 -1;25995 -1;26556 -1;26\
    129 -1;26677 -1;28151 -1;28217 -1;28936 -1;28982 -1;27516 -1;27571 -1;28319 -1;28385 -1;27820 \
    -1;27886 -1;29011 -1;29054 -1;29119 -1;29185 -1;29251 -1;29329 -1;29395 -1;29473 -1;29551 -1;2\
    9642 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05284 R002.0936;21834 R003.0999;24185 R002.0953;22240 R003.0977;24246 R002.0954;24649 R003.101\
    1;24806 R002.0955;25796 R003.0978;26469 R002.0956;25995 R003.0995;26556 R002.0957;26129 R003.0\
    979;26677 R002.0958;28151 R003.0990;28217 R002.0959;28936 R003.0980;28982 R003.0960;27516 R003\
    .0998;27571 R003.0961;28319 R003.0981;28385 R003.0962;27820 R003.0991;27886 R003.0963;29011 R0\
    03.0982;29054 R003.0964;29119 R003.0996;29185 R003.0965;29251 R003.0983;29329 R003.0966;29395 \
    R003.0992;29473 R003.0967;29551 R003.0984;29642 R003.0968"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02171 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-956461) 67108864, degreeTerms% "02171 1;02174 -\
    1;05296 -1;06562 -1;07496 -1;09012 -1;08780 -1;09289 -1;12070 -1;12190 -1;09847 -1;12638 -1;10\
    994 -1;13415 -1;13589 -1;13792 -1;14015 -1;14291 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02174 P003.0966;05296 P003.0991;06562 P003.0969;07496 P003.0984;09012 P003.0970;08780 P003.099\
    2;09289 P003.0973;12070 P003.0986;12190 P003.0974;09847 P003.0993;12638 P003.1002;10994 P003.0\
    988;13415 P003.0978;13589 P003.0994;13792 P003.0981;14015 P003.0990;14291 P003.0982"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02171 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-268193) 33554432, degreeTerms% "02171 1;02179 -\
    1;04611 -1;06562 -1;06561 -1;09012 -1;06763 -1;09289 -1;09287 -1;12190 -1;12362 -1;12638 -1;12\
    637 -1;13415 -1;12956 -1;13792 -1;13790 -1;14291 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02179 P003.0966;04611 P003.0967;06561 P003.0968;06562 P003.0969;09012 P003.0970;06763 P003.097\
    1;09287 P003.0972;09289 P003.0973;12190 P003.0974;12362 P003.0975;12637 P003.0976;12638 P003.1\
    002;13415 P003.0978;12956 P003.0979;13790 P003.0980;13792 P003.0981;14291 P003.0982"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02171 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-2046863) 67108864, degreeTerms% "02171 1;02175 \
    -1;05294 -1;07496 -1;06561 -1;09012 -1;08778 -1;12070 -1;09287 -1;12190 -1;09846 -1;10994 -1;1\
    2637 -1;13415 -1;13587 -1;14015 -1;13790 -1;14291 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02175 P003.0966;05294 P003.0983;06561 P003.0968;07496 P003.0984;09012 P003.0970;08778 P003.098\
    5;09287 P003.0972;12070 P003.0986;12190 P003.0974;09846 P003.0987;12637 P003.0976;10994 P003.0\
    988;13415 P003.0978;13587 P003.0989;13790 P003.0980;14015 P003.0990;14291 P003.0982"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02171 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-3117087) 67108864, degreeTerms% "02171 1;02173 \
    -1;05877 -1;08780 -1;06763 -1;09289 -1;08778 -1;12070 -1;09287 -1;12190 -1;12814 -1;13589 -1;1\
    2956 -1;13792 -1;13587 -1;14015 -1;13790 -1;14291 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02173 P003.0966;05877 P003.0995;06763 P003.0971;08778 P003.0985;09287 P003.0972;08780 P003.099\
    2;09289 P003.0973;12070 P003.0986;12190 P003.0974;12814 P003.0996;12956 P003.0979;13587 P003.0\
    989;13790 P003.0980;13589 P003.0994;13792 P003.0981;14015 P003.0990;14291 P003.0982"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02171 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1630545) 67108864, degreeTerms% "02171 1;02172 \
    -1;08554 -1;09847 -1;12362 -1;12638 -1;09846 -1;10994 -1;12637 -1;13415 -1;12814 -1;13589 -1;1\
    2956 -1;13792 -1;13587 -1;14015 -1;13790 -1;14291 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02172 P003.0966;08554 P003.0997;12362 P003.0975;09846 P003.0987;12637 P003.0976;09847 P003.099\
    3;12638 P003.1002;10994 P003.0988;13415 P003.0978;12814 P003.0996;12956 P003.0979;13587 P003.0\
    989;13790 P003.0980;13589 P003.0994;13792 P003.0981;14015 P003.0990;14291 P003.0982"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05290 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-12861) 33554432, degreeTerms% "05290 1;0529\
    6 -1;16315 -1;16984 -1;17086 -1;18573 -1;18176 -1;18904 -1;22001 -1;22626 -1;18305 -1;2227\
    9 -1;19231 -1;22850 -1;25711 -1;25938 -1;26236 -1;26936 -1;24191 -1;24253 -1;24809 -1;2647\
    7 -1;26564 -1;26685 -1;28218 -1;28983 -1;27573 -1;28387 -1;27888 -1;29056 -1;29186 -1;2933\
    0 -1;29474 -1;29643 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05296 R002.0936;16315 R002.0937;16984 R002.0938;17086 R002.0939;18573 R002.0940;18176 R002.094\
    1;18904 R002.0942;22001 R002.0943;22626 R002.0944;18305 R002.0945;22279 R002.0946;19231 R002.0\
    947;22850 R002.0948;25711 R003.1006;25938 R003.1007;26236 R002.0951;26936 R002.0952;24191 R002\
    .0953;24253 R002.0954;24809 R002.0955;26477 R002.0956;26564 R002.0957;26685 R002.0958;28218 R0\
    02.0959;28983 R003.0960;27573 R003.0961;28387 R003.0962;27888 R003.0963;29056 R003.0964;29186 \
    R003.0965;29330 R003.0966;29474 R003.0967;29643 R003.0968"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05290 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (70521) 8388608, degreeTerms% "05290 1;05295 \
    -1;16452 -1;16984 -1;18416 -1;18573 -1;18493 -1;18904 -1;22558 -1;22626 -1;22114 -1;22279 \
    -1;22762 -1;22850 -1;25888 -1;25938 -1;26858 -1;26936 -1;22253 -1;24253 -1;25811 -1;26477 \
    -1;26136 -1;26685 -1;28937 -1;28983 -1;28321 -1;28387 -1;29013 -1;29056 -1;29252 -1;29330 \
    -1;29552 -1;29643 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05295 R002.0936;16452 R003.0969;16984 R002.0938;18416 R003.0970;18573 R002.0940;18493 R003.097\
    1;18904 R002.0942;22558 R003.0972;22626 R002.0944;22114 R003.0973;22279 R002.0946;22762 R003.0\
    974;22850 R002.0948;25888 R003.0975;25938 R003.1007;26858 R003.0976;26936 R002.0952;22253 R003\
    .0977;24253 R002.0954;25811 R003.0978;26477 R002.0956;26136 R003.0979;26685 R002.0958;28937 R0\
    03.0980;28983 R003.0960;28321 R003.0981;28387 R003.0962;29013 R003.0982;29056 R003.0964;29252 \
    R003.0983;29330 R003.0966;29552 R003.0984;29643 R003.0968"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05290 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-910779) 67108864, degreeTerms% "05290 1;05294 -\
    1;16879 -1;17086 -1;18416 -1;18573 -1;21871 -1;22001 -1;22558 -1;22626 -1;19060 -1;19231 -1;22\
    762 -1;22850 -1;26170 -1;26236 -1;26858 -1;26936 -1;24652 -1;24809 -1;25811 -1;26477 -1;28152 \
    -1;28218 -1;28937 -1;28983 -1;27822 -1;27888 -1;29013 -1;29056 -1;29396 -1;29474 -1;29552 -1;2\
    9643 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05294 R002.0936;16879 R003.0985;17086 R002.0939;18416 R003.0970;18573 R002.0940;21871 R003.098\
    6;22001 R002.0943;22558 R003.0972;22626 R002.0944;19060 R003.0987;19231 R002.0947;22762 R003.0\
    974;22850 R002.0948;26170 R003.0988;26236 R002.0951;26858 R003.0976;26936 R002.0952;24652 R003\
    .0989;24809 R002.0955;25811 R003.0978;26477 R002.0956;28152 R003.0990;28218 R002.0959;28937 R0\
    03.0980;28983 R003.0960;27822 R003.0991;27888 R003.0963;29013 R003.0982;29056 R003.0964;29396 \
    R003.0992;29474 R003.0967;29552 R003.0984;29643 R003.0968"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05290 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-41459) 16777216, degreeTerms% "05290 1;05293 -\
    1;17953 -1;18176 -1;18493 -1;18904 -1;21871 -1;22001 -1;22558 -1;22626 -1;25680 -1;25711 -1;25\
    888 -1;25938 -1;26170 -1;26236 -1;26858 -1;26936 -1;26002 -1;26564 -1;26136 -1;26685 -1;28152 \
    -1;28218 -1;28937 -1;28983 -1;29120 -1;29186 -1;29252 -1;29330 -1;29396 -1;29474 -1;29552 -1;2\
    9643 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05293 R002.0936;17953 R003.0993;18176 R002.0941;18493 R003.0971;18904 R002.0942;21871 R003.098\
    6;22001 R002.0943;22558 R003.0972;22626 R002.0944;25680 R003.0994;25711 R003.1006;25888 R003.0\
    975;25938 R003.1007;26170 R003.0988;26236 R002.0951;26858 R003.0976;26936 R002.0952;26002 R003\
    .0995;26564 R002.0957;26136 R003.0979;26685 R002.0958;28152 R003.0990;28218 R002.0959;28937 R0\
    03.0980;28983 R003.0960;29120 R003.0996;29186 R003.0965;29252 R003.0983;29330 R003.0966;29396 \
    R003.0992;29474 R003.0967;29552 R003.0984;29643 R003.0968"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05290 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-168209) 16777216, degreeTerms% "05290 1;05\
    292 -1;18123 -1;18305 -1;22114 -1;22279 -1;19060 -1;19231 -1;22762 -1;22850 -1;25680 -1;25\
    711 -1;25888 -1;25938 -1;26170 -1;26236 -1;26858 -1;26936 -1;27518 -1;27573 -1;28321 -1;28\
    387 -1;27822 -1;27888 -1;29013 -1;29056 -1;29120 -1;29186 -1;29252 -1;29330 -1;29396 -1;29\
    474 -1;29552 -1;29643 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05292 R002.0936;18123 R003.0997;18305 R002.0945;22114 R003.0973;22279 R002.0946;19060 R003.098\
    7;19231 R002.0947;22762 R003.0974;22850 R002.0948;25680 R003.0994;25711 R003.1006;25888 R003.0\
    975;25938 R003.1007;26170 R003.0988;26236 R002.0951;26858 R003.0976;26936 R002.0952;27518 R003\
    .0998;27573 R003.0961;28321 R003.0981;28387 R003.0962;27822 R003.0991;27888 R003.0963;29013 R0\
    03.0982;29056 R003.0964;29120 R003.0996;29186 R003.0965;29252 R003.0983;29330 R003.0966;29396 \
    R003.0992;29474 R003.0967;29552 R003.0984;29643 R003.0968"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05290 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (1019535) 67108864, degreeTerms% "05290 1;05\
    291 -1;21840 -1;24191 -1;22253 -1;24253 -1;24652 -1;24809 -1;25811 -1;26477 -1;26002 -1;26\
    564 -1;26136 -1;26685 -1;28152 -1;28218 -1;28937 -1;28983 -1;27518 -1;27573 -1;28321 -1;28\
    387 -1;27822 -1;27888 -1;29013 -1;29056 -1;29120 -1;29186 -1;29252 -1;29330 -1;29396 -1;29\
    474 -1;29552 -1;29643 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05291 R002.0936;21840 R003.0999;24191 R002.0953;22253 R003.0977;24253 R002.0954;24652 R003.098\
    9;24809 R002.0955;25811 R003.0978;26477 R002.0956;26002 R003.0995;26564 R002.0957;26136 R003.0\
    979;26685 R002.0958;28152 R003.0990;28218 R002.0959;28937 R003.0980;28983 R003.0960;27518 R003\
    .0998;27573 R003.0961;28321 R003.0981;28387 R003.0962;27822 R003.0991;27888 R003.0963;29013 R0\
    03.0982;29056 R003.0964;29120 R003.0996;29186 R003.0965;29252 R003.0983;29330 R003.0966;29396 \
    R003.0992;29474 R003.0967;29552 R003.0984;29643 R003.0968"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00551 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-81877) 8388608, degreeTerms% "00551 1;0055\
    7 -1;01516 -1;02900 -1;01767 -1;03316 -1;02877 -1;03577 -1;03297 -1;03676 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00557 P001.0478;01516 P002.0768;01767 P002.0909;02877 P002.0770;03297 P002.0771;02900 P002.077\
    2;03316 P003.1007;03577 P002.0774;03676 P002.0775"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00551 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-533429) 33554432, degreeTerms% "00551 1;00552 \
    -1;02236 -1;02900 -1;02853 -1;03316 -1;03209 -1;03577 -1;03555 -1;03676 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00552 P001.0478;02236 P002.0814;02853 P002.0778;02900 P002.0772;03316 P003.1007;03209 P002.078\
    1;03555 P002.0813;03577 P002.0774;03676 P002.0775"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00551 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-784347) 67108864, degreeTerms% "00551 1;00567 \
    -1;01474 -1;01767 -1;02853 -1;03316 -1;02812 -1;03297 -1;03555 -1;03676 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00567 P001.0478;01474 P002.0776;01767 P002.0909;02812 P002.0817;03297 P002.0771;02853 P002.077\
    8;03316 P003.1007;03555 P002.0813;03676 P002.0775"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 0 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7,
    row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows05424
end
end

/- ENReplay.Batches.Degree.B0085 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows05440


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00551 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-2923403) 67108864, degreeTerms% "00551 1;00554 \
    -1;02094 -1;02877 -1;03209 -1;03577 -1;02812 -1;03297 -1;03555 -1;03676 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00554 P001.0478;02094 P002.0780;02812 P002.0817;02877 P002.0770;03297 P002.0771;03209 P002.078\
    1;03555 P002.0813;03577 P002.0774;03676 P002.0775"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02224 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (270535) 33554432, degreeTerms% "02224 1;0222\
    7 -1;05303 -1;06611 -1;07490 -1;09045 -1;08857 -1;09336 -1;12093 -1;12214 -1;09840 -1;1262\
    7 -1;10987 -1;13405 -1;13615 -1;13818 -1;14034 -1;14310 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02227 P003.0966;05303 P003.0991;06611 P003.0969;07490 P003.0984;09045 P003.0970;08857 P003.099\
    2;09336 P003.0973;12093 P003.0986;12214 P003.0974;09840 P003.0993;12627 P003.1002;10987 P003.0\
    988;13405 P003.0978;13615 P003.1011;13818 P003.1009;14034 P003.0990;14310 P003.0982"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02224 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-361603) 67108864, degreeTerms% "02224 1;02236 -\
    1;04628 -1;06611 -1;06596 -1;09045 -1;06789 -1;09336 -1;09307 -1;12214 -1;12431 -1;12627 -1;12\
    612 -1;13405 -1;13019 -1;13818 -1;13811 -1;14310 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02236 P003.0966;04628 P003.0967;06596 P003.0968;06611 P003.0969;09045 P003.0970;06789 P003.097\
    1;09307 P003.0972;09336 P003.0973;12214 P003.0974;12431 P003.0975;12612 P003.0976;12627 P003.1\
    002;13405 P003.0978;13019 P003.0979;13811 P003.0980;13818 P003.1009;14310 P003.0982"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02224 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (1080469) 67108864, degreeTerms% "02224 1;02231 -\
    1;05273 -1;07490 -1;06596 -1;09045 -1;08813 -1;12093 -1;09307 -1;12214 -1;09825 -1;10987 -1;12\
    612 -1;13405 -1;13608 -1;14034 -1;13811 -1;14310 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02231 P003.0966;05273 P003.0983;06596 P003.0968;07490 P003.0984;09045 P003.0970;08813 P003.098\
    5;09307 P003.0972;12093 P003.0986;12214 P003.0974;09825 P003.0987;12612 P003.0976;10987 P003.0\
    988;13405 P003.0978;13608 P003.0989;13811 P003.0980;14034 P003.0990;14310 P003.0982"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02224 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-3757645) 67108864, degreeTerms% "02224 1;02226 \
    -1;05860 -1;08857 -1;06789 -1;09336 -1;08813 -1;12093 -1;09307 -1;12214 -1;12791 -1;13615 -1;1\
    3019 -1;13818 -1;13608 -1;14034 -1;13811 -1;14310 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02226 P003.0966;05860 P003.1006;06789 P003.0971;08813 P003.0985;09307 P003.0972;08857 P003.099\
    2;09336 P003.0973;12093 P003.0986;12214 P003.0974;12791 P003.1003;13019 P003.0979;13608 P003.0\
    989;13811 P003.0980;13615 P003.1011;13818 P003.1009;14034 P003.0990;14310 P003.0982"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02224 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1818149) 67108864, degreeTerms% "02224 1;02225 \
    -1;08613 -1;09840 -1;12431 -1;12627 -1;09825 -1;10987 -1;12612 -1;13405 -1;12791 -1;13615 -1;1\
    3019 -1;13818 -1;13608 -1;14034 -1;13811 -1;14310 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02225 P003.0966;08613 P003.0997;12431 P003.0975;09825 P003.0987;12612 P003.0976;09840 P003.099\
    3;12627 P003.1002;10987 P003.0988;13405 P003.0978;12791 P003.1003;13019 P003.0979;13608 P003.0\
    989;13811 P003.0980;13615 P003.1011;13818 P003.1009;14034 P003.0990;14310 P003.0982"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01502 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1199601) 67108864, degreeTerms% "01502 1;01516 \
    -1;04146 -1;05730 -1;04390 -1;06846 -1;05721 -1;08502 -1;06838 -1;09390 -1;07315 -1;10094 -1;0\
    7899 -1;10776 -1;10085 -1;11335 -1;10767 -1;11675 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01516 P002.0776;04146 P002.0782;04390 R003.1004;05721 P002.0784;06838 P002.0785;05730 P002.078\
    6;06846 R003.1005;08502 P002.0788;09390 P002.0789;07315 P002.0790;07899 P002.0791;10085 P002.0\
    792;10767 P002.0793;10094 P002.0794;10776 P002.0795;11335 P002.0796;11675 P002.0797"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01502 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-945599) 67108864, degreeTerms% "01502 1;01504 -\
    1;05302 -1;05730 -1;06449 -1;06846 -1;08408 -1;08502 -1;09205 -1;09390 -1;09837 -1;10094 -1;10\
    456 -1;10776 -1;11110 -1;11335 -1;11520 -1;11675 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01504 P002.0776;05302 P002.0816;05730 P002.0786;06449 P002.0800;06846 R003.1005;08408 P002.080\
    8;08502 P002.0788;09205 P002.0801;09390 P002.0789;09837 P002.0812;10094 P002.0794;10456 P002.0\
    804;10776 P002.0795;11110 P002.0810;11335 P002.0796;11520 P002.0805;11675 P002.0797"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01502 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-95293) 33554432, degreeTerms% "01502 1;0151\
    1 -1;04262 -1;04390 -1;06449 -1;06846 -1;06433 -1;06838 -1;09205 -1;09390 -1;07638 -1;0789\
    9 -1;10456 -1;10776 -1;10447 -1;10767 -1;11520 -1;11675 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01511 P002.0776;04262 P002.0818;04390 R003.1004;06433 P002.0799;06838 P002.0785;06449 P002.080\
    0;06846 R003.1005;09205 P002.0801;09390 P002.0789;07638 P002.0819;07899 P002.0791;10447 P002.0\
    803;10767 P002.0793;10456 P002.0804;10776 P002.0795;11520 P002.0805;11675 P002.0797"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01502 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-939197) 67108864, degreeTerms% "01502 1;01507 -\
    1;05286 -1;05721 -1;08408 -1;08502 -1;06433 -1;06838 -1;09205 -1;09390 -1;09828 -1;10085 -1;11\
    110 -1;11335 -1;10447 -1;10767 -1;11520 -1;11675 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01507 P002.0776;05286 P002.0807;05721 P002.0784;06433 P002.0799;06838 P002.0785;08408 P002.080\
    8;08502 P002.0788;09205 P002.0801;09390 P002.0789;09828 P002.0809;10085 P002.0792;10447 P002.0\
    803;10767 P002.0793;11110 P002.0810;11335 P002.0796;11520 P002.0805;11675 P002.0797"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01502 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (171471) 33554432, degreeTerms% "01502 1;01503 -\
    1;07117 -1;07315 -1;09837 -1;10094 -1;07638 -1;07899 -1;10456 -1;10776 -1;09828 -1;10085 -1;11\
    110 -1;11335 -1;10447 -1;10767 -1;11520 -1;11675 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01503 P002.0776;07117 P002.0811;07315 P002.0790;07638 P002.0819;07899 P002.0791;09828 P002.080\
    9;10085 P002.0792;10447 P002.0803;10767 P002.0793;09837 P002.0812;10094 P002.0794;10456 P002.0\
    804;10776 P002.0795;11110 P002.0810;11335 P002.0796;11520 P002.0805;11675 P002.0797"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05297 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-18227) 67108864, degreeTerms% "05297 1;05303 -\
    1;16316 -1;16985 -1;17085 -1;18575 -1;18177 -1;18905 -1;22002 -1;22628 -1;18304 -1;22277 -1;19\
    230 -1;22848 -1;25712 -1;25939 -1;26235 -1;26937 -1;24199 -1;24260 -1;24808 -1;26486 -1;26586 \
    -1;26707 -1;28219 -1;28984 -1;27572 -1;28386 -1;27887 -1;29055 -1;29187 -1;29331 -1;29475 -1;2\
    9644 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05303 R002.0936;16316 R002.0937;16985 R002.0938;17085 R002.0939;18575 R002.0940;18177 R002.094\
    1;18905 R002.0942;22002 R002.0943;22628 R002.0944;18304 R002.0945;22277 R002.0946;19230 R002.0\
    947;22848 R002.0948;25712 R003.1006;25939 R003.1007;26235 R002.0951;26937 R002.0952;24199 R002\
    .0953;24260 R002.0954;24808 R002.0955;26486 R002.0956;26586 R002.0957;26707 R002.0958;28219 R0\
    02.0959;28984 R003.0960;27572 R003.0961;28386 R003.0962;27887 R003.0963;29055 R003.0964;29187 \
    R003.0965;29331 R003.0966;29475 R003.0967;29644 R003.0968"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05297 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-666453) 67108864, degreeTerms% "05297 1;05\
    302 -1;16459 -1;16985 -1;18418 -1;18575 -1;18504 -1;18905 -1;22560 -1;22628 -1;22113 -1;22\
    277 -1;22760 -1;22848 -1;25891 -1;25939 -1;26859 -1;26937 -1;22267 -1;24260 -1;25821 -1;26\
    486 -1;26153 -1;26707 -1;28938 -1;28984 -1;28320 -1;28386 -1;29012 -1;29055 -1;29253 -1;29\
    331 -1;29553 -1;29644 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05302 R002.0936;16459 R003.0969;16985 R002.0938;18418 R003.0970;18575 R002.0940;18504 R003.097\
    1;18905 R002.0942;22560 R003.0972;22628 R002.0944;22113 R003.0973;22277 R002.0946;22760 R003.0\
    974;22848 R002.0948;25891 R003.0975;25939 R003.1007;26859 R003.0976;26937 R002.0952;22267 R003\
    .0977;24260 R002.0954;25821 R003.0978;26486 R002.0956;26153 R003.0979;26707 R002.0958;28938 R0\
    03.0980;28984 R003.0960;28320 R003.0981;28386 R003.0962;29012 R003.0982;29055 R003.0964;29253 \
    R003.0983;29331 R003.0966;29553 R003.0984;29644 R003.0968"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05297 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-268289) 67108864, degreeTerms% "05297 1;05\
    301 -1;16877 -1;17085 -1;18418 -1;18575 -1;21872 -1;22002 -1;22560 -1;22628 -1;19059 -1;19\
    230 -1;22760 -1;22848 -1;26169 -1;26235 -1;26859 -1;26937 -1;24651 -1;24808 -1;25821 -1;26\
    486 -1;28153 -1;28219 -1;28938 -1;28984 -1;27821 -1;27887 -1;29012 -1;29055 -1;29397 -1;29\
    475 -1;29553 -1;29644 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05301 R002.0936;16877 R003.1010;17085 R002.0939;18418 R003.0970;18575 R002.0940;21872 R003.098\
    6;22002 R002.0943;22560 R003.0972;22628 R002.0944;19059 R003.0987;19230 R002.0947;22760 R003.0\
    974;22848 R002.0948;26169 R003.0988;26235 R002.0951;26859 R003.0976;26937 R002.0952;24651 R003\
    .1011;24808 R002.0955;25821 R003.0978;26486 R002.0956;28153 R003.0990;28219 R002.0959;28938 R0\
    03.0980;28984 R003.0960;27821 R003.0991;27887 R003.0963;29012 R003.0982;29055 R003.0964;29397 \
    R003.0992;29475 R003.0967;29553 R003.0984;29644 R003.0968"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05297 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (179539) 16777216, degreeTerms% "05297 1;05300 -\
    1;17952 -1;18177 -1;18504 -1;18905 -1;21872 -1;22002 -1;22560 -1;22628 -1;25679 -1;25712 -1;25\
    891 -1;25939 -1;26169 -1;26235 -1;26859 -1;26937 -1;26019 -1;26586 -1;26153 -1;26707 -1;28153 \
    -1;28219 -1;28938 -1;28984 -1;29121 -1;29187 -1;29253 -1;29331 -1;29397 -1;29475 -1;29553 -1;2\
    9644 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05300 R002.0936;17952 R003.1008;18177 R002.0941;18504 R003.0971;18905 R002.0942;21872 R003.098\
    6;22002 R002.0943;22560 R003.0972;22628 R002.0944;25679 R003.1009;25712 R003.1006;25891 R003.0\
    975;25939 R003.1007;26169 R003.0988;26235 R002.0951;26859 R003.0976;26937 R002.0952;26019 R003\
    .0995;26586 R002.0957;26153 R003.0979;26707 R002.0958;28153 R003.0990;28219 R002.0959;28938 R0\
    03.0980;28984 R003.0960;29121 R003.0996;29187 R003.0965;29253 R003.0983;29331 R003.0966;29397 \
    R003.0992;29475 R003.0967;29553 R003.0984;29644 R003.0968"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05297 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1642457) 67108864, degreeTerms% "05297 1;0\
    5299 -1;18126 -1;18304 -1;22113 -1;22277 -1;19059 -1;19230 -1;22760 -1;22848 -1;25679 -1;2\
    5712 -1;25891 -1;25939 -1;26169 -1;26235 -1;26859 -1;26937 -1;27517 -1;27572 -1;28320 -1;2\
    8386 -1;27821 -1;27887 -1;29012 -1;29055 -1;29121 -1;29187 -1;29253 -1;29331 -1;29397 -1;2\
    9475 -1;29553 -1;29644 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05299 R002.0936;18126 R003.0997;18304 R002.0945;22113 R003.0973;22277 R002.0946;19059 R003.098\
    7;19230 R002.0947;22760 R003.0974;22848 R002.0948;25679 R003.1009;25712 R003.1006;25891 R003.0\
    975;25939 R003.1007;26169 R003.0988;26235 R002.0951;26859 R003.0976;26937 R002.0952;27517 R003\
    .0998;27572 R003.0961;28320 R003.0981;28386 R003.0962;27821 R003.0991;27887 R003.0963;29012 R0\
    03.0982;29055 R003.0964;29121 R003.0996;29187 R003.0965;29253 R003.0983;29331 R003.0966;29397 \
    R003.0992;29475 R003.0967;29553 R003.0984;29644 R003.0968"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 4 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7,
    row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows05440
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05456


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05297 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-797781) 67108864, degreeTerms% "05297 1;05298 -\
    1;21854 -1;24199 -1;22267 -1;24260 -1;24651 -1;24808 -1;25821 -1;26486 -1;26019 -1;26586 -1;26\
    153 -1;26707 -1;28153 -1;28219 -1;28938 -1;28984 -1;27517 -1;27572 -1;28320 -1;28386 -1;27821 \
    -1;27887 -1;29012 -1;29055 -1;29121 -1;29187 -1;29253 -1;29331 -1;29397 -1;29475 -1;29553 -1;2\
    9644 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05298 R002.0936;21854 R003.0999;24199 R002.0953;22267 R003.0977;24260 R002.0954;24651 R003.101\
    1;24808 R002.0955;25821 R003.0978;26486 R002.0956;26019 R003.0995;26586 R002.0957;26153 R003.0\
    979;26707 R002.0958;28153 R003.0990;28219 R002.0959;28938 R003.0980;28984 R003.0960;27517 R003\
    .0998;27572 R003.0961;28320 R003.0981;28386 R003.0962;27821 R003.0991;27887 R003.0963;29012 R0\
    03.0982;29055 R003.0964;29121 R003.0996;29187 R003.0965;29253 R003.0983;29331 R003.0966;29397 \
    R003.0992;29475 R003.0967;29553 R003.0984;29644 R003.0968"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00596 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-599273) 67108864, degreeTerms% "00596 1;00606 -\
    1;01537 -1;02943 -1;01787 -1;03477 -1;02802 -1;03533 -1;03351 -1;03714 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00606 P001.0478;01537 P002.0776;01787 P002.0909;02802 P002.0817;03351 P002.0771;02943 P002.082\
    0;03477 P003.1007;03533 P002.0813;03714 P002.0775"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00596 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-939765) 33554432, degreeTerms% "00596 1;00597 -\
    1;02258 -1;02943 -1;03068 -1;03477 -1;03102 -1;03533 -1;03610 -1;03714 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00597 P001.0478;02258 P002.0814;02943 P002.0820;03068 P002.0772;03477 P003.1007;03102 P002.078\
    1;03533 P002.0813;03610 P002.0822;03714 P002.0775"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00596 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1850549) 67108864, degreeTerms% "00596 1;00602 \
    -1;01669 -1;01787 -1;03068 -1;03477 -1;03027 -1;03351 -1;03610 -1;03714 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00602 P001.0478;01669 P002.0768;01787 P002.0909;03027 P002.0821;03351 P002.0771;03068 P002.077\
    2;03477 P003.1007;03610 P002.0822;03714 P002.0775"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00596 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1769421) 67108864, degreeTerms% "00596 1;00599 \
    -1;02040 -1;02802 -1;03102 -1;03533 -1;03027 -1;03351 -1;03610 -1;03714 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00599 P001.0478;02040 P002.0780;02802 P002.0817;03027 P002.0821;03351 P002.0771;03102 P002.078\
    1;03533 P002.0813;03610 P002.0822;03714 P002.0775"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02249 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1602825) 67108864, degreeTerms% "02249 1;02253 \
    -1;05310 -1;06618 -1;07534 -1;09080 -1;08808 -1;09302 -1;12106 -1;12227 -1;09952 -1;12716 -1;1\
    1052 -1;13448 -1;13603 -1;13806 -1;14042 -1;14318 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02253 P003.0966;05310 P003.0983;06618 P003.0968;07534 P003.0984;09080 P003.0970;08808 P003.098\
    5;09302 P003.0972;12106 P003.0986;12227 P003.0974;09952 P003.0987;12716 P003.0976;11052 P003.0\
    988;13448 P003.0978;13603 P003.0989;13806 P003.0980;14042 P003.0990;14318 P003.0982"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02249 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-118145) 67108864, degreeTerms% "02249 1;02258 -\
    1;04635 -1;06618 -1;06652 -1;09080 -1;06770 -1;09302 -1;09348 -1;12227 -1;12438 -1;12716 -1;12\
    740 -1;13448 -1;13007 -1;13806 -1;13823 -1;14318 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02258 P003.0966;04635 P003.0967;06618 P003.0968;06652 P003.0969;09080 P003.0970;06770 P003.097\
    1;09302 P003.0972;09348 P003.0973;12227 P003.0974;12438 P003.0975;12716 P003.0976;12740 P003.1\
    002;13448 P003.0978;13007 P003.0979;13806 P003.0980;13823 P003.0981;14318 P003.0982"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02249 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-258653) 33554432, degreeTerms% "02249 1;02252 -\
    1;05406 -1;07534 -1;06652 -1;09080 -1;08890 -1;12106 -1;09348 -1;12227 -1;10014 -1;11052 -1;12\
    740 -1;13448 -1;13620 -1;14042 -1;13823 -1;14318 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02252 P003.0966;05406 P003.0991;06652 P003.0969;07534 P003.0984;09080 P003.0970;08890 P003.099\
    2;09348 P003.0973;12106 P003.0986;12227 P003.0974;10014 P003.0993;12740 P003.1002;11052 P003.0\
    988;13448 P003.0978;13620 P003.0994;13823 P003.0981;14042 P003.0990;14318 P003.0982"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02249 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (371211) 67108864, degreeTerms% "02249 1;0225\
    1 -1;05825 -1;08808 -1;06770 -1;09302 -1;08890 -1;12106 -1;09348 -1;12227 -1;12749 -1;1360\
    3 -1;13007 -1;13806 -1;13620 -1;14042 -1;13823 -1;14318 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02251 P003.0966;05825 P003.1006;06770 P003.0971;08808 P003.0985;09302 P003.0972;08890 P003.099\
    2;09348 P003.0973;12106 P003.0986;12227 P003.0974;12749 P003.1003;13007 P003.0979;13603 P003.0\
    989;13806 P003.0980;13620 P003.0994;13823 P003.0981;14042 P003.0990;14318 P003.0982"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02249 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (511993) 67108864, degreeTerms% "02249 1;0225\
    0 -1;08648 -1;09952 -1;12438 -1;12716 -1;10014 -1;11052 -1;12740 -1;13448 -1;12749 -1;1360\
    3 -1;13007 -1;13806 -1;13620 -1;14042 -1;13823 -1;14318 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02250 P003.0966;08648 P003.0997;12438 P003.0975;09952 P003.0987;12716 P003.0976;10014 P003.099\
    3;12740 P003.1002;11052 P003.0988;13448 P003.0978;12749 P003.1003;13007 P003.0979;13603 P003.0\
    989;13806 P003.0980;13620 P003.0994;13823 P003.0981;14042 P003.0990;14318 P003.0982"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01523 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-204165) 67108864, degreeTerms% "01523 1;01537 \
    -1;04152 -1;05745 -1;04396 -1;06913 -1;05689 -1;08481 -1;06857 -1;09404 -1;07357 -1;10141 -1;0\
    7982 -1;10828 -1;10113 -1;11342 -1;10795 -1;11682 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01537 P002.0776;04152 P002.0782;04396 R003.1004;05689 P002.0823;06857 P002.0785;05745 P002.082\
    4;06913 R003.1005;08481 P002.0815;09404 P002.0789;07357 P002.0790;07982 P002.0791;10113 P002.0\
    792;10795 P002.0793;10141 P002.0825;10828 P002.0826;11342 P002.0796;11682 P002.0797"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01523 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-133059) 33554432, degreeTerms% "01523 1;01525 \
    -1;05309 -1;05745 -1;06512 -1;06913 -1;08341 -1;08481 -1;09219 -1;09404 -1;09949 -1;10141 -1;1\
    0582 -1;10828 -1;11117 -1;11342 -1;11527 -1;11682 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01525 P002.0776;05309 P002.0816;05745 P002.0824;06512 P002.0800;06913 R003.1005;08341 P002.080\
    8;08481 P002.0815;09219 P002.0801;09404 P002.0789;09949 P002.0812;10141 P002.0825;10582 P002.0\
    804;10828 P002.0826;11117 P002.0810;11342 P002.0796;11527 P002.0805;11682 P002.0797"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01523 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-5627) 33554432, degreeTerms% "01523 1;0153\
    2 -1;04275 -1;04396 -1;06512 -1;06913 -1;06461 -1;06857 -1;09219 -1;09404 -1;07679 -1;0798\
    2 -1;10582 -1;10828 -1;10475 -1;10795 -1;11527 -1;11682 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01532 P002.0776;04275 P002.0798;04396 R003.1004;06461 P002.0799;06857 P002.0785;06512 P002.080\
    0;06913 R003.1005;09219 P002.0801;09404 P002.0789;07679 P002.0802;07982 P002.0791;10475 P002.0\
    803;10795 P002.0793;10582 P002.0804;10828 P002.0826;11527 P002.0805;11682 P002.0797"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01523 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-162757) 16777216, degreeTerms% "01523 1;01528 \
    -1;05216 -1;05689 -1;08341 -1;08481 -1;06461 -1;06857 -1;09219 -1;09404 -1;09856 -1;10113 -1;1\
    1117 -1;11342 -1;10475 -1;10795 -1;11527 -1;11682 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01528 P002.0776;05216 P002.0807;05689 P002.0823;06461 P002.0799;06857 P002.0785;08341 P002.080\
    8;08481 P002.0815;09219 P002.0801;09404 P002.0789;09856 P002.0809;10113 P002.0792;10475 P002.0\
    803;10795 P002.0793;11117 P002.0810;11342 P002.0796;11527 P002.0805;11682 P002.0797"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01523 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-330877) 16777216, degreeTerms% "01523 1;01524 \
    -1;07156 -1;07357 -1;09949 -1;10141 -1;07679 -1;07982 -1;10582 -1;10828 -1;09856 -1;10113 -1;1\
    1117 -1;11342 -1;10475 -1;10795 -1;11527 -1;11682 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01524 P002.0776;07156 P002.0811;07357 P002.0790;07679 P002.0802;07982 P002.0791;09856 P002.080\
    9;10113 P002.0792;10475 P002.0803;10795 P002.0793;09949 P002.0812;10141 P002.0825;10582 P002.0\
    804;10828 P002.0826;11117 P002.0810;11342 P002.0796;11527 P002.0805;11682 P002.0797"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05304 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (1381193) 67108864, degreeTerms% "05304 1;05\
    310 -1;16317 -1;16986 -1;17093 -1;18584 -1;18164 -1;18893 -1;22004 -1;22630 -1;18322 -1;22\
    298 -1;19241 -1;22861 -1;25705 -1;25931 -1;26246 -1;26938 -1;24206 -1;24262 -1;24835 -1;26\
    488 -1;26576 -1;26697 -1;28220 -1;28985 -1;27582 -1;28397 -1;27898 -1;29066 -1;29188 -1;29\
    332 -1;29476 -1;29645 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05310 R002.0936;16317 R002.0937;16986 R002.0938;17093 R002.0939;18584 R002.0940;18164 R002.094\
    1;18893 R002.0942;22004 R002.0943;22630 R002.0944;18322 R002.0945;22298 R002.0946;19241 R002.0\
    947;22861 R002.0948;25705 R002.0949;25931 R002.0950;26246 R002.0951;26938 R002.0952;24206 R002\
    .0953;24262 R003.1000;24835 R002.0955;26488 R003.1001;26576 R002.0957;26697 R002.0958;28220 R0\
    02.0959;28985 R003.0960;27582 R003.0961;28397 R003.0962;27898 R003.0963;29066 R003.0964;29188 \
    R003.0965;29332 R003.0966;29476 R003.0967;29645 R003.0968"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 0 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7,
    row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows05456
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05472


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05304 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-159063) 67108864, degreeTerms% "05304 1;05309 -\
    1;16460 -1;16986 -1;18419 -1;18584 -1;18497 -1;18893 -1;22562 -1;22630 -1;22123 -1;22298 -1;22\
    773 -1;22861 -1;25875 -1;25931 -1;26860 -1;26938 -1;22268 -1;24262 -1;25828 -1;26488 -1;26140 \
    -1;26697 -1;28939 -1;28985 -1;28331 -1;28397 -1;29023 -1;29066 -1;29254 -1;29332 -1;29554 -1;2\
    9645 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05309 R002.0936;16460 R003.0969;16986 R002.0938;18419 R003.0970;18584 R002.0940;18497 R003.097\
    1;18893 R002.0942;22562 R003.0972;22630 R002.0944;22123 R003.0973;22298 R002.0946;22773 R003.0\
    974;22861 R002.0948;25875 R003.0975;25931 R002.0950;26860 R003.0976;26938 R002.0952;22268 R003\
    .0977;24262 R003.1000;25828 R003.0978;26488 R003.1001;26140 R003.0979;26697 R002.0958;28939 R0\
    03.0980;28985 R003.0960;28331 R003.0981;28397 R003.0962;29023 R003.0982;29066 R003.0964;29254 \
    R003.0983;29332 R003.0966;29554 R003.0984;29645 R003.0968"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05304 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-145535) 33554432, degreeTerms% "05304 1;05308 -\
    1;16887 -1;17093 -1;18419 -1;18584 -1;21875 -1;22004 -1;22562 -1;22630 -1;19070 -1;19241 -1;22\
    773 -1;22861 -1;26180 -1;26246 -1;26860 -1;26938 -1;24668 -1;24835 -1;25828 -1;26488 -1;28154 \
    -1;28220 -1;28939 -1;28985 -1;27832 -1;27898 -1;29023 -1;29066 -1;29398 -1;29476 -1;29554 -1;2\
    9645 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05308 R002.0936;16887 R003.0985;17093 R002.0939;18419 R003.0970;18584 R002.0940;21875 R003.098\
    6;22004 R002.0943;22562 R003.0972;22630 R002.0944;19070 R003.0987;19241 R002.0947;22773 R003.0\
    974;22861 R002.0948;26180 R003.0988;26246 R002.0951;26860 R003.0976;26938 R002.0952;24668 R003\
    .0989;24835 R002.0955;25828 R003.0978;26488 R003.1001;28154 R003.0990;28220 R002.0959;28939 R0\
    03.0980;28985 R003.0960;27832 R003.0991;27898 R003.0963;29023 R003.0982;29066 R003.0964;29398 \
    R003.0992;29476 R003.0967;29554 R003.0984;29645 R003.0968"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05304 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-74009) 67108864, degreeTerms% "05304 1;0530\
    7 -1;17942 -1;18164 -1;18497 -1;18893 -1;21875 -1;22004 -1;22562 -1;22630 -1;25668 -1;2570\
    5 -1;25875 -1;25931 -1;26180 -1;26246 -1;26860 -1;26938 -1;26006 -1;26576 -1;26140 -1;2669\
    7 -1;28154 -1;28220 -1;28939 -1;28985 -1;29122 -1;29188 -1;29254 -1;29332 -1;29398 -1;2947\
    6 -1;29554 -1;29645 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05307 R002.0936;17942 R003.1008;18164 R002.0941;18497 R003.0971;18893 R002.0942;21875 R003.098\
    6;22004 R002.0943;22562 R003.0972;22630 R002.0944;25668 R003.1009;25705 R002.0949;25875 R003.0\
    975;25931 R002.0950;26180 R003.0988;26246 R002.0951;26860 R003.0976;26938 R002.0952;26006 R003\
    .0995;26576 R002.0957;26140 R003.0979;26697 R002.0958;28154 R003.0990;28220 R002.0959;28939 R0\
    03.0980;28985 R003.0960;29122 R003.0996;29188 R003.0965;29254 R003.0983;29332 R003.0966;29398 \
    R003.0992;29476 R003.0967;29554 R003.0984;29645 R003.0968"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05304 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (320335) 67108864, degreeTerms% "05304 1;0530\
    6 -1;18134 -1;18322 -1;22123 -1;22298 -1;19070 -1;19241 -1;22773 -1;22861 -1;25668 -1;2570\
    5 -1;25875 -1;25931 -1;26180 -1;26246 -1;26860 -1;26938 -1;27527 -1;27582 -1;28331 -1;2839\
    7 -1;27832 -1;27898 -1;29023 -1;29066 -1;29122 -1;29188 -1;29254 -1;29332 -1;29398 -1;2947\
    6 -1;29554 -1;29645 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05306 R002.0936;18134 R003.0997;18322 R002.0945;22123 R003.0973;22298 R002.0946;19070 R003.098\
    7;19241 R002.0947;22773 R003.0974;22861 R002.0948;25668 R003.1009;25705 R002.0949;25875 R003.0\
    975;25931 R002.0950;26180 R003.0988;26246 R002.0951;26860 R003.0976;26938 R002.0952;27527 R003\
    .0998;27582 R003.0961;28331 R003.0981;28397 R003.0962;27832 R003.0991;27898 R003.0963;29023 R0\
    03.0982;29066 R003.0964;29122 R003.0996;29188 R003.0965;29254 R003.0983;29332 R003.0966;29398 \
    R003.0992;29476 R003.0967;29554 R003.0984;29645 R003.0968"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05304 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-36205) 67108864, degreeTerms% "05304 1;0530\
    5 -1;21855 -1;24206 -1;22268 -1;24262 -1;24668 -1;24835 -1;25828 -1;26488 -1;26006 -1;2657\
    6 -1;26140 -1;26697 -1;28154 -1;28220 -1;28939 -1;28985 -1;27527 -1;27582 -1;28331 -1;2839\
    7 -1;27832 -1;27898 -1;29023 -1;29066 -1;29122 -1;29188 -1;29254 -1;29332 -1;29398 -1;2947\
    6 -1;29554 -1;29645 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05305 R002.0936;21855 R003.0999;24206 R002.0953;22268 R003.0977;24262 R003.1000;24668 R003.098\
    9;24835 R002.0955;25828 R003.0978;26488 R003.1001;26006 R003.0995;26576 R002.0957;26140 R003.0\
    979;26697 R002.0958;28154 R003.0990;28220 R002.0959;28939 R003.0980;28985 R003.0960;27527 R003\
    .0998;27582 R003.0961;28331 R003.0981;28397 R003.0962;27832 R003.0991;27898 R003.0963;29023 R0\
    03.0982;29066 R003.0964;29122 R003.0996;29188 R003.0965;29254 R003.0983;29332 R003.0966;29398 \
    R003.0992;29476 R003.0967;29554 R003.0984;29645 R003.0968"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01560 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1668977) 33554432, degreeTerms% "01560 1;01574 \
    -1;04164 -1;05757 -1;04408 -1;06919 -1;05715 -1;08497 -1;06877 -1;09415 -1;07337 -1;10147 -1;0\
    7956 -1;10834 -1;10118 -1;11355 -1;10800 -1;11695 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01574 P002.0776;04164 P002.0782;04408 R003.1004;05715 P002.0823;06877 P002.0785;05757 P002.082\
    4;06919 R003.1005;08497 P002.0815;09415 P002.0789;07337 P002.0790;07956 P002.0791;10118 P002.0\
    792;10800 P002.0793;10147 P002.0794;10834 P002.0795;11355 P002.0796;11695 P002.0797"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01560 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1243859) 67108864, degreeTerms% "01560 1;01562 \
    -1;05316 -1;05757 -1;06519 -1;06919 -1;08361 -1;08497 -1;09232 -1;09415 -1;09914 -1;10147 -1;1\
    0540 -1;10834 -1;11130 -1;11355 -1;11540 -1;11695 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01562 P002.0776;05316 P002.0816;05757 P002.0824;06519 P002.0800;06919 R003.1005;08361 P002.080\
    8;08497 P002.0815;09232 P002.0801;09415 P002.0789;09914 P002.0812;10147 P002.0794;10540 P002.0\
    804;10834 P002.0795;11130 P002.0810;11355 P002.0796;11540 P002.0805;11695 P002.0797"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01560 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1253235) 33554432, degreeTerms% "01560 1;01569 \
    -1;04288 -1;04408 -1;06519 -1;06919 -1;06475 -1;06877 -1;09232 -1;09415 -1;07655 -1;07956 -1;1\
    0540 -1;10834 -1;10482 -1;10800 -1;11540 -1;11695 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01569 P002.0776;04288 P002.0798;04408 R003.1004;06475 P002.0799;06877 P002.0785;06519 P002.080\
    0;06919 R003.1005;09232 P002.0801;09415 P002.0789;07655 P002.0802;07956 P002.0791;10482 P002.0\
    803;10800 P002.0793;10540 P002.0804;10834 P002.0795;11540 P002.0805;11695 P002.0797"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01560 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-960213) 33554432, degreeTerms% "01560 1;01565 -\
    1;05237 -1;05715 -1;08361 -1;08497 -1;06475 -1;06877 -1;09232 -1;09415 -1;09863 -1;10118 -1;11\
    130 -1;11355 -1;10482 -1;10800 -1;11540 -1;11695 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01565 P002.0776;05237 P002.0807;05715 P002.0823;06475 P002.0799;06877 P002.0785;08361 P002.080\
    8;08497 P002.0815;09232 P002.0801;09415 P002.0789;09863 P002.0809;10118 P002.0792;10482 P002.0\
    803;10800 P002.0793;11130 P002.0810;11355 P002.0796;11540 P002.0805;11695 P002.0797"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01560 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-599441) 33554432, degreeTerms% "01560 1;01561 -\
    1;07136 -1;07337 -1;09914 -1;10147 -1;07655 -1;07956 -1;10540 -1;10834 -1;09863 -1;10118 -1;11\
    130 -1;11355 -1;10482 -1;10800 -1;11540 -1;11695 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01561 P002.0776;07136 P002.0811;07337 P002.0790;07655 P002.0802;07956 P002.0791;09863 P002.080\
    9;10118 P002.0792;10482 P002.0803;10800 P002.0793;09914 P002.0812;10147 P002.0794;10540 P002.0\
    804;10834 P002.0795;11130 P002.0810;11355 P002.0796;11540 P002.0805;11695 P002.0797"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05311 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1537) 4194304, degreeTerms% "05311 1;0531\
    7 -1;16318 -1;16988 -1;17095 -1;18585 -1;18167 -1;18895 -1;22006 -1;22631 -1;18323 -1;2229\
    9 -1;19242 -1;22862 -1;25707 -1;25933 -1;26247 -1;26939 -1;24203 -1;24263 -1;24829 -1;2648\
    9 -1;26578 -1;26699 -1;28221 -1;28986 -1;27583 -1;28398 -1;27899 -1;29067 -1;29189 -1;2933\
    3 -1;29477 -1;29646 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05317 R002.0936;16318 R002.0937;16988 R002.0938;17095 R002.0939;18585 R002.0940;18167 R002.094\
    1;18895 R002.0942;22006 R002.0943;22631 R002.0944;18323 R002.0945;22299 R002.0946;19242 R002.0\
    947;22862 R002.0948;25707 R002.0949;25933 R002.0950;26247 R002.0951;26939 R002.0952;24203 R002\
    .0953;24263 R002.0954;24829 R002.0955;26489 R002.0956;26578 R002.0957;26699 R002.0958;28221 R0\
    02.0959;28986 R003.0960;27583 R003.0961;28398 R003.0962;27899 R003.0963;29067 R003.0964;29189 \
    R003.0965;29333 R003.0966;29477 R003.0967;29646 R003.0968"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05311 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (1625925) 67108864, degreeTerms% "05311 1;05\
    316 -1;16461 -1;16988 -1;18420 -1;18585 -1;18499 -1;18895 -1;22563 -1;22631 -1;22124 -1;22\
    299 -1;22774 -1;22862 -1;25877 -1;25933 -1;26861 -1;26939 -1;22259 -1;24263 -1;25824 -1;26\
    489 -1;26141 -1;26699 -1;28940 -1;28986 -1;28332 -1;28398 -1;29024 -1;29067 -1;29255 -1;29\
    333 -1;29555 -1;29646 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05316 R002.0936;16461 R003.0969;16988 R002.0938;18420 R003.0970;18585 R002.0940;18499 R003.097\
    1;18895 R002.0942;22563 R003.0972;22631 R002.0944;22124 R003.0973;22299 R002.0946;22774 R003.0\
    974;22862 R002.0948;25877 R003.0975;25933 R002.0950;26861 R003.0976;26939 R002.0952;22259 R003\
    .0977;24263 R002.0954;25824 R003.0978;26489 R002.0956;26141 R003.0979;26699 R002.0958;28940 R0\
    03.0980;28986 R003.0960;28332 R003.0981;28398 R003.0962;29024 R003.0982;29067 R003.0964;29255 \
    R003.0983;29333 R003.0966;29555 R003.0984;29646 R003.0968"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05311 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-3564057) 67108864, degreeTerms% "05311 1;0\
    5315 -1;16888 -1;17095 -1;18420 -1;18585 -1;21876 -1;22006 -1;22563 -1;22631 -1;19071 -1;1\
    9242 -1;22774 -1;22862 -1;26181 -1;26247 -1;26861 -1;26939 -1;24663 -1;24829 -1;25824 -1;2\
    6489 -1;28155 -1;28221 -1;28940 -1;28986 -1;27833 -1;27899 -1;29024 -1;29067 -1;29399 -1;2\
    9477 -1;29555 -1;29646 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05315 R002.0936;16888 R003.0985;17095 R002.0939;18420 R003.0970;18585 R002.0940;21876 R003.098\
    6;22006 R002.0943;22563 R003.0972;22631 R002.0944;19071 R003.0987;19242 R002.0947;22774 R003.0\
    974;22862 R002.0948;26181 R003.0988;26247 R002.0951;26861 R003.0976;26939 R002.0952;24663 R003\
    .0989;24829 R002.0955;25824 R003.0978;26489 R002.0956;28155 R003.0990;28221 R002.0959;28940 R0\
    03.0980;28986 R003.0960;27833 R003.0991;27899 R003.0963;29024 R003.0982;29067 R003.0964;29399 \
    R003.0992;29477 R003.0967;29555 R003.0984;29646 R003.0968"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05311 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (125301) 67108864, degreeTerms% "05311 1;05314 -\
    1;17945 -1;18167 -1;18499 -1;18895 -1;21876 -1;22006 -1;22563 -1;22631 -1;25671 -1;25707 -1;25\
    877 -1;25933 -1;26181 -1;26247 -1;26861 -1;26939 -1;26007 -1;26578 -1;26141 -1;26699 -1;28155 \
    -1;28221 -1;28940 -1;28986 -1;29123 -1;29189 -1;29255 -1;29333 -1;29399 -1;29477 -1;29555 -1;2\
    9646 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05314 R002.0936;17945 R003.1008;18167 R002.0941;18499 R003.0971;18895 R002.0942;21876 R003.098\
    6;22006 R002.0943;22563 R003.0972;22631 R002.0944;25671 R003.1009;25707 R002.0949;25877 R003.0\
    975;25933 R002.0950;26181 R003.0988;26247 R002.0951;26861 R003.0976;26939 R002.0952;26007 R003\
    .0995;26578 R002.0957;26141 R003.0979;26699 R002.0958;28155 R003.0990;28221 R002.0959;28940 R0\
    03.0980;28986 R003.0960;29123 R003.0996;29189 R003.0965;29255 R003.0983;29333 R003.0966;29399 \
    R003.0992;29477 R003.0967;29555 R003.0984;29646 R003.0968"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05311 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-196313) 33554432, degreeTerms% "05311 1;05\
    313 -1;18135 -1;18323 -1;22124 -1;22299 -1;19071 -1;19242 -1;22774 -1;22862 -1;25671 -1;25\
    707 -1;25877 -1;25933 -1;26181 -1;26247 -1;26861 -1;26939 -1;27528 -1;27583 -1;28332 -1;28\
    398 -1;27833 -1;27899 -1;29024 -1;29067 -1;29123 -1;29189 -1;29255 -1;29333 -1;29399 -1;29\
    477 -1;29555 -1;29646 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05313 R002.0936;18135 R003.0997;18323 R002.0945;22124 R003.0973;22299 R002.0946;19071 R003.098\
    7;19242 R002.0947;22774 R003.0974;22862 R002.0948;25671 R003.1009;25707 R002.0949;25877 R003.0\
    975;25933 R002.0950;26181 R003.0988;26247 R002.0951;26861 R003.0976;26939 R002.0952;27528 R003\
    .0998;27583 R003.0961;28332 R003.0981;28398 R003.0962;27833 R003.0991;27899 R003.0963;29024 R0\
    03.0982;29067 R003.0964;29123 R003.0996;29189 R003.0965;29255 R003.0983;29333 R003.0966;29399 \
    R003.0992;29477 R003.0967;29555 R003.0984;29646 R003.0968"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05311 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (766681) 67108864, degreeTerms% "05311 1;05312 -\
    1;21846 -1;24203 -1;22259 -1;24263 -1;24663 -1;24829 -1;25824 -1;26489 -1;26007 -1;26578 -1;26\
    141 -1;26699 -1;28155 -1;28221 -1;28940 -1;28986 -1;27528 -1;27583 -1;28332 -1;28398 -1;27833 \
    -1;27899 -1;29024 -1;29067 -1;29123 -1;29189 -1;29255 -1;29333 -1;29399 -1;29477 -1;29555 -1;2\
    9646 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05312 R002.0936;21846 R003.0999;24203 R002.0953;22259 R003.0977;24263 R002.0954;24663 R003.098\
    9;24829 R002.0955;25824 R003.0978;26489 R002.0956;26007 R003.0995;26578 R002.0957;26141 R003.0\
    979;26699 R002.0958;28155 R003.0990;28221 R002.0959;28940 R003.0980;28986 R003.0960;27528 R003\
    .0998;27583 R003.0961;28332 R003.0981;28398 R003.0962;27833 R003.0991;27899 R003.0963;29024 R0\
    03.0982;29067 R003.0964;29123 R003.0996;29189 R003.0965;29255 R003.0983;29333 R003.0966;29399 \
    R003.0992;29477 R003.0967;29555 R003.0984;29646 R003.0968"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses15 row15 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 5 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7,
    row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows05472
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05488


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00667 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-932265) 67108864, degreeTerms% "00667 1;00672 -\
    1;01616 -1;02977 -1;01829 -1;03435 -1;02920 -1;03600 -1;03438 -1;03755 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00672 P001.0478;01616 P002.0830;01829 P002.0769;02977 P002.0821;03435 P002.0771;02920 P002.082\
    9;03438 P002.0831;03600 P002.0832;03755 P002.0775"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00667 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-126833) 33554432, degreeTerms% "00667 1;00669 -\
    1;02146 -1;02977 -1;02916 -1;03435 -1;03173 -1;03600 -1;03594 -1;03755 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00669 P001.0478;02146 P002.0780;02916 P002.0817;02977 P002.0821;03435 P002.0771;03173 R003.101\
    2;03594 P002.0813;03600 P002.0832;03755 P002.0775"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00667 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-129781) 16777216, degreeTerms% "00667 1;00675 -\
    1;01612 -1;01829 -1;02916 -1;03435 -1;02966 -1;03438 -1;03594 -1;03755 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00675 P003.1004;01612 P002.0776;01829 P002.0769;02916 P002.0817;03435 P002.0771;02966 P002.082\
    0;03438 P002.0831;03594 P002.0813;03755 P002.0775"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00667 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1095629) 33554432, degreeTerms% "00667 1;00668 \
    -1;02140 -1;02920 -1;03173 -1;03600 -1;02966 -1;03438 -1;03594 -1;03755 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00668 P001.0478;02140 P002.0833;02966 P002.0820;02920 P002.0829;03438 P002.0831;03173 R003.101\
    2;03594 P002.0813;03600 P002.0832;03755 P002.0775"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02134 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-264865) 8388608, degreeTerms% "02134 1;0213\
    7 -1;05324 -1;06492 -1;07520 -1;08967 -1;08731 -1;09242 -1;12053 -1;12178 -1;09959 -1;1270\
    0 -1;11031 -1;13441 -1;13549 -1;13752 -1;14002 -1;14278 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02137 P003.0966;05324 P003.0991;06492 P003.0969;07520 P003.0984;08967 P003.0970;08731 P003.099\
    2;09242 P003.0973;12053 P003.0986;12178 P003.0974;09959 P003.0993;12700 P003.0977;11031 P003.0\
    988;13441 P003.0978;13549 P003.0994;13752 P003.0981;14002 P003.0990;14278 P003.0982"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02134 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-84447) 4194304, degreeTerms% "02134 1;02146 -1;\
    04593 -1;06492 -1;06456 -1;08967 -1;06692 -1;09242 -1;09213 -1;12178 -1;12404 -1;12700 -1;1266\
    9 -1;13441 -1;12917 -1;13752 -1;13717 -1;14278 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02146 P003.0966;04593 P003.0967;06456 P003.0968;06492 P003.0969;08967 P003.0970;06692 P003.097\
    1;09213 P003.0972;09242 P003.0973;12178 P003.0974;12404 P003.0975;12669 P003.0976;12700 P003.0\
    977;13441 P003.0978;12917 P003.0979;13717 P003.0980;13752 P003.0981;14278 P003.0982"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02134 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (24233) 33554432, degreeTerms% "02134 1;02141 -1;\
    05259 -1;07520 -1;06456 -1;08967 -1;08701 -1;12053 -1;09213 -1;12178 -1;09888 -1;11031 -1;1266\
    9 -1;13441 -1;13514 -1;14002 -1;13717 -1;14278 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02141 P003.0966;05259 P003.0983;06456 P003.0968;07520 P003.0984;08967 P003.0970;08701 P003.098\
    5;09213 P003.0972;12053 P003.0986;12178 P003.0974;09888 P003.0987;12669 P003.0976;11031 P003.0\
    988;13441 P003.0978;13514 P003.0989;13717 P003.0980;14002 P003.0990;14278 P003.0982"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02134 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-18151) 33554432, degreeTerms% "02134 1;0213\
    6 -1;05848 -1;08731 -1;06692 -1;09242 -1;08701 -1;12053 -1;09213 -1;12178 -1;12787 -1;1354\
    9 -1;12917 -1;13752 -1;13514 -1;14002 -1;13717 -1;14278 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02136 P003.0966;05848 P003.0995;06692 P003.0971;08701 P003.0985;09213 P003.0972;08731 P003.099\
    2;09242 P003.0973;12053 P003.0986;12178 P003.0974;12787 P003.0996;12917 P003.0979;13514 P003.0\
    989;13717 P003.0980;13549 P003.0994;13752 P003.0981;14002 P003.0990;14278 P003.0982"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02134 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-190853) 16777216, degreeTerms% "02134 1;02135 -\
    1;08640 -1;09959 -1;12404 -1;12700 -1;09888 -1;11031 -1;12669 -1;13441 -1;12787 -1;13549 -1;12\
    917 -1;13752 -1;13514 -1;14002 -1;13717 -1;14278 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02135 P003.0966;08640 P003.0997;12404 P003.0975;09888 P003.0987;12669 P003.0976;09959 P003.099\
    3;12700 P003.0977;11031 P003.0988;13441 P003.0978;12787 P003.0996;12917 P003.0979;13514 P003.0\
    989;13717 P003.0980;13549 P003.0994;13752 P003.0981;14002 P003.0990;14278 P003.0982"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01602 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-187455) 8388608, degreeTerms% "01602 1;0161\
    6 -1;04176 -1;05764 -1;04421 -1;06926 -1;05736 -1;08511 -1;06898 -1;09434 -1;07374 -1;1016\
    7 -1;08009 -1;10861 -1;10132 -1;11390 -1;10819 -1;11727 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01616 P002.0776;04176 P002.0782;04421 P002.0783;05736 P002.0823;06898 P002.0785;05764 P002.082\
    4;06926 P002.0787;08511 P002.0815;09434 P002.0789;07374 P002.0790;08009 P002.0791;10132 P002.0\
    792;10819 P002.0793;10167 P002.0825;10861 P002.0826;11390 P002.0796;11727 P002.0797"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01602 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-999629) 67108864, degreeTerms% "01602 1;01604 \
    -1;05323 -1;05764 -1;06526 -1;06926 -1;08382 -1;08511 -1;09253 -1;09434 -1;09956 -1;10167 -1;1\
    0596 -1;10861 -1;11165 -1;11390 -1;11572 -1;11727 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01604 P002.0776;05323 P002.0816;05764 P002.0824;06526 P002.0800;06926 P002.0787;08382 P002.080\
    8;08511 P002.0815;09253 P002.0801;09434 P002.0789;09956 P002.0812;10167 P002.0825;10596 P002.0\
    804;10861 P002.0826;11165 P002.0810;11390 P002.0796;11572 P002.0805;11727 P002.0797"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01602 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-543699) 67108864, degreeTerms% "01602 1;01611 \
    -1;04299 -1;04421 -1;06526 -1;06926 -1;06496 -1;06898 -1;09253 -1;09434 -1;07697 -1;08009 -1;1\
    0596 -1;10861 -1;10510 -1;10819 -1;11572 -1;11727 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01611 P002.0776;04299 P002.0798;04421 P002.0783;06496 P002.0799;06898 P002.0785;06526 P002.080\
    0;06926 P002.0787;09253 P002.0801;09434 P002.0789;07697 P002.0802;08009 P002.0791;10510 P002.0\
    803;10819 P002.0793;10596 P002.0804;10861 P002.0826;11572 P002.0805;11727 P002.0797"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01602 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-875663) 33554432, degreeTerms% "01602 1;01607 \
    -1;05258 -1;05736 -1;08382 -1;08511 -1;06496 -1;06898 -1;09253 -1;09434 -1;09884 -1;10132 -1;1\
    1165 -1;11390 -1;10510 -1;10819 -1;11572 -1;11727 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01607 P002.0776;05258 P002.0807;05736 P002.0823;06496 P002.0799;06898 P002.0785;08382 P002.080\
    8;08511 P002.0815;09253 P002.0801;09434 P002.0789;09884 P002.0809;10132 P002.0792;10510 P002.0\
    803;10819 P002.0793;11165 P002.0810;11390 P002.0796;11572 P002.0805;11727 P002.0797"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01602 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-2081165) 67108864, degreeTerms% "01602 1;0\
    1603 -1;07176 -1;07374 -1;09956 -1;10167 -1;07697 -1;08009 -1;10596 -1;10861 -1;09884 -1;1\
    0132 -1;11165 -1;11390 -1;10510 -1;10819 -1;11572 -1;11727 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01603 P002.0776;07176 P002.0811;07374 P002.0790;07697 P002.0802;08009 P002.0791;09884 P002.080\
    9;10132 P002.0792;10510 P002.0803;10819 P002.0793;09956 P002.0812;10167 P002.0825;10596 P002.0\
    804;10861 P002.0826;11165 P002.0810;11390 P002.0796;11572 P002.0805;11727 P002.0797"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05318 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-715199) 67108864, degreeTerms% "05318 1;05\
    324 -1;16319 -1;16989 -1;17096 -1;18586 -1;18168 -1;18896 -1;22007 -1;22632 -1;18324 -1;22\
    300 -1;19243 -1;22863 -1;25708 -1;25935 -1;26251 -1;26944 -1;24187 -1;24249 -1;24836 -1;26\
    472 -1;26555 -1;26676 -1;28225 -1;28989 -1;27586 -1;28402 -1;27903 -1;29070 -1;29190 -1;29\
    334 -1;29478 -1;29647 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05324 R002.0936;16319 R002.0937;16989 R002.0938;17096 R002.0939;18586 R002.0940;18168 R002.094\
    1;18896 R002.0942;22007 R002.0943;22632 R002.0944;18324 R002.0945;22300 R002.0946;19243 R002.0\
    947;22863 R002.0948;25708 R002.0949;25935 R002.0950;26251 R002.0951;26944 R002.0952;24187 R002\
    .0953;24249 R002.0954;24836 R002.0955;26472 R002.0956;26555 R002.0957;26676 R002.0958;28225 R0\
    02.0959;28989 R003.0960;27586 R003.0961;28402 R003.0962;27903 R003.0963;29070 R003.0964;29190 \
    R003.0965;29334 R003.0966;29478 R003.0967;29647 R003.0968"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05318 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (1064231) 67108864, degreeTerms% "05318 1;05\
    323 -1;16447 -1;16989 -1;18415 -1;18586 -1;18479 -1;18896 -1;22557 -1;22632 -1;22125 -1;22\
    300 -1;22775 -1;22863 -1;25879 -1;25935 -1;26866 -1;26944 -1;22241 -1;24249 -1;25798 -1;26\
    472 -1;26127 -1;26676 -1;28943 -1;28989 -1;28336 -1;28402 -1;29027 -1;29070 -1;29256 -1;29\
    334 -1;29556 -1;29647 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05323 R002.0936;16447 R003.0969;16989 R002.0938;18415 R003.1002;18586 R002.0940;18479 R003.097\
    1;18896 R002.0942;22557 R003.1003;22632 R002.0944;22125 R003.0973;22300 R002.0946;22775 R003.0\
    974;22863 R002.0948;25879 R003.0975;25935 R002.0950;26866 R003.0976;26944 R002.0952;22241 R003\
    .0977;24249 R002.0954;25798 R003.0978;26472 R002.0956;26127 R003.0979;26676 R002.0958;28943 R0\
    03.0980;28989 R003.0960;28336 R003.0981;28402 R003.0962;29027 R003.0982;29070 R003.0964;29256 \
    R003.0983;29334 R003.0966;29556 R003.0984;29647 R003.0968"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 1 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7,
    row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows05488
end
end

/- ENReplay.Batches.Degree.B0086 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows05504


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05318 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (203693) 33554432, degreeTerms% "05318 1;0532\
    2 -1;16884 -1;17096 -1;18415 -1;18586 -1;21877 -1;22007 -1;22557 -1;22632 -1;19072 -1;1924\
    3 -1;22775 -1;22863 -1;26185 -1;26251 -1;26866 -1;26944 -1;24659 -1;24836 -1;25798 -1;2647\
    2 -1;28159 -1;28225 -1;28943 -1;28989 -1;27837 -1;27903 -1;29027 -1;29070 -1;29400 -1;2947\
    8 -1;29556 -1;29647 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05322 R002.0936;16884 R003.1010;17096 R002.0939;18415 R003.1002;18586 R002.0940;21877 R003.098\
    6;22007 R002.0943;22557 R003.1003;22632 R002.0944;19072 R003.0987;19243 R002.0947;22775 R003.0\
    974;22863 R002.0948;26185 R003.0988;26251 R002.0951;26866 R003.0976;26944 R002.0952;24659 R003\
    .1011;24836 R002.0955;25798 R003.0978;26472 R002.0956;28159 R003.0990;28225 R002.0959;28943 R0\
    03.0980;28989 R003.0960;27837 R003.0991;27903 R003.0963;29027 R003.0982;29070 R003.0964;29400 \
    R003.0992;29478 R003.0967;29556 R003.0984;29647 R003.0968"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05318 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (138643) 67108864, degreeTerms% "05318 1;0532\
    1 -1;17948 -1;18168 -1;18479 -1;18896 -1;21877 -1;22007 -1;22557 -1;22632 -1;25676 -1;2570\
    8 -1;25879 -1;25935 -1;26185 -1;26251 -1;26866 -1;26944 -1;25993 -1;26555 -1;26127 -1;2667\
    6 -1;28159 -1;28225 -1;28943 -1;28989 -1;29124 -1;29190 -1;29256 -1;29334 -1;29400 -1;2947\
    8 -1;29556 -1;29647 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05321 R002.0936;17948 R003.1008;18168 R002.0941;18479 R003.0971;18896 R002.0942;21877 R003.098\
    6;22007 R002.0943;22557 R003.1003;22632 R002.0944;25676 R003.1009;25708 R002.0949;25879 R003.0\
    975;25935 R002.0950;26185 R003.0988;26251 R002.0951;26866 R003.0976;26944 R002.0952;25993 R003\
    .0995;26555 R002.0957;26127 R003.0979;26676 R002.0958;28159 R003.0990;28225 R002.0959;28943 R0\
    03.0980;28989 R003.0960;29124 R003.0996;29190 R003.0965;29256 R003.0983;29334 R003.0966;29400 \
    R003.0992;29478 R003.0967;29556 R003.0984;29647 R003.0968"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05318 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (153973) 33554432, degreeTerms% "05318 1;0532\
    0 -1;18138 -1;18324 -1;22125 -1;22300 -1;19072 -1;19243 -1;22775 -1;22863 -1;25676 -1;2570\
    8 -1;25879 -1;25935 -1;26185 -1;26251 -1;26866 -1;26944 -1;27531 -1;27586 -1;28336 -1;2840\
    2 -1;27837 -1;27903 -1;29027 -1;29070 -1;29124 -1;29190 -1;29256 -1;29334 -1;29400 -1;2947\
    8 -1;29556 -1;29647 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05320 R002.0936;18138 R003.0997;18324 R002.0945;22125 R003.0973;22300 R002.0946;19072 R003.098\
    7;19243 R002.0947;22775 R003.0974;22863 R002.0948;25676 R003.1009;25708 R002.0949;25879 R003.0\
    975;25935 R002.0950;26185 R003.0988;26251 R002.0951;26866 R003.0976;26944 R002.0952;27531 R003\
    .0998;27586 R003.0961;28336 R003.0981;28402 R003.0962;27837 R003.0991;27903 R003.0963;29027 R0\
    03.0982;29070 R003.0964;29124 R003.0996;29190 R003.0965;29256 R003.0983;29334 R003.0966;29400 \
    R003.0992;29478 R003.0967;29556 R003.0984;29647 R003.0968"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05318 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (52615) 8388608, degreeTerms% "05318 1;05319 \
    -1;21835 -1;24187 -1;22241 -1;24249 -1;24659 -1;24836 -1;25798 -1;26472 -1;25993 -1;26555 \
    -1;26127 -1;26676 -1;28159 -1;28225 -1;28943 -1;28989 -1;27531 -1;27586 -1;28336 -1;28402 \
    -1;27837 -1;27903 -1;29027 -1;29070 -1;29124 -1;29190 -1;29256 -1;29334 -1;29400 -1;29478 \
    -1;29556 -1;29647 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05319 R002.0936;21835 R003.0999;24187 R002.0953;22241 R003.0977;24249 R002.0954;24659 R003.101\
    1;24836 R002.0955;25798 R003.0978;26472 R002.0956;25993 R003.0995;26555 R002.0957;26127 R003.0\
    979;26676 R002.0958;28159 R003.0990;28225 R002.0959;28943 R003.0980;28989 R003.0960;27531 R003\
    .0998;27586 R003.0961;28336 R003.0981;28402 R003.0962;27837 R003.0991;27903 R003.0963;29027 R0\
    03.0982;29070 R003.0964;29124 R003.0996;29190 R003.0965;29256 R003.0983;29334 R003.0966;29400 \
    R003.0992;29478 R003.0967;29556 R003.0984;29647 R003.0968"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02191 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-4097717) 67108864, degreeTerms% "02191 1;02195 \
    -1;05331 -1;06569 -1;07558 -1;09026 -1;08773 -1;09282 -1;12077 -1;12196 -1;09973 -1;12727 -1;1\
    1064 -1;13457 -1;13582 -1;13785 -1;14022 -1;14298 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02195 P003.0966;05331 P003.0983;06569 P003.0968;07558 P003.0984;09026 P003.0970;08773 P003.098\
    5;09282 P003.0972;12077 P003.0986;12196 P003.0974;09973 P003.0987;12727 P003.0999;11064 P003.0\
    988;13457 P003.1000;13582 P003.0989;13785 P003.0980;14022 P003.0990;14298 P003.0982"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02191 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-397147) 33554432, degreeTerms% "02191 1;02200 -\
    1;04618 -1;06569 -1;06582 -1;09026 -1;06751 -1;09282 -1;09294 -1;12196 -1;12369 -1;12727 -1;12\
    731 -1;13457 -1;12950 -1;13785 -1;13797 -1;14298 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02200 P003.0966;04618 P003.0967;06569 P003.0968;06582 P003.0969;09026 P003.0970;06751 P003.097\
    1;09282 P003.0972;09294 P003.0973;12196 P003.0974;12369 P003.0975;12727 P003.0999;12731 P003.0\
    977;13457 P003.1000;12950 P003.0979;13785 P003.0980;13797 P003.0981;14298 P003.0982"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02191 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2771079) 67108864, degreeTerms% "02191 1;02194 \
    -1;05399 -1;07558 -1;06582 -1;09026 -1;08792 -1;12077 -1;09294 -1;12196 -1;10021 -1;11064 -1;1\
    2731 -1;13457 -1;13594 -1;14022 -1;13797 -1;14298 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02194 P003.0966;05399 P003.0991;06582 P003.0969;07558 P003.0984;09026 P003.0970;08792 P003.099\
    2;09294 P003.0973;12077 P003.0986;12196 P003.0974;10021 P003.0993;12731 P003.0977;11064 P003.0\
    988;13457 P003.1000;13594 P003.0994;13797 P003.0981;14022 P003.0990;14298 P003.0982"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02191 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-3363415) 33554432, degreeTerms% "02191 1;02193 \
    -1;05854 -1;08773 -1;06751 -1;09282 -1;08792 -1;12077 -1;09294 -1;12196 -1;12769 -1;13582 -1;1\
    2950 -1;13785 -1;13594 -1;14022 -1;13797 -1;14298 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02193 P003.0966;05854 P003.1006;06751 P003.0971;08773 P003.0985;09282 P003.0972;08792 P003.099\
    2;09294 P003.0973;12077 P003.0986;12196 P003.0974;12769 P003.1003;12950 P003.0979;13582 P003.0\
    989;13785 P003.0980;13594 P003.0994;13797 P003.0981;14022 P003.0990;14298 P003.0982"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02191 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-473815) 16777216, degreeTerms% "02191 1;02192 -\
    1;08568 -1;09973 -1;12369 -1;12727 -1;10021 -1;11064 -1;12731 -1;13457 -1;12769 -1;13582 -1;12\
    950 -1;13785 -1;13594 -1;14022 -1;13797 -1;14298 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02192 P003.0966;08568 P003.0997;12369 P003.0975;09973 P003.0987;12727 P003.0999;10021 P003.099\
    3;12731 P003.0977;11064 P003.0988;13457 P003.1000;12769 P003.1003;12950 P003.0979;13582 P003.0\
    989;13785 P003.0980;13594 P003.0994;13797 P003.0981;14022 P003.0990;14298 P003.0982"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05325 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-2337893) 67108864, degreeTerms% "05325 1;05\
    331 -1;16320 -1;16991 -1;17099 -1;18588 -1;18169 -1;18897 -1;22008 -1;22633 -1;18326 -1;22\
    303 -1;19245 -1;22866 -1;25709 -1;25936 -1;26253 -1;26945 -1;24193 -1;24254 -1;24839 -1;26\
    478 -1;26563 -1;26684 -1;28226 -1;28990 -1;27588 -1;28404 -1;27905 -1;29072 -1;29191 -1;29\
    335 -1;29479 -1;29648 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05331 R002.0936;16320 R002.0937;16991 R002.0938;17099 R002.0939;18588 R002.0940;18169 R002.094\
    1;18897 R002.0942;22008 R002.0943;22633 R002.0944;18326 R002.0945;22303 R002.0946;19245 R002.0\
    947;22866 R002.0948;25709 R002.0949;25936 R002.0950;26253 R002.0951;26945 R002.0952;24193 R002\
    .0953;24254 R003.1000;24839 R002.0955;26478 R003.1001;26563 R002.0957;26684 R002.0958;28226 R0\
    02.0959;28990 R003.0960;27588 R003.0961;28404 R003.0962;27905 R003.0963;29072 R003.0964;29191 \
    R003.0965;29335 R003.0966;29479 R003.0967;29648 R003.0968"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05325 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (240543) 16777216, degreeTerms% "05325 1;05330 -\
    1;16453 -1;16991 -1;18422 -1;18588 -1;18492 -1;18897 -1;22565 -1;22633 -1;22127 -1;22303 -1;22\
    779 -1;22866 -1;25880 -1;25936 -1;26867 -1;26945 -1;22254 -1;24254 -1;25813 -1;26478 -1;26134 \
    -1;26684 -1;28944 -1;28990 -1;28338 -1;28404 -1;29029 -1;29072 -1;29257 -1;29335 -1;29557 -1;2\
    9648 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05330 R002.0936;16453 R003.0969;16991 R002.0938;18422 R003.0970;18588 R002.0940;18492 R003.097\
    1;18897 R002.0942;22565 R003.0972;22633 R002.0944;22127 R003.0973;22303 R002.0946;22779 R003.0\
    974;22866 R002.0948;25880 R003.0975;25936 R002.0950;26867 R003.0976;26945 R002.0952;22254 R003\
    .0977;24254 R003.1000;25813 R003.0978;26478 R003.1001;26134 R003.0979;26684 R002.0958;28944 R0\
    03.0980;28990 R003.0960;28338 R003.0981;28404 R003.0962;29029 R003.0982;29072 R003.0964;29257 \
    R003.0983;29335 R003.0966;29557 R003.0984;29648 R003.0968"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05325 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-349099) 67108864, degreeTerms% "05325 1;05\
    329 -1;16891 -1;17099 -1;18422 -1;18588 -1;21878 -1;22008 -1;22565 -1;22633 -1;19075 -1;19\
    245 -1;22779 -1;22866 -1;26187 -1;26253 -1;26867 -1;26945 -1;24670 -1;24839 -1;25813 -1;26\
    478 -1;28160 -1;28226 -1;28944 -1;28990 -1;27839 -1;27905 -1;29029 -1;29072 -1;29401 -1;29\
    479 -1;29557 -1;29648 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05329 R002.0936;16891 R003.0985;17099 R002.0939;18422 R003.0970;18588 R002.0940;21878 R003.098\
    6;22008 R002.0943;22565 R003.0972;22633 R002.0944;19075 R003.0987;19245 R002.0947;22779 R003.0\
    974;22866 R002.0948;26187 R003.0988;26253 R002.0951;26867 R003.0976;26945 R002.0952;24670 R003\
    .0989;24839 R002.0955;25813 R003.0978;26478 R003.1001;28160 R003.0990;28226 R002.0959;28944 R0\
    03.0980;28990 R003.0960;27839 R003.0991;27905 R003.0963;29029 R003.0982;29072 R003.0964;29401 \
    R003.0992;29479 R003.0967;29557 R003.0984;29648 R003.0968"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05325 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-39369) 8388608, degreeTerms% "05325 1;0532\
    8 -1;17949 -1;18169 -1;18492 -1;18897 -1;21878 -1;22008 -1;22565 -1;22633 -1;25674 -1;2570\
    9 -1;25880 -1;25936 -1;26187 -1;26253 -1;26867 -1;26945 -1;26000 -1;26563 -1;26134 -1;2668\
    4 -1;28160 -1;28226 -1;28944 -1;28990 -1;29125 -1;29191 -1;29257 -1;29335 -1;29401 -1;2947\
    9 -1;29557 -1;29648 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05328 R002.0936;17949 R003.1008;18169 R002.0941;18492 R003.0971;18897 R002.0942;21878 R003.098\
    6;22008 R002.0943;22565 R003.0972;22633 R002.0944;25674 R003.1009;25709 R002.0949;25880 R003.0\
    975;25936 R002.0950;26187 R003.0988;26253 R002.0951;26867 R003.0976;26945 R002.0952;26000 R003\
    .0995;26563 R002.0957;26134 R003.0979;26684 R002.0958;28160 R003.0990;28226 R002.0959;28944 R0\
    03.0980;28990 R003.0960;29125 R003.0996;29191 R003.0965;29257 R003.0983;29335 R003.0966;29401 \
    R003.0992;29479 R003.0967;29557 R003.0984;29648 R003.0968"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05325 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-883321) 33554432, degreeTerms% "05325 1;05\
    327 -1;18136 -1;18326 -1;22127 -1;22303 -1;19075 -1;19245 -1;22779 -1;22866 -1;25674 -1;25\
    709 -1;25880 -1;25936 -1;26187 -1;26253 -1;26867 -1;26945 -1;27533 -1;27588 -1;28338 -1;28\
    404 -1;27839 -1;27905 -1;29029 -1;29072 -1;29125 -1;29191 -1;29257 -1;29335 -1;29401 -1;29\
    479 -1;29557 -1;29648 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05327 R002.0936;18136 R003.0997;18326 R002.0945;22127 R003.0973;22303 R002.0946;19075 R003.098\
    7;19245 R002.0947;22779 R003.0974;22866 R002.0948;25674 R003.1009;25709 R002.0949;25880 R003.0\
    975;25936 R002.0950;26187 R003.0988;26253 R002.0951;26867 R003.0976;26945 R002.0952;27533 R003\
    .0998;27588 R003.0961;28338 R003.0981;28404 R003.0962;27839 R003.0991;27905 R003.0963;29029 R0\
    03.0982;29072 R003.0964;29125 R003.0996;29191 R003.0965;29257 R003.0983;29335 R003.0966;29401 \
    R003.0992;29479 R003.0967;29557 R003.0984;29648 R003.0968"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05325 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (368143) 33554432, degreeTerms% "05325 1;05326 -\
    1;21841 -1;24193 -1;22254 -1;24254 -1;24670 -1;24839 -1;25813 -1;26478 -1;26000 -1;26563 -1;26\
    134 -1;26684 -1;28160 -1;28226 -1;28944 -1;28990 -1;27533 -1;27588 -1;28338 -1;28404 -1;27839 \
    -1;27905 -1;29029 -1;29072 -1;29125 -1;29191 -1;29257 -1;29335 -1;29401 -1;29479 -1;29557 -1;2\
    9648 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05326 R002.0936;21841 R003.0999;24193 R002.0953;22254 R003.0977;24254 R003.1000;24670 R003.098\
    9;24839 R002.0955;25813 R003.0978;26478 R003.1001;26000 R003.0995;26563 R002.0957;26134 R003.0\
    979;26684 R002.0958;28160 R003.0990;28226 R002.0959;28944 R003.0980;28990 R003.0960;27533 R003\
    .0998;27588 R003.0961;28338 R003.0981;28404 R003.0962;27839 R003.0991;27905 R003.0963;29029 R0\
    03.0982;29072 R003.0964;29125 R003.0996;29191 R003.0965;29257 R003.0983;29335 R003.0966;29401 \
    R003.0992;29479 R003.0967;29557 R003.0984;29648 R003.0968"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00645 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-687149) 33554432, degreeTerms% "00645 1;00651 \
    -1;01595 -1;03019 -1;01815 -1;03489 -1;02878 -1;03579 -1;03404 -1;03741 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00651 P001.0478;01595 P002.0768;01815 P002.0909;02878 P002.0821;03404 P002.0771;03019 P002.082\
    9;03489 P003.1007;03579 P002.0822;03741 P002.0775"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 1 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7,
    row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows05504
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05520


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00645 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-138913) 8388608, degreeTerms% "00645 1;0064\
    6 -1;02274 -1;03019 -1;03013 -1;03489 -1;03119 -1;03579 -1;03569 -1;03741 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00646 P001.0478;02274 P002.0814;03013 P002.0820;03019 P002.0829;03489 P003.1007;03119 P002.078\
    1;03569 P002.0813;03579 P002.0822;03741 P002.0775"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00645 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2095775) 67108864, degreeTerms% "00645 1;00655 \
    -1;01590 -1;01815 -1;03013 -1;03489 -1;02869 -1;03404 -1;03569 -1;03741 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00655 P001.0478;01590 P002.0776;01815 P002.0909;02869 P002.0817;03404 P002.0771;03013 P002.082\
    0;03489 P003.1007;03569 P002.0813;03741 P002.0775"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00645 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1470013) 67108864, degreeTerms% "00645 1;00648 \
    -1;02057 -1;02878 -1;03119 -1;03579 -1;02869 -1;03404 -1;03569 -1;03741 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00648 P001.0478;02057 P002.0780;02869 P002.0817;02878 P002.0821;03404 P002.0771;03119 P002.078\
    1;03569 P002.0813;03579 P002.0822;03741 P002.0775"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02266 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-431273) 16777216, degreeTerms% "02266 1;02269 -\
    1;05338 -1;06632 -1;07546 -1;09086 -1;08829 -1;09316 -1;12118 -1;12233 -1;09966 -1;12723 -1;11\
    057 -1;13453 -1;13615 -1;13818 -1;14048 -1;14324 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02269 P003.0966;05338 P003.0991;06632 P003.0969;07546 P003.0984;09086 P003.0970;08829 P003.099\
    2;09316 P003.0973;12118 P003.0986;12233 P003.0974;09966 P003.0993;12723 P003.1002;11057 P003.0\
    988;13453 P003.0978;13615 P003.0994;13818 P003.0981;14048 P003.0990;14324 P003.0982"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02266 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-47665) 1048576, degreeTerms% "02266 1;02274 -1;\
    04640 -1;06632 -1;06631 -1;09086 -1;06776 -1;09316 -1;09314 -1;12233 -1;12443 -1;12723 -1;1272\
    2 -1;13453 -1;13013 -1;13818 -1;13816 -1;14324 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02274 P003.0966;04640 P003.0967;06631 P003.0968;06632 P003.0969;09086 P003.0970;06776 P003.097\
    1;09314 P003.0972;09316 P003.0973;12233 P003.0974;12443 P003.0975;12722 P003.0976;12723 P003.1\
    002;13453 P003.0978;13013 P003.0979;13816 P003.0980;13818 P003.0981;14324 P003.0982"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02266 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-780161) 33554432, degreeTerms% "02266 1;02270 -\
    1;05336 -1;07546 -1;06631 -1;09086 -1;08827 -1;12118 -1;09314 -1;12233 -1;09965 -1;11057 -1;12\
    722 -1;13453 -1;13613 -1;14048 -1;13816 -1;14324 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02270 P003.0966;05336 P003.0983;06631 P003.0968;07546 P003.0984;09086 P003.0970;08827 P003.098\
    5;09314 P003.0972;12118 P003.0986;12233 P003.0974;09965 P003.0987;12722 P003.0976;11057 P003.0\
    988;13453 P003.0978;13613 P003.0989;13816 P003.0980;14048 P003.0990;14324 P003.0982"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02266 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-385493) 16777216, degreeTerms% "02266 1;02268 -\
    1;05831 -1;08829 -1;06776 -1;09316 -1;08827 -1;12118 -1;09314 -1;12233 -1;12755 -1;13615 -1;13\
    013 -1;13818 -1;13613 -1;14048 -1;13816 -1;14324 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02268 P003.0966;05831 P003.1006;06776 P003.0971;08827 P003.0985;09314 P003.0972;08829 P003.099\
    2;09316 P003.0973;12118 P003.0986;12233 P003.0974;12755 P003.1003;13013 P003.0979;13613 P003.0\
    989;13816 P003.0980;13615 P003.0994;13818 P003.0981;14048 P003.0990;14324 P003.0982"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02266 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-617735) 67108864, degreeTerms% "02266 1;02267 -\
    1;08654 -1;09966 -1;12443 -1;12723 -1;09965 -1;11057 -1;12722 -1;13453 -1;12755 -1;13615 -1;13\
    013 -1;13818 -1;13613 -1;14048 -1;13816 -1;14324 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02267 P003.0966;08654 P003.0997;12443 P003.0975;09965 P003.0987;12722 P003.0976;09966 P003.099\
    3;12723 P003.1002;11057 P003.0988;13453 P003.0978;12755 P003.1003;13013 P003.0979;13613 P003.0\
    989;13816 P003.0980;13615 P003.0994;13818 P003.0981;14048 P003.0990;14324 P003.0982"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01581 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-118445) 8388608, degreeTerms% "01581 1;0159\
    5 -1;04170 -1;05778 -1;04414 -1;06932 -1;05722 -1;08504 -1;06884 -1;09427 -1;07368 -1;1017\
    4 -1;08002 -1;10868 -1;10125 -1;11383 -1;10812 -1;11720 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01595 P002.0776;04170 P002.0782;04414 R003.1004;05722 P002.0823;06884 P002.0785;05778 P002.082\
    4;06932 R003.1005;08504 P002.0815;09427 P002.0789;07368 P002.0790;08002 P002.0791;10125 P002.0\
    792;10812 P002.0793;10174 P002.0825;10868 P002.0826;11383 P002.0796;11720 P002.0797"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01581 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1115247) 67108864, degreeTerms% "01581 1;01583 \
    -1;05337 -1;05778 -1;06540 -1;06932 -1;08368 -1;08504 -1;09246 -1;09427 -1;09963 -1;10174 -1;1\
    0603 -1;10868 -1;11158 -1;11383 -1;11565 -1;11720 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01583 P002.0776;05337 P002.0816;05778 P002.0824;06540 P002.0800;06932 R003.1005;08368 P002.080\
    8;08504 P002.0815;09246 P002.0801;09427 P002.0789;09963 P002.0812;10174 P002.0825;10603 P002.0\
    804;10868 P002.0826;11158 P002.0810;11383 P002.0796;11565 P002.0805;11720 P002.0797"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01581 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-231875) 8388608, degreeTerms% "01581 1;01590 -\
    1;04294 -1;04414 -1;06540 -1;06932 -1;06482 -1;06884 -1;09246 -1;09427 -1;07692 -1;08002 -1;10\
    603 -1;10868 -1;10503 -1;10812 -1;11565 -1;11720 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01590 P002.0776;04294 P002.0798;04414 R003.1004;06482 P002.0799;06884 P002.0785;06540 P002.080\
    0;06932 R003.1005;09246 P002.0801;09427 P002.0789;07692 P002.0802;08002 P002.0791;10503 P002.0\
    803;10812 P002.0793;10603 P002.0804;10868 P002.0826;11565 P002.0805;11720 P002.0797"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01581 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-279415) 8388608, degreeTerms% "01581 1;01586 -\
    1;05244 -1;05722 -1;08368 -1;08504 -1;06482 -1;06884 -1;09246 -1;09427 -1;09877 -1;10125 -1;11\
    158 -1;11383 -1;10503 -1;10812 -1;11565 -1;11720 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01586 P002.0776;05244 P002.0807;05722 P002.0823;06482 P002.0799;06884 P002.0785;08368 P002.080\
    8;08504 P002.0815;09246 P002.0801;09427 P002.0789;09877 P002.0809;10125 P002.0792;10503 P002.0\
    803;10812 P002.0793;11158 P002.0810;11383 P002.0796;11565 P002.0805;11720 P002.0797"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01581 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-114311) 16777216, degreeTerms% "01581 1;01582 \
    -1;07169 -1;07368 -1;09963 -1;10174 -1;07692 -1;08002 -1;10603 -1;10868 -1;09877 -1;10125 -1;1\
    1158 -1;11383 -1;10503 -1;10812 -1;11565 -1;11720 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01582 P002.0776;07169 P002.0811;07368 P002.0790;07692 P002.0802;08002 P002.0791;09877 P002.080\
    9;10125 P002.0792;10503 P002.0803;10812 P002.0793;09963 P002.0812;10174 P002.0825;10603 P002.0\
    804;10868 P002.0826;11158 P002.0810;11383 P002.0796;11565 P002.0805;11720 P002.0797"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05332 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (875283) 67108864, degreeTerms% "05332 1;05338 -\
    1;16321 -1;16992 -1;17097 -1;18590 -1;18170 -1;18898 -1;22009 -1;22635 -1;18325 -1;22301 -1;19\
    244 -1;22864 -1;25712 -1;25939 -1;26252 -1;26946 -1;24207 -1;24265 -1;24838 -1;26492 -1;26581 \
    -1;26702 -1;28227 -1;28991 -1;27587 -1;28403 -1;27904 -1;29071 -1;29192 -1;29336 -1;29480 -1;2\
    9649 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05338 R002.0936;16321 R002.0937;16992 R002.0938;17097 R002.0939;18590 R002.0940;18170 R002.094\
    1;18898 R002.0942;22009 R002.0943;22635 R002.0944;18325 R002.0945;22301 R002.0946;19244 R002.0\
    947;22864 R002.0948;25712 R002.0949;25939 R002.0950;26252 R002.0951;26946 R002.0952;24207 R002\
    .0953;24265 R003.1000;24838 R002.0955;26492 R003.1001;26581 R002.0957;26702 R002.0958;28227 R0\
    02.0959;28991 R003.0960;27587 R003.0961;28403 R003.0962;27904 R003.0963;29071 R003.0964;29192 \
    R003.0965;29336 R003.0966;29480 R003.0967;29649 R003.0968"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05332 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (260867) 67108864, degreeTerms% "05332 1;05337 -\
    1;16462 -1;16992 -1;18424 -1;18590 -1;18500 -1;18898 -1;22567 -1;22635 -1;22126 -1;22301 -1;22\
    777 -1;22864 -1;25883 -1;25939 -1;26868 -1;26946 -1;22269 -1;24265 -1;25830 -1;26492 -1;26144 \
    -1;26702 -1;28945 -1;28991 -1;28337 -1;28403 -1;29028 -1;29071 -1;29258 -1;29336 -1;29558 -1;2\
    9649 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05337 R002.0936;16462 R003.0969;16992 R002.0938;18424 R003.0970;18590 R002.0940;18500 R003.097\
    1;18898 R002.0942;22567 R003.0972;22635 R002.0944;22126 R003.0973;22301 R002.0946;22777 R003.0\
    974;22864 R002.0948;25883 R003.0975;25939 R002.0950;26868 R003.0976;26946 R002.0952;22269 R003\
    .0977;24265 R003.1000;25830 R003.0978;26492 R003.1001;26144 R003.0979;26702 R002.0958;28945 R0\
    03.0980;28991 R003.0960;28337 R003.0981;28403 R003.0962;29028 R003.0982;29071 R003.0964;29258 \
    R003.0983;29336 R003.0966;29558 R003.0984;29649 R003.0968"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05332 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-558423) 33554432, degreeTerms% "05332 1;05\
    336 -1;16889 -1;17097 -1;18424 -1;18590 -1;21879 -1;22009 -1;22567 -1;22635 -1;19074 -1;19\
    244 -1;22777 -1;22864 -1;26186 -1;26252 -1;26868 -1;26946 -1;24669 -1;24838 -1;25830 -1;26\
    492 -1;28161 -1;28227 -1;28945 -1;28991 -1;27838 -1;27904 -1;29028 -1;29071 -1;29402 -1;29\
    480 -1;29558 -1;29649 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05336 R002.0936;16889 R003.0985;17097 R002.0939;18424 R003.0970;18590 R002.0940;21879 R003.098\
    6;22009 R002.0943;22567 R003.0972;22635 R002.0944;19074 R003.0987;19244 R002.0947;22777 R003.0\
    974;22864 R002.0948;26186 R003.0988;26252 R002.0951;26868 R003.0976;26946 R002.0952;24669 R003\
    .0989;24838 R002.0955;25830 R003.0978;26492 R003.1001;28161 R003.0990;28227 R002.0959;28945 R0\
    03.0980;28991 R003.0960;27838 R003.0991;27904 R003.0963;29028 R003.0982;29071 R003.0964;29402 \
    R003.0992;29480 R003.0967;29558 R003.0984;29649 R003.0968"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 2 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7,
    row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows05520
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05536


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05332 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-340101) 33554432, degreeTerms% "05332 1;05335 -\
    1;17946 -1;18170 -1;18500 -1;18898 -1;21879 -1;22009 -1;22567 -1;22635 -1;25672 -1;25712 -1;25\
    883 -1;25939 -1;26186 -1;26252 -1;26868 -1;26946 -1;26010 -1;26581 -1;26144 -1;26702 -1;28161 \
    -1;28227 -1;28945 -1;28991 -1;29126 -1;29192 -1;29258 -1;29336 -1;29402 -1;29480 -1;29558 -1;2\
    9649 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05335 R002.0936;17946 R003.1008;18170 R002.0941;18500 R003.0971;18898 R002.0942;21879 R003.098\
    6;22009 R002.0943;22567 R003.0972;22635 R002.0944;25672 R003.1009;25712 R002.0949;25883 R003.0\
    975;25939 R002.0950;26186 R003.0988;26252 R002.0951;26868 R003.0976;26946 R002.0952;26010 R003\
    .0995;26581 R002.0957;26144 R003.0979;26702 R002.0958;28161 R003.0990;28227 R002.0959;28945 R0\
    03.0980;28991 R003.0960;29126 R003.0996;29192 R003.0965;29258 R003.0983;29336 R003.0966;29402 \
    R003.0992;29480 R003.0967;29558 R003.0984;29649 R003.0968"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05332 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-140867) 16777216, degreeTerms% "05332 1;05334 -\
    1;18139 -1;18325 -1;22126 -1;22301 -1;19074 -1;19244 -1;22777 -1;22864 -1;25672 -1;25712 -1;25\
    883 -1;25939 -1;26186 -1;26252 -1;26868 -1;26946 -1;27532 -1;27587 -1;28337 -1;28403 -1;27838 \
    -1;27904 -1;29028 -1;29071 -1;29126 -1;29192 -1;29258 -1;29336 -1;29402 -1;29480 -1;29558 -1;2\
    9649 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05334 R002.0936;18139 R003.0997;18325 R002.0945;22126 R003.0973;22301 R002.0946;19074 R003.098\
    7;19244 R002.0947;22777 R003.0974;22864 R002.0948;25672 R003.1009;25712 R002.0949;25883 R003.0\
    975;25939 R002.0950;26186 R003.0988;26252 R002.0951;26868 R003.0976;26946 R002.0952;27532 R003\
    .0998;27587 R003.0961;28337 R003.0981;28403 R003.0962;27838 R003.0991;27904 R003.0963;29028 R0\
    03.0982;29071 R003.0964;29126 R003.0996;29192 R003.0965;29258 R003.0983;29336 R003.0966;29402 \
    R003.0992;29480 R003.0967;29558 R003.0984;29649 R003.0968"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05332 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-936277) 67108864, degreeTerms% "05332 1;05333 -\
    1;21856 -1;24207 -1;22269 -1;24265 -1;24669 -1;24838 -1;25830 -1;26492 -1;26010 -1;26581 -1;26\
    144 -1;26702 -1;28161 -1;28227 -1;28945 -1;28991 -1;27532 -1;27587 -1;28337 -1;28403 -1;27838 \
    -1;27904 -1;29028 -1;29071 -1;29126 -1;29192 -1;29258 -1;29336 -1;29402 -1;29480 -1;29558 -1;2\
    9649 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05333 R002.0936;21856 R003.0999;24207 R002.0953;22269 R003.0977;24265 R003.1000;24669 R003.098\
    9;24838 R002.0955;25830 R003.0978;26492 R003.1001;26010 R003.0995;26581 R002.0957;26144 R003.0\
    979;26702 R002.0958;28161 R003.0990;28227 R002.0959;28945 R003.0980;28991 R003.0960;27532 R003\
    .0998;27587 R003.0961;28337 R003.0981;28403 R003.0962;27838 R003.0991;27904 R003.0963;29028 R0\
    03.0982;29071 R003.0964;29126 R003.0996;29192 R003.0965;29258 R003.0983;29336 R003.0966;29402 \
    R003.0992;29480 R003.0967;29558 R003.0984;29649 R003.0968"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01623 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-454599) 67108864, degreeTerms% "01623 1;01633 -\
    1;04183 -1;05783 -1;04427 -1;06944 -1;05782 -1;08516 -1;06943 -1;09441 -1;07326 -1;10141 -1;07\
    950 -1;10828 -1;10139 -1;11397 -1;10826 -1;11734 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01633 P002.0776;04183 P002.0782;04427 R003.1004;05782 P002.0784;06943 P002.0785;05783 P002.078\
    6;06944 R003.1005;08516 P002.0788;09441 P002.0789;07326 P002.0790;07950 P002.0791;10139 P002.0\
    792;10826 P002.0793;10141 P002.0794;10828 P002.0795;11397 P002.0796;11734 P002.0797"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01623 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-575831) 16777216, degreeTerms% "01623 1;01625 -\
    1;05344 -1;05783 -1;06554 -1;06944 -1;08422 -1;08516 -1;09274 -1;09441 -1;09907 -1;10141 -1;10\
    533 -1;10828 -1;11172 -1;11397 -1;11579 -1;11734 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01625 P002.0776;05344 P002.0816;05783 P002.0786;06554 P002.0800;06944 R003.1005;08422 P002.080\
    8;08516 P002.0788;09274 P002.0801;09441 P002.0789;09907 P002.0812;10141 P002.0794;10533 P002.0\
    804;10828 P002.0795;11172 P002.0810;11397 P002.0796;11579 P002.0805;11734 P002.0797"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01623 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-487823) 67108864, degreeTerms% "01623 1;01629 -\
    1;04311 -1;04427 -1;06554 -1;06944 -1;06552 -1;06943 -1;09274 -1;09441 -1;07649 -1;07950 -1;10\
    533 -1;10828 -1;10531 -1;10826 -1;11579 -1;11734 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01629 P002.0776;04311 P002.0798;04427 R003.1004;06552 P002.0799;06943 P002.0785;06554 P002.080\
    0;06944 R003.1005;09274 P002.0801;09441 P002.0789;07649 P002.0802;07950 P002.0791;10531 P002.0\
    803;10826 P002.0793;10533 P002.0804;10828 P002.0795;11579 P002.0805;11734 P002.0797"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01623 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-3973585) 67108864, degreeTerms% "01623 1;01626 \
    -1;05342 -1;05782 -1;08422 -1;08516 -1;06552 -1;06943 -1;09274 -1;09441 -1;09905 -1;10139 -1;1\
    1172 -1;11397 -1;10531 -1;10826 -1;11579 -1;11734 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01626 P002.0776;05342 P002.0807;05782 P002.0784;06552 P002.0799;06943 P002.0785;08422 P002.080\
    8;08516 P002.0788;09274 P002.0801;09441 P002.0789;09905 P002.0809;10139 P002.0792;10531 P002.0\
    803;10826 P002.0793;11172 P002.0810;11397 P002.0796;11579 P002.0805;11734 P002.0797"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01623 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-4747) 2097152, degreeTerms% "01623 1;01624 -1;0\
    7130 -1;07326 -1;09907 -1;10141 -1;07649 -1;07950 -1;10533 -1;10828 -1;09905 -1;10139 -1;1117\
    2 -1;11397 -1;10531 -1;10826 -1;11579 -1;11734 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01624 P002.0776;07130 P002.0811;07326 P002.0790;07649 P002.0802;07950 P002.0791;09905 P002.080\
    9;10139 P002.0792;10531 P002.0803;10826 P002.0793;09907 P002.0812;10141 P002.0794;10533 P002.0\
    804;10828 P002.0795;11172 P002.0810;11397 P002.0796;11579 P002.0805;11734 P002.0797"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05339 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (948201) 67108864, degreeTerms% "05339 1;0534\
    5 -1;16322 -1;16999 -1;17100 -1;18591 -1;18185 -1;18907 -1;22012 -1;22636 -1;18328 -1;2230\
    5 -1;19246 -1;22867 -1;25713 -1;25940 -1;26254 -1;26947 -1;24201 -1;24262 -1;24828 -1;2648\
    8 -1;26587 -1;26708 -1;28228 -1;28992 -1;27589 -1;28405 -1;27906 -1;29073 -1;29193 -1;2933\
    7 -1;29481 -1;29650 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05345 R002.0936;16322 R002.0937;16999 R002.0938;17100 R002.0939;18591 R002.0940;18185 R002.094\
    1;18907 R002.0942;22012 R002.0943;22636 R002.0944;18328 R002.0945;22305 R002.0946;19246 R002.0\
    947;22867 R002.0948;25713 R002.0949;25940 R002.0950;26254 R002.0951;26947 R002.0952;24201 R002\
    .0953;24262 R002.0954;24828 R002.0955;26488 R002.0956;26587 R002.0957;26708 R002.0958;28228 R0\
    02.0959;28992 R003.0960;27589 R003.0961;28405 R003.0962;27906 R003.0963;29073 R003.0964;29193 \
    R003.0965;29337 R003.0966;29481 R003.0967;29650 R003.0968"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05339 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-2930897) 67108864, degreeTerms% "05339 1;05\
    344 -1;16463 -1;16999 -1;18425 -1;18591 -1;18506 -1;18907 -1;22569 -1;22636 -1;22129 -1;22\
    305 -1;22781 -1;22867 -1;25892 -1;25940 -1;26869 -1;26947 -1;22256 -1;24262 -1;25823 -1;26\
    488 -1;26146 -1;26708 -1;28946 -1;28992 -1;28339 -1;28405 -1;29030 -1;29073 -1;29259 -1;29\
    337 -1;29559 -1;29650 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05344 R002.0936;16463 R003.0969;16999 R002.0938;18425 R003.0970;18591 R002.0940;18506 R003.097\
    1;18907 R002.0942;22569 R003.0972;22636 R002.0944;22129 R003.0973;22305 R002.0946;22781 R003.0\
    974;22867 R002.0948;25892 R003.0975;25940 R002.0950;26869 R003.0976;26947 R002.0952;22256 R003\
    .0977;24262 R002.0954;25823 R003.0978;26488 R002.0956;26146 R003.0979;26708 R002.0958;28946 R0\
    03.0980;28992 R003.0960;28339 R003.0981;28405 R003.0962;29030 R003.0982;29073 R003.0964;29259 \
    R003.0983;29337 R003.0966;29559 R003.0984;29650 R003.0968"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05339 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (177835) 33554432, degreeTerms% "05339 1;05343 -\
    1;16892 -1;17100 -1;18425 -1;18591 -1;21882 -1;22012 -1;22569 -1;22636 -1;19077 -1;19246 -1;22\
    781 -1;22867 -1;26188 -1;26254 -1;26869 -1;26947 -1;24662 -1;24828 -1;25823 -1;26488 -1;28162 \
    -1;28228 -1;28946 -1;28992 -1;27840 -1;27906 -1;29030 -1;29073 -1;29403 -1;29481 -1;29559 -1;2\
    9650 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05343 R002.0936;16892 R003.0985;17100 R002.0939;18425 R003.0970;18591 R002.0940;21882 R003.098\
    6;22012 R002.0943;22569 R003.0972;22636 R002.0944;19077 R003.0987;19246 R002.0947;22781 R003.0\
    974;22867 R002.0948;26188 R003.0988;26254 R002.0951;26869 R003.0976;26947 R002.0952;24662 R003\
    .0989;24828 R002.0955;25823 R003.0978;26488 R002.0956;28162 R003.0990;28228 R002.0959;28946 R0\
    03.0980;28992 R003.0960;27840 R003.0991;27906 R003.0963;29030 R003.0982;29073 R003.0964;29403 \
    R003.0992;29481 R003.0967;29559 R003.0984;29650 R003.0968"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05339 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1070553) 16777216, degreeTerms% "05339 1;0\
    5342 -1;17954 -1;18185 -1;18506 -1;18907 -1;21882 -1;22012 -1;22569 -1;22636 -1;25682 -1;2\
    5713 -1;25892 -1;25940 -1;26188 -1;26254 -1;26869 -1;26947 -1;26012 -1;26587 -1;26146 -1;2\
    6708 -1;28162 -1;28228 -1;28946 -1;28992 -1;29127 -1;29193 -1;29259 -1;29337 -1;29403 -1;2\
    9481 -1;29559 -1;29650 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05342 R002.0936;17954 R003.0993;18185 R002.0941;18506 R003.0971;18907 R002.0942;21882 R003.098\
    6;22012 R002.0943;22569 R003.0972;22636 R002.0944;25682 R003.0994;25713 R002.0949;25892 R003.0\
    975;25940 R002.0950;26188 R003.0988;26254 R002.0951;26869 R003.0976;26947 R002.0952;26012 R003\
    .0995;26587 R002.0957;26146 R003.0979;26708 R002.0958;28162 R003.0990;28228 R002.0959;28946 R0\
    03.0980;28992 R003.0960;29127 R003.0996;29193 R003.0965;29259 R003.0983;29337 R003.0966;29403 \
    R003.0992;29481 R003.0967;29559 R003.0984;29650 R003.0968"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05339 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1328729) 67108864, degreeTerms% "05339 1;0\
    5341 -1;18140 -1;18328 -1;22129 -1;22305 -1;19077 -1;19246 -1;22781 -1;22867 -1;25682 -1;2\
    5713 -1;25892 -1;25940 -1;26188 -1;26254 -1;26869 -1;26947 -1;27534 -1;27589 -1;28339 -1;2\
    8405 -1;27840 -1;27906 -1;29030 -1;29073 -1;29127 -1;29193 -1;29259 -1;29337 -1;29403 -1;2\
    9481 -1;29559 -1;29650 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05341 R002.0936;18140 R003.0997;18328 R002.0945;22129 R003.0973;22305 R002.0946;19077 R003.098\
    7;19246 R002.0947;22781 R003.0974;22867 R002.0948;25682 R003.0994;25713 R002.0949;25892 R003.0\
    975;25940 R002.0950;26188 R003.0988;26254 R002.0951;26869 R003.0976;26947 R002.0952;27534 R003\
    .0998;27589 R003.0961;28339 R003.0981;28405 R003.0962;27840 R003.0991;27906 R003.0963;29030 R0\
    03.0982;29073 R003.0964;29127 R003.0996;29193 R003.0965;29259 R003.0983;29337 R003.0966;29403 \
    R003.0992;29481 R003.0967;29559 R003.0984;29650 R003.0968"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05339 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-202729) 67108864, degreeTerms% "05339 1;05\
    340 -1;21843 -1;24201 -1;22256 -1;24262 -1;24662 -1;24828 -1;25823 -1;26488 -1;26012 -1;26\
    587 -1;26146 -1;26708 -1;28162 -1;28228 -1;28946 -1;28992 -1;27534 -1;27589 -1;28339 -1;28\
    405 -1;27840 -1;27906 -1;29030 -1;29073 -1;29127 -1;29193 -1;29259 -1;29337 -1;29403 -1;29\
    481 -1;29559 -1;29650 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05340 R002.0936;21843 R003.0999;24201 R002.0953;22256 R003.0977;24262 R002.0954;24662 R003.098\
    9;24828 R002.0955;25823 R003.0978;26488 R002.0956;26012 R003.0995;26587 R002.0957;26146 R003.0\
    979;26708 R002.0958;28162 R003.0990;28228 R002.0959;28946 R003.0980;28992 R003.0960;27534 R003\
    .0998;27589 R003.0961;28339 R003.0981;28405 R003.0962;27840 R003.0991;27906 R003.0963;29030 R0\
    03.0982;29073 R003.0964;29127 R003.0996;29193 R003.0965;29259 R003.0983;29337 R003.0966;29403 \
    R003.0992;29481 R003.0967;29559 R003.0984;29650 R003.0968"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01642 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-22215) 8388608, degreeTerms% "01642 1;0165\
    4 -1;04195 -1;05788 -1;04433 -1;06951 -1;05792 -1;08521 -1;06956 -1;09452 -1;07345 -1;1015\
    3 -1;07970 -1;10847 -1;10158 -1;11417 -1;10852 -1;11746 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01654 P002.0776;04195 P002.0782;04433 P002.0783;05788 P002.0784;06951 P002.0785;05792 P002.078\
    6;06956 P002.0787;08521 P002.0788;09452 P002.0789;07345 P002.0790;07970 P002.0791;10153 P002.0\
    792;10847 P002.0793;10158 P002.0794;10852 P002.0795;11417 P002.0796;11746 P002.0797"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01642 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-622657) 67108864, degreeTerms% "01642 1;01645 \
    -1;05351 -1;05788 -1;06561 -1;06951 -1;08429 -1;08521 -1;09287 -1;09452 -1;09921 -1;10153 -1;1\
    0554 -1;10847 -1;11192 -1;11417 -1;11591 -1;11746 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01645 P002.0776;05351 P002.0807;05788 P002.0784;06561 P002.0799;06951 P002.0785;08429 P002.080\
    8;08521 P002.0788;09287 P002.0801;09452 P002.0789;09921 P002.0809;10153 P002.0792;10554 P002.0\
    803;10847 P002.0793;11192 P002.0810;11417 P002.0796;11591 P002.0805;11746 P002.0797"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 2 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7,
    row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows05536
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05552


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01642 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-955455) 33554432, degreeTerms% "01642 1;01649 -\
    1;04305 -1;04433 -1;06561 -1;06951 -1;06573 -1;06956 -1;09287 -1;09452 -1;07667 -1;07970 -1;10\
    554 -1;10847 -1;10559 -1;10852 -1;11591 -1;11746 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01649 P002.0776;04305 P002.0818;04433 P002.0783;06561 P002.0799;06951 P002.0785;06573 P002.080\
    0;06956 P002.0787;09287 P002.0801;09452 P002.0789;07667 P002.0802;07970 P002.0791;10554 P002.0\
    803;10847 P002.0793;10559 P002.0804;10852 P002.0795;11591 P002.0805;11746 P002.0797"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01642 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-4274537) 67108864, degreeTerms% "01642 1;01644 \
    -1;05363 -1;05792 -1;08429 -1;08521 -1;06573 -1;06956 -1;09287 -1;09452 -1;09926 -1;10158 -1;1\
    1192 -1;11417 -1;10559 -1;10852 -1;11591 -1;11746 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01644 P002.0776;05363 P002.0816;05792 P002.0786;06573 P002.0800;06956 P002.0787;08429 P002.080\
    8;08521 P002.0788;09287 P002.0801;09452 P002.0789;09926 P002.0812;10158 P002.0794;10559 P002.0\
    804;10852 P002.0795;11192 P002.0810;11417 P002.0796;11591 P002.0805;11746 P002.0797"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01642 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (1429005) 67108864, degreeTerms% "01642 1;01643 -\
    1;07144 -1;07345 -1;09921 -1;10153 -1;07667 -1;07970 -1;10554 -1;10847 -1;09926 -1;10158 -1;11\
    192 -1;11417 -1;10559 -1;10852 -1;11591 -1;11746 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01643 P002.0776;07144 P002.0811;07345 P002.0790;07667 P002.0802;07970 P002.0791;09921 P002.080\
    9;10153 P002.0792;10554 P002.0803;10847 P002.0793;09926 P002.0812;10158 P002.0794;10559 P002.0\
    804;10852 P002.0795;11192 P002.0810;11417 P002.0796;11591 P002.0805;11746 P002.0797"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05346 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-6016353) 67108864, degreeTerms% "05346 1;05\
    352 -1;16324 -1;17000 -1;17101 -1;18592 -1;18186 -1;18908 -1;22013 -1;22637 -1;18329 -1;22\
    306 -1;19247 -1;22868 -1;25714 -1;25942 -1;26258 -1;26952 -1;24186 -1;24248 -1;24830 -1;26\
    471 -1;26557 -1;26678 -1;28232 -1;28994 -1;27592 -1;28409 -1;27910 -1;29075 -1;29194 -1;29\
    338 -1;29482 -1;29651 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05352 R002.0936;16324 R002.0937;17000 R002.0938;17101 R002.0939;18592 R002.0940;18186 R002.094\
    1;18908 R002.0942;22013 R002.0943;22637 R002.0944;18329 R002.0945;22306 R002.0946;19247 R002.0\
    947;22868 R002.0948;25714 R002.0949;25942 R002.0950;26258 R002.0951;26952 R002.0952;24186 R002\
    .0953;24248 R002.0954;24830 R002.0955;26471 R002.0956;26557 R002.0957;26678 R002.0958;28232 R0\
    02.0959;28994 R003.0960;27592 R003.0961;28409 R003.0962;27910 R003.0963;29075 R003.0964;29194 \
    R003.0965;29338 R003.0966;29482 R003.0967;29651 R003.0968"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05346 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1285259) 67108864, degreeTerms% "05346 1;05\
    351 -1;16448 -1;17000 -1;18416 -1;18592 -1;18481 -1;18908 -1;22558 -1;22637 -1;22130 -1;22\
    306 -1;22782 -1;22868 -1;25894 -1;25942 -1;26874 -1;26952 -1;22238 -1;24248 -1;25797 -1;26\
    471 -1;26128 -1;26678 -1;28948 -1;28994 -1;28343 -1;28409 -1;29032 -1;29075 -1;29260 -1;29\
    338 -1;29560 -1;29651 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05351 R002.0936;16448 R003.0969;17000 R002.0938;18416 R003.1002;18592 R002.0940;18481 R003.097\
    1;18908 R002.0942;22558 R003.1003;22637 R002.0944;22130 R003.0973;22306 R002.0946;22782 R003.0\
    974;22868 R002.0948;25894 R003.0975;25942 R002.0950;26874 R003.0976;26952 R002.0952;22238 R003\
    .0977;24248 R002.0954;25797 R003.0978;26471 R002.0956;26128 R003.0979;26678 R002.0958;28948 R0\
    03.0980;28994 R003.0960;28343 R003.0981;28409 R003.0962;29032 R003.0982;29075 R003.0964;29260 \
    R003.0983;29338 R003.0966;29560 R003.0984;29651 R003.0968"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05346 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-3025939) 67108864, degreeTerms% "05346 1;05\
    350 -1;16885 -1;17101 -1;18416 -1;18592 -1;21883 -1;22013 -1;22558 -1;22637 -1;19078 -1;19\
    247 -1;22782 -1;22868 -1;26192 -1;26258 -1;26874 -1;26952 -1;24658 -1;24830 -1;25797 -1;26\
    471 -1;28166 -1;28232 -1;28948 -1;28994 -1;27844 -1;27910 -1;29032 -1;29075 -1;29404 -1;29\
    482 -1;29560 -1;29651 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05350 R002.0936;16885 R003.1010;17101 R002.0939;18416 R003.1002;18592 R002.0940;21883 R003.098\
    6;22013 R002.0943;22558 R003.1003;22637 R002.0944;19078 R003.0987;19247 R002.0947;22782 R003.0\
    974;22868 R002.0948;26192 R003.0988;26258 R002.0951;26874 R003.0976;26952 R002.0952;24658 R003\
    .1011;24830 R002.0955;25797 R003.0978;26471 R002.0956;28166 R003.0990;28232 R002.0959;28948 R0\
    03.0980;28994 R003.0960;27844 R003.0991;27910 R003.0963;29032 R003.0982;29075 R003.0964;29404 \
    R003.0992;29482 R003.0967;29560 R003.0984;29651 R003.0968"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05346 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1430511) 16777216, degreeTerms% "05346 1;05\
    349 -1;17955 -1;18186 -1;18481 -1;18908 -1;21883 -1;22013 -1;22558 -1;22637 -1;25683 -1;25\
    714 -1;25894 -1;25942 -1;26192 -1;26258 -1;26874 -1;26952 -1;25994 -1;26557 -1;26128 -1;26\
    678 -1;28166 -1;28232 -1;28948 -1;28994 -1;29128 -1;29194 -1;29260 -1;29338 -1;29404 -1;29\
    482 -1;29560 -1;29651 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05349 R002.0936;17955 R003.0993;18186 R002.0941;18481 R003.0971;18908 R002.0942;21883 R003.098\
    6;22013 R002.0943;22558 R003.1003;22637 R002.0944;25683 R003.0994;25714 R002.0949;25894 R003.0\
    975;25942 R002.0950;26192 R003.0988;26258 R002.0951;26874 R003.0976;26952 R002.0952;25994 R003\
    .0995;26557 R002.0957;26128 R003.0979;26678 R002.0958;28166 R003.0990;28232 R002.0959;28948 R0\
    03.0980;28994 R003.0960;29128 R003.0996;29194 R003.0965;29260 R003.0983;29338 R003.0966;29404 \
    R003.0992;29482 R003.0967;29560 R003.0984;29651 R003.0968"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05346 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1668933) 16777216, degreeTerms% "05346 1;05\
    348 -1;18143 -1;18329 -1;22130 -1;22306 -1;19078 -1;19247 -1;22782 -1;22868 -1;25683 -1;25\
    714 -1;25894 -1;25942 -1;26192 -1;26258 -1;26874 -1;26952 -1;27537 -1;27592 -1;28343 -1;28\
    409 -1;27844 -1;27910 -1;29032 -1;29075 -1;29128 -1;29194 -1;29260 -1;29338 -1;29404 -1;29\
    482 -1;29560 -1;29651 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05348 R002.0936;18143 R003.0997;18329 R002.0945;22130 R003.0973;22306 R002.0946;19078 R003.098\
    7;19247 R002.0947;22782 R003.0974;22868 R002.0948;25683 R003.0994;25714 R002.0949;25894 R003.0\
    975;25942 R002.0950;26192 R003.0988;26258 R002.0951;26874 R003.0976;26952 R002.0952;27537 R003\
    .0998;27592 R003.0961;28343 R003.0981;28409 R003.0962;27844 R003.0991;27910 R003.0963;29032 R0\
    03.0982;29075 R003.0964;29128 R003.0996;29194 R003.0965;29260 R003.0983;29338 R003.0966;29404 \
    R003.0992;29482 R003.0967;29560 R003.0984;29651 R003.0968"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05346 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-547651) 8388608, degreeTerms% "05346 1;0534\
    7 -1;21832 -1;24186 -1;22238 -1;24248 -1;24658 -1;24830 -1;25797 -1;26471 -1;25994 -1;2655\
    7 -1;26128 -1;26678 -1;28166 -1;28232 -1;28948 -1;28994 -1;27537 -1;27592 -1;28343 -1;2840\
    9 -1;27844 -1;27910 -1;29032 -1;29075 -1;29128 -1;29194 -1;29260 -1;29338 -1;29404 -1;2948\
    2 -1;29560 -1;29651 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05347 R002.0936;21832 R003.0999;24186 R002.0953;22238 R003.0977;24248 R002.0954;24658 R003.101\
    1;24830 R002.0955;25797 R003.0978;26471 R002.0956;25994 R003.0995;26557 R002.0957;26128 R003.0\
    979;26678 R002.0958;28166 R003.0990;28232 R002.0959;28948 R003.0980;28994 R003.0960;27537 R003\
    .0998;27592 R003.0961;28343 R003.0981;28409 R003.0962;27844 R003.0991;27910 R003.0963;29032 R0\
    03.0982;29075 R003.0964;29128 R003.0996;29194 R003.0965;29260 R003.0983;29338 R003.0966;29404 \
    R003.0992;29482 R003.0967;29560 R003.0984;29651 R003.0968"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05353 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-3767555) 33554432, degreeTerms% "05353 1;05\
    359 -1;16325 -1;17002 -1;17103 -1;18594 -1;18187 -1;18909 -1;22014 -1;22638 -1;18331 -1;22\
    309 -1;19249 -1;22871 -1;25715 -1;25943 -1;26260 -1;26953 -1;24192 -1;24254 -1;24833 -1;26\
    478 -1;26565 -1;26686 -1;28233 -1;28995 -1;27594 -1;28411 -1;27912 -1;29077 -1;29195 -1;29\
    339 -1;29483 -1;29652 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05359 R002.0936;16325 R002.0937;17002 R002.0938;17103 R002.0939;18594 R002.0940;18187 R002.094\
    1;18909 R002.0942;22014 R002.0943;22638 R002.0944;18331 R002.0945;22309 R002.0946;19249 R002.0\
    947;22871 R002.0948;25715 R002.0949;25943 R002.0950;26260 R002.0951;26953 R002.0952;24192 R002\
    .0953;24254 R002.0954;24833 R002.0955;26478 R002.0956;26565 R002.0957;26686 R002.0958;28233 R0\
    02.0959;28995 R003.0960;27594 R003.0961;28411 R003.0962;27912 R003.0963;29077 R003.0964;29195 \
    R003.0965;29339 R003.0966;29483 R003.0967;29652 R003.0968"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05353 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (78947) 4194304, degreeTerms% "05353 1;0535\
    8 -1;16454 -1;17002 -1;18426 -1;18594 -1;18494 -1;18909 -1;22570 -1;22638 -1;22132 -1;2230\
    9 -1;22786 -1;22871 -1;25895 -1;25943 -1;26875 -1;26953 -1;22251 -1;24254 -1;25812 -1;2647\
    8 -1;26135 -1;26686 -1;28949 -1;28995 -1;28345 -1;28411 -1;29034 -1;29077 -1;29261 -1;2933\
    9 -1;29561 -1;29652 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05358 R002.0936;16454 R003.0969;17002 R002.0938;18426 R003.0970;18594 R002.0940;18494 R003.097\
    1;18909 R002.0942;22570 R003.0972;22638 R002.0944;22132 R003.0973;22309 R002.0946;22786 R003.0\
    974;22871 R002.0948;25895 R003.0975;25943 R002.0950;26875 R003.0976;26953 R002.0952;22251 R003\
    .0977;24254 R002.0954;25812 R003.0978;26478 R002.0956;26135 R003.0979;26686 R002.0958;28949 R0\
    03.0980;28995 R003.0960;28345 R003.0981;28411 R003.0962;29034 R003.0982;29077 R003.0964;29261 \
    R003.0983;29339 R003.0966;29561 R003.0984;29652 R003.0968"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05353 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-456789) 67108864, degreeTerms% "05353 1;05\
    357 -1;16894 -1;17103 -1;18426 -1;18594 -1;21884 -1;22014 -1;22570 -1;22638 -1;19081 -1;19\
    249 -1;22786 -1;22871 -1;26194 -1;26260 -1;26875 -1;26953 -1;24666 -1;24833 -1;25812 -1;26\
    478 -1;28167 -1;28233 -1;28949 -1;28995 -1;27846 -1;27912 -1;29034 -1;29077 -1;29405 -1;29\
    483 -1;29561 -1;29652 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05357 R002.0936;16894 R003.0985;17103 R002.0939;18426 R003.0970;18594 R002.0940;21884 R003.098\
    6;22014 R002.0943;22570 R003.0972;22638 R002.0944;19081 R003.0987;19249 R002.0947;22786 R003.0\
    974;22871 R002.0948;26194 R003.0988;26260 R002.0951;26875 R003.0976;26953 R002.0952;24666 R003\
    .0989;24833 R002.0955;25812 R003.0978;26478 R002.0956;28167 R003.0990;28233 R002.0959;28949 R0\
    03.0980;28995 R003.0960;27846 R003.0991;27912 R003.0963;29034 R003.0982;29077 R003.0964;29405 \
    R003.0992;29483 R003.0967;29561 R003.0984;29652 R003.0968"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05353 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-734371) 67108864, degreeTerms% "05353 1;05\
    356 -1;17956 -1;18187 -1;18494 -1;18909 -1;21884 -1;22014 -1;22570 -1;22638 -1;25684 -1;25\
    715 -1;25895 -1;25943 -1;26194 -1;26260 -1;26875 -1;26953 -1;26001 -1;26565 -1;26135 -1;26\
    686 -1;28167 -1;28233 -1;28949 -1;28995 -1;29129 -1;29195 -1;29261 -1;29339 -1;29405 -1;29\
    483 -1;29561 -1;29652 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05356 R002.0936;17956 R003.0993;18187 R002.0941;18494 R003.0971;18909 R002.0942;21884 R003.098\
    6;22014 R002.0943;22570 R003.0972;22638 R002.0944;25684 R003.0994;25715 R002.0949;25895 R003.0\
    975;25943 R002.0950;26194 R003.0988;26260 R002.0951;26875 R003.0976;26953 R002.0952;26001 R003\
    .0995;26565 R002.0957;26135 R003.0979;26686 R002.0958;28167 R003.0990;28233 R002.0959;28949 R0\
    03.0980;28995 R003.0960;29129 R003.0996;29195 R003.0965;29261 R003.0983;29339 R003.0966;29405 \
    R003.0992;29483 R003.0967;29561 R003.0984;29652 R003.0968"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05353 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-8241247) 67108864, degreeTerms% "05353 1;0\
    5355 -1;18141 -1;18331 -1;22132 -1;22309 -1;19081 -1;19249 -1;22786 -1;22871 -1;25684 -1;2\
    5715 -1;25895 -1;25943 -1;26194 -1;26260 -1;26875 -1;26953 -1;27539 -1;27594 -1;28345 -1;2\
    8411 -1;27846 -1;27912 -1;29034 -1;29077 -1;29129 -1;29195 -1;29261 -1;29339 -1;29405 -1;2\
    9483 -1;29561 -1;29652 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05355 R002.0936;18141 R003.0997;18331 R002.0945;22132 R003.0973;22309 R002.0946;19081 R003.098\
    7;19249 R002.0947;22786 R003.0974;22871 R002.0948;25684 R003.0994;25715 R002.0949;25895 R003.0\
    975;25943 R002.0950;26194 R003.0988;26260 R002.0951;26875 R003.0976;26953 R002.0952;27539 R003\
    .0998;27594 R003.0961;28345 R003.0981;28411 R003.0962;27846 R003.0991;27912 R003.0963;29034 R0\
    03.0982;29077 R003.0964;29129 R003.0996;29195 R003.0965;29261 R003.0983;29339 R003.0966;29405 \
    R003.0992;29483 R003.0967;29561 R003.0984;29652 R003.0968"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05353 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (1581175) 33554432, degreeTerms% "05353 1;05\
    354 -1;21838 -1;24192 -1;22251 -1;24254 -1;24666 -1;24833 -1;25812 -1;26478 -1;26001 -1;26\
    565 -1;26135 -1;26686 -1;28167 -1;28233 -1;28949 -1;28995 -1;27539 -1;27594 -1;28345 -1;28\
    411 -1;27846 -1;27912 -1;29034 -1;29077 -1;29129 -1;29195 -1;29261 -1;29339 -1;29405 -1;29\
    483 -1;29561 -1;29652 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05354 R002.0936;21838 R003.0999;24192 R002.0953;22251 R003.0977;24254 R002.0954;24666 R003.098\
    9;24833 R002.0955;25812 R003.0978;26478 R002.0956;26001 R003.0995;26565 R002.0957;26135 R003.0\
    979;26686 R002.0958;28167 R003.0990;28233 R002.0959;28949 R003.0980;28995 R003.0960;27539 R003\
    .0998;27594 R003.0961;28345 R003.0981;28411 R003.0962;27846 R003.0991;27912 R003.0963;29034 R0\
    03.0982;29077 R003.0964;29129 R003.0996;29195 R003.0965;29261 R003.0983;29339 R003.0966;29405 \
    R003.0992;29483 R003.0967;29561 R003.0984;29652 R003.0968"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01639 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1045977) 33554432, degreeTerms% "01639 1;0\
    1653 -1;04194 -1;05794 -1;04432 -1;06957 -1;05787 -1;08520 -1;06949 -1;09451 -1;07344 -1;1\
    0160 -1;07969 -1;10854 -1;10151 -1;11416 -1;10845 -1;11745 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01653 P002.0776;04194 P002.0782;04432 R003.1004;05787 P002.0784;06949 P002.0785;05794 P002.078\
    6;06957 R003.1005;08520 P002.0788;09451 P002.0789;07344 P002.0790;07969 P002.0791;10151 P002.0\
    792;10845 P002.0793;10160 P002.0794;10854 P002.0795;11416 P002.0796;11745 P002.0797"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 0 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7,
    row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows05552
end
end

/- ENReplay.Batches.Degree.B0087 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows05568


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01639 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-9611539) 67108864, degreeTerms% "01639 1;01641 \
    -1;05365 -1;05794 -1;06575 -1;06957 -1;08428 -1;08520 -1;09286 -1;09451 -1;09928 -1;10160 -1;1\
    0561 -1;10854 -1;11191 -1;11416 -1;11590 -1;11745 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01641 P002.0776;05365 P002.0816;05794 P002.0786;06575 P002.0800;06957 R003.1005;08428 P002.080\
    8;08520 P002.0788;09286 P002.0801;09451 P002.0789;09928 P002.0812;10160 P002.0794;10561 P002.0\
    804;10854 P002.0795;11191 P002.0810;11416 P002.0796;11590 P002.0805;11745 P002.0797"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01639 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-413373) 67108864, degreeTerms% "01639 1;01648 -\
    1;04304 -1;04432 -1;06575 -1;06957 -1;06559 -1;06949 -1;09286 -1;09451 -1;07666 -1;07969 -1;10\
    561 -1;10854 -1;10552 -1;10845 -1;11590 -1;11745 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01648 P002.0776;04304 P002.0818;04432 R003.1004;06559 P002.0799;06949 P002.0785;06575 P002.080\
    0;06957 R003.1005;09286 P002.0801;09451 P002.0789;07666 P002.0802;07969 P002.0791;10552 P002.0\
    803;10845 P002.0793;10561 P002.0804;10854 P002.0795;11590 P002.0805;11745 P002.0797"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01639 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-711701) 16777216, degreeTerms% "01639 1;01644 -\
    1;05349 -1;05787 -1;08428 -1;08520 -1;06559 -1;06949 -1;09286 -1;09451 -1;09919 -1;10151 -1;11\
    191 -1;11416 -1;10552 -1;10845 -1;11590 -1;11745 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01644 P002.0776;05349 P002.0807;05787 P002.0784;06559 P002.0799;06949 P002.0785;08428 P002.080\
    8;08520 P002.0788;09286 P002.0801;09451 P002.0789;09919 P002.0809;10151 P002.0792;10552 P002.0\
    803;10845 P002.0793;11191 P002.0810;11416 P002.0796;11590 P002.0805;11745 P002.0797"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01639 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1609873) 67108864, degreeTerms% "01639 1;01640 \
    -1;07143 -1;07344 -1;09928 -1;10160 -1;07666 -1;07969 -1;10561 -1;10854 -1;09919 -1;10151 -1;1\
    1191 -1;11416 -1;10552 -1;10845 -1;11590 -1;11745 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01640 P002.0776;07143 P002.0811;07344 P002.0790;07666 P002.0802;07969 P002.0791;09919 P002.080\
    9;10151 P002.0792;10552 P002.0803;10845 P002.0793;09928 P002.0812;10160 P002.0794;10561 P002.0\
    804;10854 P002.0795;11191 P002.0810;11416 P002.0796;11590 P002.0805;11745 P002.0797"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05360 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-89895) 1048576, degreeTerms% "05360 1;0536\
    6 -1;16326 -1;17003 -1;17102 -1;18596 -1;18188 -1;18910 -1;22015 -1;22640 -1;18330 -1;2230\
    7 -1;19248 -1;22869 -1;25716 -1;25944 -1;26259 -1;26954 -1;24204 -1;24264 -1;24832 -1;2649\
    1 -1;26590 -1;26711 -1;28234 -1;28996 -1;27593 -1;28410 -1;27911 -1;29076 -1;29196 -1;2934\
    0 -1;29484 -1;29653 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05366 R002.0936;16326 R002.0937;17003 R002.0938;17102 R002.0939;18596 R002.0940;18188 R002.094\
    1;18910 R002.0942;22015 R002.0943;22640 R002.0944;18330 R002.0945;22307 R002.0946;19248 R002.0\
    947;22869 R002.0948;25716 R002.0949;25944 R002.0950;26259 R002.0951;26954 R002.0952;24204 R002\
    .0953;24264 R002.0954;24832 R002.0955;26491 R002.0956;26590 R002.0957;26711 R002.0958;28234 R0\
    02.0959;28996 R003.0960;27593 R003.0961;28410 R003.0962;27911 R003.0963;29076 R003.0964;29196 \
    R003.0965;29340 R003.0966;29484 R003.0967;29653 R003.0968"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05360 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-37079) 33554432, degreeTerms% "05360 1;0536\
    5 -1;16464 -1;17003 -1;18428 -1;18596 -1;18507 -1;18910 -1;22572 -1;22640 -1;22131 -1;2230\
    7 -1;22784 -1;22869 -1;25898 -1;25944 -1;26876 -1;26954 -1;22260 -1;24264 -1;25826 -1;2649\
    1 -1;26149 -1;26711 -1;28950 -1;28996 -1;28344 -1;28410 -1;29033 -1;29076 -1;29262 -1;2934\
    0 -1;29562 -1;29653 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05365 R002.0936;16464 R003.0969;17003 R002.0938;18428 R003.0970;18596 R002.0940;18507 R003.097\
    1;18910 R002.0942;22572 R003.0972;22640 R002.0944;22131 R003.0973;22307 R002.0946;22784 R003.0\
    974;22869 R002.0948;25898 R003.0975;25944 R002.0950;26876 R003.0976;26954 R002.0952;22260 R003\
    .0977;24264 R002.0954;25826 R003.0978;26491 R002.0956;26149 R003.0979;26711 R002.0958;28950 R0\
    03.0980;28996 R003.0960;28344 R003.0981;28410 R003.0962;29033 R003.0982;29076 R003.0964;29262 \
    R003.0983;29340 R003.0966;29562 R003.0984;29653 R003.0968"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05360 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1702215) 67108864, degreeTerms% "05360 1;05\
    364 -1;16890 -1;17102 -1;18428 -1;18596 -1;21885 -1;22015 -1;22572 -1;22640 -1;19080 -1;19\
    248 -1;22784 -1;22869 -1;26193 -1;26259 -1;26876 -1;26954 -1;24665 -1;24832 -1;25826 -1;26\
    491 -1;28168 -1;28234 -1;28950 -1;28996 -1;27845 -1;27911 -1;29033 -1;29076 -1;29406 -1;29\
    484 -1;29562 -1;29653 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05364 R002.0936;16890 R003.1010;17102 R002.0939;18428 R003.0970;18596 R002.0940;21885 R003.098\
    6;22015 R002.0943;22572 R003.0972;22640 R002.0944;19080 R003.0987;19248 R002.0947;22784 R003.0\
    974;22869 R002.0948;26193 R003.0988;26259 R002.0951;26876 R003.0976;26954 R002.0952;24665 R003\
    .0989;24832 R002.0955;25826 R003.0978;26491 R002.0956;28168 R003.0990;28234 R002.0959;28950 R0\
    03.0980;28996 R003.0960;27845 R003.0991;27911 R003.0963;29033 R003.0982;29076 R003.0964;29406 \
    R003.0992;29484 R003.0967;29562 R003.0984;29653 R003.0968"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05360 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-258017) 4194304, degreeTerms% "05360 1;0536\
    3 -1;17955 -1;18188 -1;18507 -1;18910 -1;21885 -1;22015 -1;22572 -1;22640 -1;25683 -1;2571\
    6 -1;25898 -1;25944 -1;26193 -1;26259 -1;26876 -1;26954 -1;26015 -1;26590 -1;26149 -1;2671\
    1 -1;28168 -1;28234 -1;28950 -1;28996 -1;29130 -1;29196 -1;29262 -1;29340 -1;29406 -1;2948\
    4 -1;29562 -1;29653 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05363 R002.0936;17955 R003.1008;18188 R002.0941;18507 R003.0971;18910 R002.0942;21885 R003.098\
    6;22015 R002.0943;22572 R003.0972;22640 R002.0944;25683 R003.1009;25716 R002.0949;25898 R003.0\
    975;25944 R002.0950;26193 R003.0988;26259 R002.0951;26876 R003.0976;26954 R002.0952;26015 R003\
    .0995;26590 R002.0957;26149 R003.0979;26711 R002.0958;28168 R003.0990;28234 R002.0959;28950 R0\
    03.0980;28996 R003.0960;29130 R003.0996;29196 R003.0965;29262 R003.0983;29340 R003.0966;29406 \
    R003.0992;29484 R003.0967;29562 R003.0984;29653 R003.0968"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05360 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-23047565) 67108864, degreeTerms% "05360 1;0\
    5362 -1;18144 -1;18330 -1;22131 -1;22307 -1;19080 -1;19248 -1;22784 -1;22869 -1;25683 -1;2\
    5716 -1;25898 -1;25944 -1;26193 -1;26259 -1;26876 -1;26954 -1;27538 -1;27593 -1;28344 -1;2\
    8410 -1;27845 -1;27911 -1;29033 -1;29076 -1;29130 -1;29196 -1;29262 -1;29340 -1;29406 -1;2\
    9484 -1;29562 -1;29653 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05362 R002.0936;18144 R003.0997;18330 R002.0945;22131 R003.0973;22307 R002.0946;19080 R003.098\
    7;19248 R002.0947;22784 R003.0974;22869 R002.0948;25683 R003.1009;25716 R002.0949;25898 R003.0\
    975;25944 R002.0950;26193 R003.0988;26259 R002.0951;26876 R003.0976;26954 R002.0952;27538 R003\
    .0998;27593 R003.0961;28344 R003.0981;28410 R003.0962;27845 R003.0991;27911 R003.0963;29033 R0\
    03.0982;29076 R003.0964;29130 R003.0996;29196 R003.0965;29262 R003.0983;29340 R003.0966;29406 \
    R003.0992;29484 R003.0967;29562 R003.0984;29653 R003.0968"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05360 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1470635) 33554432, degreeTerms% "05360 1;05\
    361 -1;21847 -1;24204 -1;22260 -1;24264 -1;24665 -1;24832 -1;25826 -1;26491 -1;26015 -1;26\
    590 -1;26149 -1;26711 -1;28168 -1;28234 -1;28950 -1;28996 -1;27538 -1;27593 -1;28344 -1;28\
    410 -1;27845 -1;27911 -1;29033 -1;29076 -1;29130 -1;29196 -1;29262 -1;29340 -1;29406 -1;29\
    484 -1;29562 -1;29653 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05361 R002.0936;21847 R003.0999;24204 R002.0953;22260 R003.0977;24264 R002.0954;24665 R003.098\
    9;24832 R002.0955;25826 R003.0978;26491 R002.0956;26015 R003.0995;26590 R002.0957;26149 R003.0\
    979;26711 R002.0958;28168 R003.0990;28234 R002.0959;28950 R003.0980;28996 R003.0960;27538 R003\
    .0998;27593 R003.0961;28344 R003.0981;28410 R003.0962;27845 R003.0991;27911 R003.0963;29033 R0\
    03.0982;29076 R003.0964;29130 R003.0996;29196 R003.0965;29262 R003.0983;29340 R003.0966;29406 \
    R003.0992;29484 R003.0967;29562 R003.0984;29653 R003.0968"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00588 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-480209) 67108864, degreeTerms% "00588 1;00593 \
    -1;01675 -1;03032 -1;01784 -1;03348 -1;03071 -1;03614 -1;03472 -1;03710 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00593 P001.0478;01675 P002.0768;01784 P002.0769;03032 P002.0770;03348 P002.0771;03071 P002.077\
    2;03472 P002.0773;03614 P002.0774;03710 P002.0834"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00588 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-107853) 67108864, degreeTerms% "00588 1;00590 \
    -1;02046 -1;03032 -1;02798 -1;03348 -1;03106 -1;03614 -1;03528 -1;03710 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00590 P001.0478;02046 P002.0780;02798 P002.0817;03032 P002.0770;03348 P002.0771;03106 P002.078\
    1;03528 P002.0835;03614 P002.0774;03710 P002.0834"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00588 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-505969) 33554432, degreeTerms% "00588 1;00603 \
    -1;01533 -1;01784 -1;02798 -1;03348 -1;02932 -1;03472 -1;03528 -1;03710 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00603 P001.0478;01533 P002.0776;01784 P002.0769;02798 P002.0817;03348 P002.0771;02932 P002.082\
    0;03472 P002.0773;03528 P002.0835;03710 P002.0834"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00588 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-838661) 67108864, degreeTerms% "00588 1;00589 \
    -1;02247 -1;03071 -1;03106 -1;03614 -1;02932 -1;03472 -1;03528 -1;03710 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00589 P001.0478;02247 P002.0814;02932 P002.0820;03071 P002.0772;03472 P002.0773;03106 P002.078\
    1;03528 P002.0835;03614 P002.0774;03710 P002.0834"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02034 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (18567) 8388608, degreeTerms% "02034 1;02037 -1;\
    05373 -1;06464 -1;07501 -1;08912 -1;08717 -1;09222 -1;12022 -1;12140 -1;09987 -1;12675 -1;1100\
    0 -1;13418 -1;13523 -1;13726 -1;13968 -1;14244 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02037 P003.0966;05373 P003.0991;06464 P003.0969;07501 P003.0984;08912 P003.0970;08717 P003.099\
    2;09222 P003.0973;12022 P003.0986;12140 R003.1013;09987 P003.0993;12675 P003.0977;11000 P003.0\
    988;13418 P003.1000;13523 P003.0994;13726 P003.0981;13968 P003.0990;14244 P003.0982"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02034 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (48021) 16777216, degreeTerms% "02034 1;0204\
    6 -1;04563 -1;06464 -1;06407 -1;08912 -1;06658 -1;09222 -1;09180 -1;12140 -1;12375 -1;1267\
    5 -1;12648 -1;13418 -1;12876 -1;13726 -1;13663 -1;14244 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02046 P003.0966;04563 P003.0967;06407 P003.0968;06464 P003.0969;08912 P003.0970;06658 P003.097\
    1;09180 R003.1014;09222 P003.0973;12140 R003.1013;12375 P003.0975;12648 P003.0999;12675 P003.0\
    977;13418 P003.1000;12876 P003.0979;13663 P003.0980;13726 P003.0981;14244 P003.0982"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 0 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7,
    row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows05568
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05584


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02034 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (318851) 67108864, degreeTerms% "02034 1;0204\
    1 -1;05217 -1;07501 -1;06407 -1;08912 -1;08659 -1;12022 -1;09180 -1;12140 -1;09860 -1;1100\
    0 -1;12648 -1;13418 -1;13460 -1;13968 -1;13663 -1;14244 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02041 P003.0966;05217 P003.0983;06407 P003.0968;07501 P003.0984;08912 P003.0970;08659 P003.098\
    5;09180 R003.1014;12022 P003.0986;12140 R003.1013;09860 P003.0987;12648 P003.0999;11000 P003.0\
    988;13418 P003.1000;13460 P003.0989;13663 P003.0980;13968 P003.0990;14244 P003.0982"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02034 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-347215) 33554432, degreeTerms% "02034 1;02036 -\
    1;05824 -1;08717 -1;06658 -1;09222 -1;08659 -1;12022 -1;09180 -1;12140 -1;12748 -1;13523 -1;12\
    876 -1;13726 -1;13460 -1;13968 -1;13663 -1;14244 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02036 P003.0966;05824 P003.0995;06658 P003.0971;08659 P003.0985;09180 R003.1014;08717 P003.099\
    2;09222 P003.0973;12022 P003.0986;12140 R003.1013;12748 P003.0996;12876 P003.0979;13460 P003.0\
    989;13663 P003.0980;13523 P003.0994;13726 P003.0981;13968 P003.0990;14244 P003.0982"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02034 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-72847) 8388608, degreeTerms% "02034 1;02035 -1;\
    08620 -1;09987 -1;12375 -1;12675 -1;09860 -1;11000 -1;12648 -1;13418 -1;12748 -1;13523 -1;1287\
    6 -1;13726 -1;13460 -1;13968 -1;13663 -1;14244 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02035 P003.0966;08620 P003.0997;12375 P003.0975;09860 P003.0987;12648 P003.0999;09987 P003.099\
    3;12675 P003.0977;11000 P003.0988;13418 P003.1000;12748 P003.0996;12876 P003.0979;13460 P003.0\
    989;13663 P003.0980;13523 P003.0994;13726 P003.0981;13968 P003.0990;14244 P003.0982"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01663 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-20501) 4194304, degreeTerms% "01663 1;01675 -1;\
    04201 -1;05800 -1;04439 -1;06970 -1;05811 -1;08526 -1;06995 -1;09471 -1;07387 -1;10181 -1;0804\
    3 -1;10894 -1;10205 -1;11471 -1;10918 -1;11753 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01675 P002.0776;04201 P002.0782;04439 P002.0783;05800 P002.0784;06970 P002.0785;05811 P002.078\
    6;06995 P002.0787;08526 P002.0788;09471 P002.0789;07387 P002.0790;08043 P002.0791;10181 P002.0\
    792;10894 P002.0793;10205 P002.0794;10918 P002.0795;11471 P002.0796;11753 P002.0797"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01663 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (462959) 33554432, degreeTerms% "01663 1;0166\
    6 -1;05372 -1;05800 -1;06589 -1;06970 -1;08443 -1;08526 -1;09321 -1;09471 -1;09984 -1;1018\
    1 -1;10659 -1;10894 -1;11246 -1;11471 -1;11598 -1;11753 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01666 P002.0776;05372 P002.0807;05800 P002.0784;06589 P002.0799;06970 P002.0785;08443 P002.080\
    8;08526 P002.0788;09321 P002.0801;09471 P002.0789;09984 P002.0809;10181 P002.0792;10659 P002.0\
    803;10894 P002.0793;11246 P002.0810;11471 P002.0796;11598 P002.0805;11753 P002.0797"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01663 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-70063) 67108864, degreeTerms% "01663 1;0167\
    0 -1;04276 -1;04439 -1;06589 -1;06970 -1;06636 -1;06995 -1;09321 -1;09471 -1;07680 -1;0804\
    3 -1;10659 -1;10894 -1;10685 -1;10918 -1;11598 -1;11753 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01670 P002.0776;04276 P002.0818;04439 P002.0783;06589 P002.0799;06970 P002.0785;06636 P002.080\
    0;06995 P002.0787;09321 P002.0801;09471 P002.0789;07680 P002.0819;08043 P002.0791;10659 P002.0\
    803;10894 P002.0793;10685 P002.0804;10918 P002.0795;11598 P002.0805;11753 P002.0797"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01663 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-308635) 33554432, degreeTerms% "01663 1;01665 -\
    1;05405 -1;05811 -1;08443 -1;08526 -1;06636 -1;06995 -1;09321 -1;09471 -1;10010 -1;10205 -1;11\
    246 -1;11471 -1;10685 -1;10918 -1;11598 -1;11753 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01665 P002.0776;05405 P002.0816;05811 P002.0786;06636 P002.0800;06995 P002.0787;08443 P002.080\
    8;08526 P002.0788;09321 P002.0801;09471 P002.0789;10010 P002.0812;10205 P002.0794;10685 P002.0\
    804;10918 P002.0795;11246 P002.0810;11471 P002.0796;11598 P002.0805;11753 P002.0797"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01663 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (19665) 8388608, degreeTerms% "01663 1;01664 -1;0\
    7191 -1;07387 -1;09984 -1;10181 -1;07680 -1;08043 -1;10659 -1;10894 -1;10010 -1;10205 -1;1124\
    6 -1;11471 -1;10685 -1;10918 -1;11598 -1;11753 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01664 P002.0776;07191 P002.0811;07387 P002.0790;07680 P002.0819;08043 P002.0791;09984 P002.080\
    9;10181 P002.0792;10659 P002.0803;10894 P002.0793;10010 P002.0812;10205 P002.0794;10685 P002.0\
    804;10918 P002.0795;11246 P002.0810;11471 P002.0796;11598 P002.0805;11753 P002.0797"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05367 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-412361) 67108864, degreeTerms% "05367 1;05373 -\
    1;16327 -1;17004 -1;17104 -1;18597 -1;18190 -1;18911 -1;22017 -1;22641 -1;18333 -1;22311 -1;19\
    250 -1;22872 -1;25717 -1;25949 -1;26276 -1;26977 -1;24183 -1;24243 -1;24841 -1;26466 -1;26552 \
    -1;26673 -1;28250 -1;28997 -1;27604 -1;28427 -1;27928 -1;29078 -1;29197 -1;29341 -1;29485 -1;2\
    9654 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05373 R002.0936;16327 R002.0937;17004 R002.0938;17104 R002.0939;18597 R002.0940;18190 R002.094\
    1;18911 R002.0942;22017 R002.0943;22641 R002.0944;18333 R002.0945;22311 R002.0946;19250 R002.0\
    947;22872 R002.0948;25717 R002.0949;25949 R002.0950;26276 R002.0951;26977 R002.0952;24183 R002\
    .0953;24243 R002.0954;24841 R002.0955;26466 R002.0956;26552 R002.0957;26673 R002.0958;28250 R0\
    02.0959;28997 R003.0960;27604 R003.0961;28427 R003.0962;27928 R003.0963;29078 R003.0964;29197 \
    R003.0965;29341 R003.0966;29485 R003.0967;29654 R003.0968"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05367 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (107721) 16777216, degreeTerms% "05367 1;0537\
    2 -1;16444 -1;17004 -1;18411 -1;18597 -1;18476 -1;18911 -1;22553 -1;22641 -1;22134 -1;2231\
    1 -1;22788 -1;22872 -1;25905 -1;25949 -1;26899 -1;26977 -1;22235 -1;24243 -1;25793 -1;2646\
    6 -1;26125 -1;26673 -1;28951 -1;28997 -1;28361 -1;28427 -1;29035 -1;29078 -1;29263 -1;2934\
    1 -1;29563 -1;29654 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05372 R002.0936;16444 R003.0969;17004 R002.0938;18411 R003.1002;18597 R002.0940;18476 R003.097\
    1;18911 R002.0942;22553 R003.1003;22641 R002.0944;22134 R003.0973;22311 R002.0946;22788 R003.0\
    974;22872 R002.0948;25905 R003.0975;25949 R002.0950;26899 R003.0976;26977 R002.0952;22235 R003\
    .0977;24243 R002.0954;25793 R003.0978;26466 R002.0956;26125 R003.0979;26673 R002.0958;28951 R0\
    03.0980;28997 R003.0960;28361 R003.0981;28427 R003.0962;29035 R003.0982;29078 R003.0964;29263 \
    R003.0983;29341 R003.0966;29563 R003.0984;29654 R003.0968"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05367 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-553487) 67108864, degreeTerms% "05367 1;05\
    371 -1;16880 -1;17104 -1;18411 -1;18597 -1;21888 -1;22017 -1;22553 -1;22641 -1;19083 -1;19\
    250 -1;22788 -1;22872 -1;26210 -1;26276 -1;26899 -1;26977 -1;24654 -1;24841 -1;25793 -1;26\
    466 -1;28184 -1;28250 -1;28951 -1;28997 -1;27862 -1;27928 -1;29035 -1;29078 -1;29407 -1;29\
    485 -1;29563 -1;29654 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05371 R002.0936;16880 R003.1010;17104 R002.0939;18411 R003.1002;18597 R002.0940;21888 R003.098\
    6;22017 R002.0943;22553 R003.1003;22641 R002.0944;19083 R003.0987;19250 R002.0947;22788 R003.0\
    974;22872 R002.0948;26210 R003.0988;26276 R002.0951;26899 R003.0976;26977 R002.0952;24654 R003\
    .1011;24841 R002.0955;25793 R003.0978;26466 R002.0956;28184 R003.0990;28250 R002.0959;28951 R0\
    03.0980;28997 R003.0960;27862 R003.0991;27928 R003.0963;29035 R003.0982;29078 R003.0964;29407 \
    R003.0992;29485 R003.0967;29563 R003.0984;29654 R003.0968"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05367 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-24061) 33554432, degreeTerms% "05367 1;05370 -\
    1;17957 -1;18190 -1;18476 -1;18911 -1;21888 -1;22017 -1;22553 -1;22641 -1;25686 -1;25717 -1;25\
    905 -1;25949 -1;26210 -1;26276 -1;26899 -1;26977 -1;25991 -1;26552 -1;26125 -1;26673 -1;28184 \
    -1;28250 -1;28951 -1;28997 -1;29131 -1;29197 -1;29263 -1;29341 -1;29407 -1;29485 -1;29563 -1;2\
    9654 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05370 R002.0936;17957 R003.0993;18190 R002.0941;18476 R003.0971;18911 R002.0942;21888 R003.098\
    6;22017 R002.0943;22553 R003.1003;22641 R002.0944;25686 R003.0994;25717 R002.0949;25905 R003.0\
    975;25949 R002.0950;26210 R003.0988;26276 R002.0951;26899 R003.0976;26977 R002.0952;25991 R003\
    .0995;26552 R002.0957;26125 R003.0979;26673 R002.0958;28184 R003.0990;28250 R002.0959;28951 R0\
    03.0980;28997 R003.0960;29131 R003.0996;29197 R003.0965;29263 R003.0983;29341 R003.0966;29407 \
    R003.0992;29485 R003.0967;29563 R003.0984;29654 R003.0968"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05367 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (14191) 4194304, degreeTerms% "05367 1;0536\
    9 -1;18152 -1;18333 -1;22134 -1;22311 -1;19083 -1;19250 -1;22788 -1;22872 -1;25686 -1;2571\
    7 -1;25905 -1;25949 -1;26210 -1;26276 -1;26899 -1;26977 -1;27549 -1;27604 -1;28361 -1;2842\
    7 -1;27862 -1;27928 -1;29035 -1;29078 -1;29131 -1;29197 -1;29263 -1;29341 -1;29407 -1;2948\
    5 -1;29563 -1;29654 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05369 R002.0936;18152 R003.0997;18333 R002.0945;22134 R003.0973;22311 R002.0946;19083 R003.098\
    7;19250 R002.0947;22788 R003.0974;22872 R002.0948;25686 R003.0994;25717 R002.0949;25905 R003.0\
    975;25949 R002.0950;26210 R003.0988;26276 R002.0951;26899 R003.0976;26977 R002.0952;27549 R003\
    .0998;27604 R003.0961;28361 R003.0981;28427 R003.0962;27862 R003.0991;27928 R003.0963;29035 R0\
    03.0982;29078 R003.0964;29131 R003.0996;29197 R003.0965;29263 R003.0983;29341 R003.0966;29407 \
    R003.0992;29485 R003.0967;29563 R003.0984;29654 R003.0968"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05367 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-276691) 67108864, degreeTerms% "05367 1;05\
    368 -1;21830 -1;24183 -1;22235 -1;24243 -1;24654 -1;24841 -1;25793 -1;26466 -1;25991 -1;26\
    552 -1;26125 -1;26673 -1;28184 -1;28250 -1;28951 -1;28997 -1;27549 -1;27604 -1;28361 -1;28\
    427 -1;27862 -1;27928 -1;29035 -1;29078 -1;29131 -1;29197 -1;29263 -1;29341 -1;29407 -1;29\
    485 -1;29563 -1;29654 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05368 R002.0936;21830 R003.0999;24183 R002.0953;22235 R003.0977;24243 R002.0954;24654 R003.101\
    1;24841 R002.0955;25793 R003.0978;26466 R002.0956;25991 R003.0995;26552 R002.0957;26125 R003.0\
    979;26673 R002.0958;28184 R003.0990;28250 R002.0959;28951 R003.0980;28997 R003.0960;27549 R003\
    .0998;27604 R003.0961;28361 R003.0981;28427 R003.0962;27862 R003.0991;27928 R003.0963;29035 R0\
    03.0982;29078 R003.0964;29131 R003.0996;29197 R003.0965;29263 R003.0983;29341 R003.0966;29407 \
    R003.0992;29485 R003.0967;29563 R003.0984;29654 R003.0968"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02071 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-337261) 67108864, degreeTerms% "02071 1;02074 \
    -1;05380 -1;06478 -1;07526 -1;08932 -1;08724 -1;09235 -1;12033 -1;12152 -1;10001 -1;12682 -1;1\
    1038 -1;13429 -1;13530 -1;13733 -1;13981 -1;14257 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02074 P003.0966;05380 P003.0991;06478 P003.0969;07526 P003.0984;08932 P003.0970;08724 P003.099\
    2;09235 P003.0973;12033 P003.0986;12152 R003.1013;10001 P003.0993;12682 P003.0977;11038 P003.0\
    988;13429 P003.1000;13530 P003.0994;13733 P003.0981;13981 P003.0990;14257 P003.0982"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02071 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (64235) 16777216, degreeTerms% "02071 1;0208\
    3 -1;04575 -1;06478 -1;06428 -1;08932 -1;06678 -1;09235 -1;09193 -1;12152 -1;12344 -1;1268\
    2 -1;12660 -1;13429 -1;12889 -1;13733 -1;13677 -1;14257 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02083 P003.0966;04575 P003.0967;06428 P003.0968;06478 P003.0969;08932 P003.0970;06678 P003.097\
    1;09193 R003.1014;09235 P003.0973;12152 R003.1013;12344 P003.0975;12660 P003.0999;12682 P003.0\
    977;13429 P003.1000;12889 P003.0979;13677 P003.0980;13733 P003.0981;14257 P003.0982"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 0 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7,
    row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows05584
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05600


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02071 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (534157) 67108864, degreeTerms% "02071 1;0207\
    8 -1;05252 -1;07526 -1;06428 -1;08932 -1;08673 -1;12033 -1;09193 -1;12152 -1;09895 -1;1103\
    8 -1;12660 -1;13429 -1;13474 -1;13981 -1;13677 -1;14257 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02078 P003.0966;05252 P003.0983;06428 P003.0968;07526 P003.0984;08932 P003.0970;08673 P003.098\
    5;09193 R003.1014;12033 P003.0986;12152 R003.1013;09895 P003.0987;12660 P003.0999;11038 P003.0\
    988;13429 P003.1000;13474 P003.0989;13677 P003.0980;13981 P003.0990;14257 P003.0982"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02071 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-54677) 2097152, degreeTerms% "02071 1;02073 -1;\
    05837 -1;08724 -1;06678 -1;09235 -1;08673 -1;12033 -1;09193 -1;12152 -1;12761 -1;13530 -1;1288\
    9 -1;13733 -1;13474 -1;13981 -1;13677 -1;14257 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02073 P003.0966;05837 P003.0995;06678 P003.0971;08673 P003.0985;09193 R003.1014;08724 P003.099\
    2;09235 P003.0973;12033 P003.0986;12152 R003.1013;12761 P003.0996;12889 P003.0979;13474 P003.0\
    989;13677 P003.0980;13530 P003.0994;13733 P003.0981;13981 P003.0990;14257 P003.0982"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02071 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2114797) 67108864, degreeTerms% "02071 1;02072 \
    -1;08560 -1;10001 -1;12344 -1;12682 -1;09895 -1;11038 -1;12660 -1;13429 -1;12761 -1;13530 -1;1\
    2889 -1;13733 -1;13474 -1;13981 -1;13677 -1;14257 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02072 P003.0966;08560 P003.0997;12344 P003.0975;09895 P003.0987;12660 P003.0999;10001 P003.099\
    3;12682 P003.0977;11038 P003.0988;13429 P003.1000;12761 P003.0996;12889 P003.0979;13474 P003.0\
    989;13677 P003.0980;13530 P003.0994;13733 P003.0981;13981 P003.0990;14257 P003.0982"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05374 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1397213) 67108864, degreeTerms% "05374 1;05\
    380 -1;16328 -1;17006 -1;17106 -1;18599 -1;18191 -1;18913 -1;22018 -1;22643 -1;18335 -1;22\
    314 -1;19253 -1;22876 -1;25718 -1;25950 -1;26278 -1;26978 -1;24184 -1;24245 -1;24844 -1;26\
    468 -1;26553 -1;26674 -1;28251 -1;28998 -1;27606 -1;28429 -1;27930 -1;29079 -1;29198 -1;29\
    342 -1;29486 -1;29655 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05380 R002.0936;16328 R002.0937;17006 R002.0938;17106 R002.0939;18599 R002.0940;18191 R002.094\
    1;18913 R002.0942;22018 R002.0943;22643 R002.0944;18335 R002.0945;22314 R002.0946;19253 R002.0\
    947;22876 R002.0948;25718 R002.0949;25950 R002.0950;26278 R002.0951;26978 R002.0952;24184 R002\
    .0953;24245 R002.0954;24844 R002.0955;26468 R002.0956;26553 R002.0957;26674 R002.0958;28251 R0\
    02.0959;28998 R003.0960;27606 R003.0961;28429 R003.0962;27930 R003.0963;29079 R003.1015;29198 \
    R003.0965;29342 R003.0966;29486 R003.0967;29655 R003.0968"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05374 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (213459) 16777216, degreeTerms% "05374 1;0537\
    9 -1;16445 -1;17006 -1;18413 -1;18599 -1;18478 -1;18913 -1;22555 -1;22643 -1;22136 -1;2231\
    4 -1;22792 -1;22876 -1;25906 -1;25950 -1;26900 -1;26978 -1;22237 -1;24245 -1;25795 -1;2646\
    8 -1;26126 -1;26674 -1;28952 -1;28998 -1;28363 -1;28429 -1;29036 -1;29079 -1;29264 -1;2934\
    2 -1;29564 -1;29655 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05379 R002.0936;16445 R003.0969;17006 R002.0938;18413 R003.1002;18599 R002.0940;18478 R003.097\
    1;18913 R002.0942;22555 R003.1003;22643 R002.0944;22136 R003.0973;22314 R002.0946;22792 R003.0\
    974;22876 R002.0948;25906 R003.0975;25950 R002.0950;26900 R003.0976;26978 R002.0952;22237 R003\
    .0977;24245 R002.0954;25795 R003.0978;26468 R002.0956;26126 R003.0979;26674 R002.0958;28952 R0\
    03.0980;28998 R003.0960;28363 R003.0981;28429 R003.0962;29036 R003.1016;29079 R003.1015;29264 \
    R003.0983;29342 R003.0966;29564 R003.0984;29655 R003.0968"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05374 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1096161) 67108864, degreeTerms% "05374 1;05\
    378 -1;16886 -1;17106 -1;18413 -1;18599 -1;21889 -1;22018 -1;22555 -1;22643 -1;19086 -1;19\
    253 -1;22792 -1;22876 -1;26212 -1;26278 -1;26900 -1;26978 -1;24660 -1;24844 -1;25795 -1;26\
    468 -1;28185 -1;28251 -1;28952 -1;28998 -1;27864 -1;27930 -1;29036 -1;29079 -1;29408 -1;29\
    486 -1;29564 -1;29655 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05378 R002.0936;16886 R003.1010;17106 R002.0939;18413 R003.1002;18599 R002.0940;21889 R003.098\
    6;22018 R002.0943;22555 R003.1003;22643 R002.0944;19086 R003.0987;19253 R002.0947;22792 R003.0\
    974;22876 R002.0948;26212 R003.0988;26278 R002.0951;26900 R003.0976;26978 R002.0952;24660 R003\
    .1011;24844 R002.0955;25795 R003.0978;26468 R002.0956;28185 R003.0990;28251 R002.0959;28952 R0\
    03.0980;28998 R003.0960;27864 R003.0991;27930 R003.0963;29036 R003.1016;29079 R003.1015;29408 \
    R003.0992;29486 R003.0967;29564 R003.0984;29655 R003.0968"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05374 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-531397) 33554432, degreeTerms% "05374 1;05377 -\
    1;17958 -1;18191 -1;18478 -1;18913 -1;21889 -1;22018 -1;22555 -1;22643 -1;25687 -1;25718 -1;25\
    906 -1;25950 -1;26212 -1;26278 -1;26900 -1;26978 -1;25992 -1;26553 -1;26126 -1;26674 -1;28185 \
    -1;28251 -1;28952 -1;28998 -1;29132 -1;29198 -1;29264 -1;29342 -1;29408 -1;29486 -1;29564 -1;2\
    9655 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05377 R002.0936;17958 R003.0993;18191 R002.0941;18478 R003.0971;18913 R002.0942;21889 R003.098\
    6;22018 R002.0943;22555 R003.1003;22643 R002.0944;25687 R003.0994;25718 R002.0949;25906 R003.0\
    975;25950 R002.0950;26212 R003.0988;26278 R002.0951;26900 R003.0976;26978 R002.0952;25992 R003\
    .0995;26553 R002.0957;26126 R003.0979;26674 R002.0958;28185 R003.0990;28251 R002.0959;28952 R0\
    03.0980;28998 R003.0960;29132 R003.0996;29198 R003.0965;29264 R003.0983;29342 R003.0966;29408 \
    R003.0992;29486 R003.0967;29564 R003.0984;29655 R003.0968"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05374 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-929421) 33554432, degreeTerms% "05374 1;05376 -\
    1;18147 -1;18335 -1;22136 -1;22314 -1;19086 -1;19253 -1;22792 -1;22876 -1;25687 -1;25718 -1;25\
    906 -1;25950 -1;26212 -1;26278 -1;26900 -1;26978 -1;27551 -1;27606 -1;28363 -1;28429 -1;27864 \
    -1;27930 -1;29036 -1;29079 -1;29132 -1;29198 -1;29264 -1;29342 -1;29408 -1;29486 -1;29564 -1;2\
    9655 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05376 R002.0936;18147 R003.0997;18335 R002.0945;22136 R003.0973;22314 R002.0946;19086 R003.098\
    7;19253 R002.0947;22792 R003.0974;22876 R002.0948;25687 R003.0994;25718 R002.0949;25906 R003.0\
    975;25950 R002.0950;26212 R003.0988;26278 R002.0951;26900 R003.0976;26978 R002.0952;27551 R003\
    .0998;27606 R003.0961;28363 R003.0981;28429 R003.0962;27864 R003.0991;27930 R003.0963;29036 R0\
    03.1016;29079 R003.1015;29132 R003.0996;29198 R003.0965;29264 R003.0983;29342 R003.0966;29408 \
    R003.0992;29486 R003.0967;29564 R003.0984;29655 R003.0968"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05374 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-496195) 16777216, degreeTerms% "05374 1;05375 -\
    1;21831 -1;24184 -1;22237 -1;24245 -1;24660 -1;24844 -1;25795 -1;26468 -1;25992 -1;26553 -1;26\
    126 -1;26674 -1;28185 -1;28251 -1;28952 -1;28998 -1;27551 -1;27606 -1;28363 -1;28429 -1;27864 \
    -1;27930 -1;29036 -1;29079 -1;29132 -1;29198 -1;29264 -1;29342 -1;29408 -1;29486 -1;29564 -1;2\
    9655 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05375 R002.0936;21831 R003.0999;24184 R002.0953;22237 R003.0977;24245 R002.0954;24660 R003.101\
    1;24844 R002.0955;25795 R003.0978;26468 R002.0956;25992 R003.0995;26553 R002.0957;26126 R003.0\
    979;26674 R002.0958;28185 R003.0990;28251 R002.0959;28952 R003.0980;28998 R003.0960;27551 R003\
    .0998;27606 R003.0961;28363 R003.0981;28429 R003.0962;27864 R003.0991;27930 R003.0963;29036 R0\
    03.1016;29079 R003.1015;29132 R003.0996;29198 R003.0965;29264 R003.0983;29342 R003.0966;29408 \
    R003.0992;29486 R003.0967;29564 R003.0984;29655 R003.0968"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00617 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-386481) 33554432, degreeTerms% "00617 1;00621 -\
    1;01691 -1;03052 -1;01800 -1;03385 -1;03050 -1;03628 -1;03383 -1;03723 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00621 P001.0478;01691 P002.0768;01800 P002.0769;03050 P002.0770;03383 P002.0771;03052 P002.077\
    2;03385 P002.0773;03628 P002.0774;03723 P002.0834"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00617 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1061501) 67108864, degreeTerms% "00617 1;0061\
    8 -1;02125 -1;03052 -1;02832 -1;03385 -1;03159 -1;03628 -1;03541 -1;03723 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00618 P001.0478;02125 P002.0814;02832 P002.0820;03052 P002.0772;03385 P002.0773;03159 P002.078\
    1;03541 P002.0835;03628 P002.0774;03723 P002.0834"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00617 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-974479) 67108864, degreeTerms% "00617 1;00628 \
    -1;01550 -1;01800 -1;02832 -1;03385 -1;02827 -1;03383 -1;03541 -1;03723 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00628 P001.0478;01550 P002.0776;01800 P002.0769;02827 P002.0817;03383 P002.0771;02832 P002.082\
    0;03385 P002.0773;03541 P002.0835;03723 P002.0834"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00617 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1013223) 33554432, degreeTerms% "00617 1;0061\
    9 -1;02115 -1;03050 -1;03159 -1;03628 -1;02827 -1;03383 -1;03541 -1;03723 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00619 P001.0478;02115 P002.0780;02827 P002.0817;03050 P002.0770;03383 P002.0771;03159 P002.078\
    1;03541 P002.0835;03628 P002.0774;03723 P002.0834"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02113 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (526461) 67108864, degreeTerms% "02113 1;02116 -\
    1;05387 -1;06506 -1;07508 -1;08953 -1;08752 -1;09263 -1;12046 -1;12165 -1;09994 -1;12707 -1;11\
    013 -1;13431 -1;13563 -1;13766 -1;13995 -1;14271 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02116 P003.0966;05387 P003.0991;06506 P003.0969;07508 P003.0984;08953 P003.0970;08752 P003.099\
    2;09263 P003.0973;12046 P003.0986;12165 R003.1013;09994 P003.0993;12707 P003.0977;11013 P003.0\
    988;13431 P003.0978;13563 P003.0994;13766 P003.0981;13995 P003.0990;14271 P003.0982"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02113 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-232357) 16777216, degreeTerms% "02113 1;02125 \
    -1;04587 -1;06506 -1;06442 -1;08953 -1;06685 -1;09263 -1;09199 -1;12165 -1;12398 -1;12707 -1;1\
    2662 -1;13431 -1;12910 -1;13766 -1;13703 -1;14271 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02125 P003.0966;04587 P003.0967;06442 P003.0968;06506 P003.0969;08953 P003.0970;06685 P003.097\
    1;09199 R003.1014;09263 P003.0973;12165 R003.1013;12398 P003.0975;12662 P003.0976;12707 P003.0\
    977;13431 P003.0978;12910 P003.0979;13703 P003.0980;13766 P003.0981;14271 P003.0982"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02113 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-142169) 33554432, degreeTerms% "02113 1;02120 \
    -1;05231 -1;07508 -1;06442 -1;08953 -1;08680 -1;12046 -1;09199 -1;12165 -1;09874 -1;11013 -1;1\
    2662 -1;13431 -1;13500 -1;13995 -1;13703 -1;14271 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02120 P003.0966;05231 P003.0983;06442 P003.0968;07508 P003.0984;08953 P003.0970;08680 P003.098\
    5;09199 R003.1014;12046 P003.0986;12165 R003.1013;09874 P003.0987;12662 P003.0976;11013 P003.0\
    988;13431 P003.0978;13500 P003.0989;13703 P003.0980;13995 P003.0990;14271 P003.0982"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 1 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7,
    row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows05600
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05616


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02113 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-2056387) 67108864, degreeTerms% "02113 1;02115 \
    -1;05843 -1;08752 -1;06685 -1;09263 -1;08680 -1;12046 -1;09199 -1;12165 -1;12782 -1;13563 -1;1\
    2910 -1;13766 -1;13500 -1;13995 -1;13703 -1;14271 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02115 P003.0966;05843 P003.0995;06685 P003.0971;08680 P003.0985;09199 R003.1014;08752 P003.099\
    2;09263 P003.0973;12046 P003.0986;12165 R003.1013;12782 P003.1003;12910 P003.0979;13500 P003.0\
    989;13703 P003.0980;13563 P003.0994;13766 P003.0981;13995 P003.0990;14271 P003.0982"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02113 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (18637) 8388608, degreeTerms% "02113 1;02114 -1;0\
    8627 -1;09994 -1;12398 -1;12707 -1;09874 -1;11013 -1;12662 -1;13431 -1;12782 -1;13563 -1;1291\
    0 -1;13766 -1;13500 -1;13995 -1;13703 -1;14271 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02114 P003.0966;08627 P003.0997;12398 P003.0975;09874 P003.0987;12662 P003.0976;09994 P003.099\
    3;12707 P003.0977;11013 P003.0988;13431 P003.0978;12782 P003.1003;12910 P003.0979;13500 P003.0\
    989;13703 P003.0980;13563 P003.0994;13766 P003.0981;13995 P003.0990;14271 P003.0982"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01681 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-389061) 33554432, degreeTerms% "01681 1;01691 -\
    1;04206 -1;05806 -1;04445 -1;06983 -1;05804 -1;08530 -1;06981 -1;09477 -1;07392 -1;10188 -1;08\
    049 -1;10901 -1;10186 -1;11477 -1;10899 -1;11758 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01691 P002.0776;04206 P002.0782;04445 P002.0783;05804 P002.0784;06981 P002.0785;05806 P002.078\
    6;06983 P002.0787;08530 P002.0788;09477 P002.0789;07392 P002.0790;08049 P002.0791;10186 P002.0\
    792;10899 P002.0793;10188 P002.0794;10901 P002.0795;11477 P002.0796;11758 P002.0797"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01681 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-32357) 33554432, degreeTerms% "01681 1;0168\
    3 -1;05386 -1;05806 -1;06603 -1;06983 -1;08456 -1;08530 -1;09327 -1;09477 -1;09991 -1;1018\
    8 -1;10666 -1;10901 -1;11252 -1;11477 -1;11603 -1;11758 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01683 P002.0776;05386 P002.0816;05806 P002.0786;06603 P002.0800;06983 P002.0787;08456 P002.080\
    8;08530 P002.0788;09327 P002.0801;09477 P002.0789;09991 P002.0812;10188 P002.0794;10666 P002.0\
    804;10901 P002.0795;11252 P002.0810;11477 P002.0796;11603 P002.0805;11758 P002.0797"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01681 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-511987) 67108864, degreeTerms% "01681 1;01687 -\
    1;04282 -1;04445 -1;06603 -1;06983 -1;06601 -1;06981 -1;09327 -1;09477 -1;07686 -1;08049 -1;10\
    666 -1;10901 -1;10664 -1;10899 -1;11603 -1;11758 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01687 P002.0776;04282 P002.0818;04445 P002.0783;06601 P002.0799;06981 P002.0785;06603 P002.080\
    0;06983 P002.0787;09327 P002.0801;09477 P002.0789;07686 P002.0819;08049 P002.0791;10664 P002.0\
    803;10899 P002.0793;10666 P002.0804;10901 P002.0795;11603 P002.0805;11758 P002.0797"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01681 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1448833) 67108864, degreeTerms% "01681 1;01684 \
    -1;05384 -1;05804 -1;08456 -1;08530 -1;06601 -1;06981 -1;09327 -1;09477 -1;09989 -1;10186 -1;1\
    1252 -1;11477 -1;10664 -1;10899 -1;11603 -1;11758 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01684 P002.0776;05384 P002.0807;05804 P002.0784;06601 P002.0799;06981 P002.0785;08456 P002.080\
    8;08530 P002.0788;09327 P002.0801;09477 P002.0789;09989 P002.0809;10186 P002.0792;10664 P002.0\
    803;10899 P002.0793;11252 P002.0810;11477 P002.0796;11603 P002.0805;11758 P002.0797"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01681 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-43155) 8388608, degreeTerms% "01681 1;01682 -1;\
    07197 -1;07392 -1;09991 -1;10188 -1;07686 -1;08049 -1;10666 -1;10901 -1;09989 -1;10186 -1;1125\
    2 -1;11477 -1;10664 -1;10899 -1;11603 -1;11758 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01682 P002.0776;07197 P002.0811;07392 P002.0790;07686 P002.0819;08049 P002.0791;09989 P002.080\
    9;10186 P002.0792;10664 P002.0803;10899 P002.0793;09991 P002.0812;10188 P002.0794;10666 P002.0\
    804;10901 P002.0795;11252 P002.0810;11477 P002.0796;11603 P002.0805;11758 P002.0797"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05381 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-156851) 33554432, degreeTerms% "05381 1;05387 -\
    1;16329 -1;17007 -1;17105 -1;18601 -1;18192 -1;18914 -1;22019 -1;22645 -1;18334 -1;22312 -1;19\
    252 -1;22874 -1;25721 -1;25953 -1;26277 -1;26979 -1;24188 -1;24250 -1;24843 -1;26474 -1;26560 \
    -1;26681 -1;28252 -1;28999 -1;27605 -1;28428 -1;27929 -1;29079 -1;29199 -1;29343 -1;29487 -1;2\
    9656 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05387 R002.0936;16329 R002.0937;17007 R002.0938;17105 R002.0939;18601 R002.0940;18192 R002.094\
    1;18914 R002.0942;22019 R002.0943;22645 R002.0944;18334 R002.0945;22312 R002.0946;19252 R002.0\
    947;22874 R002.0948;25721 R002.0949;25953 R002.0950;26277 R002.0951;26979 R002.0952;24188 R002\
    .0953;24250 R002.0954;24843 R002.0955;26474 R002.0956;26560 R002.0957;26681 R002.0958;28252 R0\
    02.0959;28999 R003.0960;27605 R003.0961;28428 R003.0962;27929 R003.0963;29079 R003.0964;29199 \
    R003.0965;29343 R003.0966;29487 R003.0967;29656 R003.0968"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05381 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-130317) 67108864, degreeTerms% "05381 1;05386 -\
    1;16449 -1;17007 -1;18417 -1;18601 -1;18482 -1;18914 -1;22559 -1;22645 -1;22135 -1;22312 -1;22\
    790 -1;22874 -1;25909 -1;25953 -1;26901 -1;26979 -1;22242 -1;24250 -1;25800 -1;26474 -1;26131 \
    -1;26681 -1;28953 -1;28999 -1;28362 -1;28428 -1;29036 -1;29079 -1;29265 -1;29343 -1;29565 -1;2\
    9656 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05386 R002.0936;16449 R003.0969;17007 R002.0938;18417 R003.1002;18601 R002.0940;18482 R003.097\
    1;18914 R002.0942;22559 R003.1003;22645 R002.0944;22135 R003.0973;22312 R002.0946;22790 R003.0\
    974;22874 R002.0948;25909 R003.0975;25953 R002.0950;26901 R003.0976;26979 R002.0952;22242 R003\
    .0977;24250 R002.0954;25800 R003.0978;26474 R002.0956;26131 R003.0979;26681 R002.0958;28953 R0\
    03.0980;28999 R003.0960;28362 R003.0981;28428 R003.0962;29036 R003.0982;29079 R003.0964;29265 \
    R003.0983;29343 R003.0966;29565 R003.0984;29656 R003.0968"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05381 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (320607) 33554432, degreeTerms% "05381 1;0538\
    5 -1;16881 -1;17105 -1;18417 -1;18601 -1;21890 -1;22019 -1;22559 -1;22645 -1;19085 -1;1925\
    2 -1;22790 -1;22874 -1;26211 -1;26277 -1;26901 -1;26979 -1;24656 -1;24843 -1;25800 -1;2647\
    4 -1;28186 -1;28252 -1;28953 -1;28999 -1;27863 -1;27929 -1;29036 -1;29079 -1;29409 -1;2948\
    7 -1;29565 -1;29656 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05385 R002.0936;16881 R003.1010;17105 R002.0939;18417 R003.1002;18601 R002.0940;21890 R003.098\
    6;22019 R002.0943;22559 R003.1003;22645 R002.0944;19085 R003.0987;19252 R002.0947;22790 R003.0\
    974;22874 R002.0948;26211 R003.0988;26277 R002.0951;26901 R003.0976;26979 R002.0952;24656 R003\
    .1011;24843 R002.0955;25800 R003.0978;26474 R002.0956;28186 R003.0990;28252 R002.0959;28953 R0\
    03.0980;28999 R003.0960;27863 R003.0991;27929 R003.0963;29036 R003.0982;29079 R003.0964;29409 \
    R003.0992;29487 R003.0967;29565 R003.0984;29656 R003.0968"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05381 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-516589) 33554432, degreeTerms% "05381 1;05\
    384 -1;17959 -1;18192 -1;18482 -1;18914 -1;21890 -1;22019 -1;22559 -1;22645 -1;25690 -1;25\
    721 -1;25909 -1;25953 -1;26211 -1;26277 -1;26901 -1;26979 -1;25997 -1;26560 -1;26131 -1;26\
    681 -1;28186 -1;28252 -1;28953 -1;28999 -1;29133 -1;29199 -1;29265 -1;29343 -1;29409 -1;29\
    487 -1;29565 -1;29656 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05384 R002.0936;17959 R003.0993;18192 R002.0941;18482 R003.0971;18914 R002.0942;21890 R003.098\
    6;22019 R002.0943;22559 R003.1003;22645 R002.0944;25690 R003.0994;25721 R002.0949;25909 R003.0\
    975;25953 R002.0950;26211 R003.0988;26277 R002.0951;26901 R003.0976;26979 R002.0952;25997 R003\
    .0995;26560 R002.0957;26131 R003.0979;26681 R002.0958;28186 R003.0990;28252 R002.0959;28953 R0\
    03.0980;28999 R003.0960;29133 R003.0996;29199 R003.0965;29265 R003.0983;29343 R003.0966;29409 \
    R003.0992;29487 R003.0967;29565 R003.0984;29656 R003.0968"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05381 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (271589) 67108864, degreeTerms% "05381 1;05383 -\
    1;18153 -1;18334 -1;22135 -1;22312 -1;19085 -1;19252 -1;22790 -1;22874 -1;25690 -1;25721 -1;25\
    909 -1;25953 -1;26211 -1;26277 -1;26901 -1;26979 -1;27550 -1;27605 -1;28362 -1;28428 -1;27863 \
    -1;27929 -1;29036 -1;29079 -1;29133 -1;29199 -1;29265 -1;29343 -1;29409 -1;29487 -1;29565 -1;2\
    9656 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05383 R002.0936;18153 R003.0997;18334 R002.0945;22135 R003.0973;22312 R002.0946;19085 R003.098\
    7;19252 R002.0947;22790 R003.0974;22874 R002.0948;25690 R003.0994;25721 R002.0949;25909 R003.0\
    975;25953 R002.0950;26211 R003.0988;26277 R002.0951;26901 R003.0976;26979 R002.0952;27550 R003\
    .0998;27605 R003.0961;28362 R003.0981;28428 R003.0962;27863 R003.0991;27929 R003.0963;29036 R0\
    03.0982;29079 R003.0964;29133 R003.0996;29199 R003.0965;29265 R003.0983;29343 R003.0966;29409 \
    R003.0992;29487 R003.0967;29565 R003.0984;29656 R003.0968"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05381 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (170065) 33554432, degreeTerms% "05381 1;05382 -\
    1;21836 -1;24188 -1;22242 -1;24250 -1;24656 -1;24843 -1;25800 -1;26474 -1;25997 -1;26560 -1;26\
    131 -1;26681 -1;28186 -1;28252 -1;28953 -1;28999 -1;27550 -1;27605 -1;28362 -1;28428 -1;27863 \
    -1;27929 -1;29036 -1;29079 -1;29133 -1;29199 -1;29265 -1;29343 -1;29409 -1;29487 -1;29565 -1;2\
    9656 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05382 R002.0936;21836 R003.0999;24188 R002.0953;22242 R003.0977;24250 R002.0954;24656 R003.101\
    1;24843 R002.0955;25800 R003.0978;26474 R002.0956;25997 R003.0995;26560 R002.0957;26131 R003.0\
    979;26681 R002.0958;28186 R003.0990;28252 R002.0959;28953 R003.0980;28999 R003.0960;27550 R003\
    .0998;27605 R003.0961;28362 R003.0981;28428 R003.0962;27863 R003.0991;27929 R003.0963;29036 R0\
    03.0982;29079 R003.0964;29133 R003.0996;29199 R003.0965;29265 R003.0983;29343 R003.0966;29409 \
    R003.0992;29487 R003.0967;29565 R003.0984;29656 R003.0968"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02155 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-755223) 67108864, degreeTerms% "02155 1;02158 \
    -1;05394 -1;06555 -1;07563 -1;09006 -1;08766 -1;09276 -1;12065 -1;12184 -1;10036 -1;12714 -1;1\
    1070 -1;13446 -1;13570 -1;13773 -1;14009 -1;14285 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02158 P003.0966;05394 P003.0991;06555 P003.0969;07563 P003.0984;09006 P003.0970;08766 P003.099\
    2;09276 P003.0973;12065 P003.0986;12184 R003.1013;10036 P003.0993;12714 P003.0977;11070 P003.0\
    988;13446 P003.1000;13570 P003.0994;13773 P003.0981;14009 P003.0990;14285 P003.0982"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02155 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (63943) 33554432, degreeTerms% "02155 1;0216\
    3 -1;04600 -1;06555 -1;06554 -1;09006 -1;06744 -1;09276 -1;09274 -1;12184 -1;12338 -1;1271\
    4 -1;12713 -1;13446 -1;12931 -1;13773 -1;13771 -1;14285 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02163 P003.0966;04600 P003.0967;06554 P003.0968;06555 P003.0969;09006 P003.0970;06744 P003.097\
    1;09274 R003.1014;09276 P003.0973;12184 R003.1013;12338 P003.0975;12713 P003.0999;12714 P003.0\
    977;13446 P003.1000;12931 P003.0979;13771 P003.0980;13773 P003.0981;14285 P003.0982"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02155 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1257561) 67108864, degreeTerms% "02155 1;0\
    2159 -1;05392 -1;07563 -1;06554 -1;09006 -1;08764 -1;12065 -1;09274 -1;12184 -1;10035 -1;1\
    1070 -1;12713 -1;13446 -1;13568 -1;14009 -1;13771 -1;14285 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02159 P003.0966;05392 P003.0983;06554 P003.0968;07563 P003.0984;09006 P003.0970;08764 P003.098\
    5;09274 R003.1014;12065 P003.0986;12184 R003.1013;10035 P003.0987;12713 P003.0999;11070 P003.0\
    988;13446 P003.1000;13568 P003.0989;13771 P003.0980;14009 P003.0990;14285 P003.0982"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 1 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7,
    row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows05616
end
end
