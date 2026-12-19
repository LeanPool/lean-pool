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
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.P000
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.P001
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.P002
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.P003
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
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size6Mask00758
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.Keys.P002
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.R000
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.R001
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.R004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part006
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section

/- ENReplay.Batches.Degree.B0100 -/
section
/- ENReplay.Batches.Degree.B0100 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows06400


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05870 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1504193) 33554432, degreeTerms% "05870 1;05871 \
    -1;21912 -1;22342 -1;24277 -1;24345 -1;26003 -2;26190 -2;26741 -2;26873 -2;30311 -1;30346 -1;3\
    0759 -1;30801 -1;31307 -1;31340 -2;31373 -1;31404 -2;31461 -4;31513 -2;31538 -1;31583 -2;3162\
    4 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05871 R003.1193;21912 R003.1189;22342 R003.1137;24277 R003.1165;24345 R003.1138;26003 R003.117\
    9;26190 R003.1139;26741 R003.1166;26873 R003.1140;26003 R003.1186;26190 R003.1141;26741 R003.1\
    167;26873 R003.1142;30311 R003.1180;30346 R003.1143;30759 R003.1168;30801 R003.1144;31307 R003\
    .1190;31340 R003.1153;31340 R003.1173;31373 R003.1154;31404 R003.1183;31461 R003.1155;31461 R0\
    03.1174;31513 R003.1156;31404 R003.1188;31461 R003.1157;31461 R003.1175;31513 R003.1158;31538 \
    R003.1184;31583 R003.1159;31583 R003.1176;31624 R003.1160"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05870 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1504193) 33554432, degreeTerms% "05870 1;05871 \
    -1;21912 -1;24277 -1;22342 -1;24345 -1;26003 -2;26741 -2;26190 -2;26873 -2;30311 -1;30759 -1;3\
    0346 -1;30801 -1;31307 -1;31340 -2;31373 -1;31404 -2;31461 -4;31513 -2;31538 -1;31583 -2;3162\
    4 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05871 R003.1193;21912 R003.1189;22342 R003.1137;24277 R003.1165;24345 R003.1138;26003 R003.117\
    9;26190 R003.1139;26741 R003.1166;26873 R003.1140;26003 R003.1186;26190 R003.1141;26741 R003.1\
    167;26873 R003.1142;30311 R003.1180;30346 R003.1143;30759 R003.1168;30801 R003.1144;31307 R003\
    .1190;31340 R003.1153;31340 R003.1173;31373 R003.1154;31404 R003.1183;31461 R003.1155;31461 R0\
    03.1174;31513 R003.1156;31404 R003.1188;31461 R003.1157;31461 R003.1175;31513 R003.1158;31538 \
    R003.1184;31583 R003.1159;31583 R003.1176;31624 R003.1160"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02168 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (95603) 33554432, degreeTerms% "02168 1;02178 -1;\
    04610 -1;06764 -1;06560 -2;09288 -2;09010 -1;12188 -1;12361 -1;12957 -1;12633 -2;13791 -2;1341\
    1 -1;14290 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02178 P003.0966;04610 P003.0967;06560 P003.0968;06560 P003.0969;09010 P003.0970;06764 P003.097\
    1;09288 P003.0972;09288 P003.0973;12188 P003.0974;12361 P003.0975;12633 P003.0976;12633 P003.1\
    002;13411 P003.0978;12957 P003.0979;13791 P003.0980;13791 P003.0981;14290 P003.0982"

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
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02168 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1531979) 67108864, degreeTerms% "02168 1;02170 \
    -1;05878 -1;06764 -1;08779 -2;09288 -2;12069 -1;12188 -1;12815 -1;12957 -1;13588 -2;13791 -2;1\
    4014 -1;14290 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02170 P003.0966;05878 P003.0995;06764 P003.0971;08779 P003.0985;09288 P003.0972;08779 P003.099\
    2;09288 P003.0973;12069 R003.1126;12188 P003.0974;12815 P003.0996;12957 P003.0979;13588 P003.0\
    989;13791 P003.0980;13588 P003.0994;13791 P003.0981;14014 P003.0990;14290 P003.0982"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02168 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-431635) 16777216, degreeTerms% "02168 1;02173 -\
    1;05293 -1;06560 -1;08779 -1;09288 -1;07493 -1;09010 -1;12069 -1;12188 -1;09842 -1;12633 -1;13\
    588 -1;13791 -1;10990 -1;13411 -1;14014 -1;14290 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02173 P003.1001;05293 P003.0983;06560 P003.0968;07493 R003.1127;09010 P003.0970;08779 P003.098\
    5;09288 P003.0972;12069 R003.1126;12188 P003.0974;09842 P003.0987;12633 P003.0976;10990 P003.0\
    988;13411 P003.0978;13588 P003.0989;13791 P003.0980;14014 P003.0990;14290 P003.0982"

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

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-431635) 16777216, degreeTerms% "02168 1;02173 -\
    1;05293 -1;06560 -1;08779 -1;09288 -1;07493 -1;09010 -1;12069 -1;12188 -1;09842 -1;12633 -1;13\
    588 -1;13791 -1;10990 -1;13411 -1;14014 -1;14290 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02168 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-489639) 67108864, degreeTerms% "02168 1;02169 -\
    1;08552 -1;12361 -1;12815 -1;12957 -1;09842 -2;12633 -2;13588 -2;13791 -2;10990 -1;13411 -1;14\
    014 -1;14290 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02169 P003.0966;08552 P003.0997;12361 P003.0975;09842 P003.0987;12633 P003.0976;09842 P003.099\
    3;12633 P003.1002;10990 P003.0988;13411 P003.0978;12815 P003.0996;12957 P003.0979;13588 P003.0\
    989;13791 P003.0980;13588 P003.0994;13791 P003.0981;14014 P003.0990;14290 P003.0982"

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
  DegreeReuse.fromVerified 4 ⟨758, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05874 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-109821) 16777216, degreeTerms% "05874 1;05879 -\
    1;16477 -1;17252 -1;18540 -2;19352 -2;22597 -1;23179 -1;22345 -1;24347 -1;26193 -2;26876 -2;30\
    347 -1;30802 -1;24285 -1;24360 -1;26766 -2;26898 -2;30774 -1;30825 -1;31341 -1;31374 -1;31462 \
    -2;31514 -2;31584 -1;31625 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05879 R003.1128;16477 R003.1129;17252 R003.1130;18540 R003.1131;19352 R003.1132;18540 R003.113\
    3;19352 R003.1134;22597 R003.1135;23179 R003.1136;22345 R003.1137;24347 R003.1138;26193 R003.1\
    139;26876 R003.1140;26193 R003.1141;26876 R003.1142;30347 R003.1143;30802 R003.1144;24285 R003\
    .1145;24360 R003.1146;26766 R003.1147;26898 R003.1148;26766 R003.1149;26898 R003.1150;30774 R0\
    03.1151;30825 R003.1152;31341 R003.1153;31374 R003.1154;31462 R003.1155;31514 R003.1156;31462 \
    R003.1157;31514 R003.1158;31584 R003.1159;31625 R003.1160"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05874 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (360453) 16777216, degreeTerms% "05874 1;0587\
    8 -1;16483 -1;17252 -1;18552 -2;19352 -2;22606 -1;23179 -1;24280 -1;24347 -1;26744 -2;2687\
    6 -2;30760 -1;30802 -1;22349 -1;24360 -1;26204 -2;26898 -2;30364 -1;30825 -1;31347 -1;3137\
    4 -1;31471 -2;31514 -2;31590 -1;31625 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05878 R003.1128;16483 R003.1161;17252 R003.1130;18552 R003.1162;19352 R003.1132;18552 R003.116\
    3;19352 R003.1134;22606 R003.1164;23179 R003.1136;24280 R003.1165;24347 R003.1138;26744 R003.1\
    166;26876 R003.1140;26744 R003.1167;26876 R003.1142;30760 R003.1168;30802 R003.1144;22349 R003\
    .1169;24360 R003.1146;26204 R003.1170;26898 R003.1148;26204 R003.1171;26898 R003.1150;30364 R0\
    03.1172;30825 R003.1152;31347 R003.1173;31374 R003.1154;31471 R003.1174;31514 R003.1156;31471 \
    R003.1175;31514 R003.1158;31590 R003.1176;31625 R003.1160"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05874 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-689147) 67108864, degreeTerms% "05874 1;05877 -\
    1;17953 -1;18540 -1;18552 -1;19352 -1;22494 -1;22597 -1;22606 -1;23179 -1;26002 -1;26193 -1;26\
    744 -1;26876 -1;30312 -1;30347 -1;30760 -1;30802 -1;26018 -1;26766 -1;26204 -1;26898 -1;30322 \
    -1;30774 -1;30364 -1;30825 -1;31405 -1;31462 -1;31471 -1;31514 -1;31539 -1;31584 -1;31590 -1;3\
    1625 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05877 R003.1192;17953 R003.1177;18540 R003.1131;18552 R003.1162;19352 R003.1132;22494 R003.117\
    8;22597 R003.1135;22606 R003.1164;23179 R003.1136;26002 R003.1179;26193 R003.1139;26744 R003.1\
    166;26876 R003.1140;30312 R003.1180;30347 R003.1143;30760 R003.1168;30802 R003.1144;26018 R003\
    .1181;26766 R003.1147;26204 R003.1170;26898 R003.1148;30322 R003.1182;30774 R003.1151;30364 R0\
    03.1172;30825 R003.1152;31405 R003.1183;31462 R003.1155;31471 R003.1174;31514 R003.1156;31539 \
    R003.1184;31584 R003.1159;31590 R003.1176;31625 R003.1160"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-689147) 67108864, degreeTerms% "05874 1;05\
    877 -1;17953 -1;18540 -1;18552 -1;19352 -1;22494 -1;22597 -1;22606 -1;23179 -1;26002 -1;26\
    193 -1;26744 -1;26876 -1;30312 -1;30347 -1;30760 -1;30802 -1;26018 -1;26766 -1;26204 -1;26\
    898 -1;30322 -1;30774 -1;30364 -1;30825 -1;31405 -1;31462 -1;31471 -1;31514 -1;31539 -1;31\
    584 -1;31590 -1;31625 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05874 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2468573) 67108864, degreeTerms% "05874 1;0\
    5876 -1;21915 -1;22345 -1;24280 -1;24347 -1;26002 -2;26193 -2;26744 -2;26876 -2;30312 -1;3\
    0347 -1;30760 -1;30802 -1;31308 -1;31341 -1;31347 -1;31374 -1;31405 -2;31462 -2;31471 -2;3\
    1514 -2;31539 -1;31584 -1;31590 -1;31625 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05876 R003.1128;21915 R003.1189;22345 R003.1137;24280 R003.1165;24347 R003.1138;26002 R003.117\
    9;26193 R003.1139;26744 R003.1166;26876 R003.1140;26002 R003.1186;26193 R003.1141;26744 R003.1\
    167;26876 R003.1142;30312 R003.1180;30347 R003.1143;30760 R003.1168;30802 R003.1144;31308 R003\
    .1190;31341 R003.1153;31347 R003.1173;31374 R003.1154;31405 R003.1183;31462 R003.1155;31471 R0\
    03.1174;31514 R003.1156;31405 R003.1188;31462 R003.1157;31471 R003.1175;31514 R003.1158;31539 \
    R003.1184;31584 R003.1159;31590 R003.1176;31625 R003.1160"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05874 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1444785) 67108864, degreeTerms% "05874 1;0\
    5875 -1;21919 -1;24285 -1;22349 -1;24360 -1;26018 -2;26766 -2;26204 -2;26898 -2;30322 -1;3\
    0774 -1;30364 -1;30825 -1;31308 -1;31341 -1;31347 -1;31374 -1;31405 -2;31462 -2;31471 -2;3\
    1514 -2;31539 -1;31584 -1;31590 -1;31625 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05875 R003.1128;21919 R003.1191;24285 R003.1145;22349 R003.1169;24360 R003.1146;26018 R003.118\
    1;26766 R003.1147;26204 R003.1170;26898 R003.1148;26018 R003.1187;26766 R003.1149;26204 R003.1\
    171;26898 R003.1150;30322 R003.1182;30774 R003.1151;30364 R003.1172;30825 R003.1152;31308 R003\
    .1190;31341 R003.1153;31347 R003.1173;31374 R003.1154;31405 R003.1183;31462 R003.1155;31471 R0\
    03.1174;31514 R003.1156;31405 R003.1188;31462 R003.1157;31471 R003.1175;31514 R003.1158;31539 \
    R003.1184;31584 R003.1159;31590 R003.1176;31625 R003.1160"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00528 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-202241) 67108864, degreeTerms% "00528 1;00529 \
    -1;02215 -1;03273 -1;02792 -2;03523 -2;03278 -1;03644 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00529 P001.0604;02215 P002.0780;02792 P002.0777;02792 P002.0770;03278 R003.1207;03273 P002.078\
    1;03523 P002.0779;03523 P002.0774;03644 P002.0775"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-202241) 67108864, degreeTerms% "00528 1;00529 \
    -1;02215 -1;03273 -1;02792 -2;03523 -2;03278 -1;03644 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00528 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-77985) 33554432, degreeTerms% "00528 1;00533 -\
    1;01452 -1;02792 -2;03523 -1;01754 -1;03278 -2;03644 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00533 P003.0998;01452 P002.0776;01754 R003.1208;02792 P002.0777;03278 R003.1207;02792 P002.077\
    8;03278 P003.1007;03523 P002.0779;03644 P002.0775"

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

end EN.Certificate.ReplayDegreeRows.Rows06400
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06416


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00528 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-77985) 33554432, degreeTerms% "00528 1;0053\
    3 -1;01452 -1;02792 -2;03523 -1;01754 -1;03278 -2;03644 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00533 P003.0998;01452 P002.0776;01754 R003.1208;02792 P002.0777;03278 R003.1207;02792 P002.077\
    8;03278 P003.1007;03523 P002.0779;03644 P002.0775"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02205 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-594947) 67108864, degreeTerms% "02205 1;02207 -\
    1;05883 -1;06809 -1;08842 -2;09322 -2;12086 -1;12200 -1;12829 -1;13027 -1;13601 -2;13804 -2;14\
    027 -1;14303 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02207 P003.0966;05883 P003.0995;06809 P003.0971;08842 P003.0985;09322 P003.0972;08842 P003.099\
    2;09322 P003.0973;12086 R003.1126;12200 P003.0974;12829 P003.0996;13027 P003.0979;13601 P003.1\
    010;13804 P003.1008;13601 P003.1011;13804 P003.1009;14027 P003.0990;14303 P003.0982"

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
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02205 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (4483) 67108864, degreeTerms% "02205 1;02215 -1;0\
    4622 -1;06809 -1;06588 -2;09322 -2;09030 -1;12200 -1;12425 -1;13027 -1;12587 -2;13804 -2;1339\
    0 -1;14303 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02215 P003.0966;04622 P003.0967;06588 P003.0968;06588 P003.0969;09030 P003.0970;06809 P003.097\
    1;09322 P003.0972;09322 P003.0973;12200 P003.0974;12425 P003.0975;12587 P003.0976;12587 P003.1\
    002;13390 P003.0978;13027 P003.0979;13804 P003.1008;13804 P003.1009;14303 P003.0982"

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
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02205 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (75375) 33554432, degreeTerms% "02205 1;02210 -1;\
    05265 -1;08842 -1;06588 -1;09322 -1;07475 -1;12086 -1;09030 -1;12200 -1;09800 -1;13601 -1;1258\
    7 -1;13804 -1;10972 -1;14027 -1;13390 -1;14303 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02210 P003.1001;05265 P003.0983;06588 P003.0968;07475 R003.1127;09030 P003.0970;08842 P003.098\
    5;09322 P003.0972;12086 R003.1126;12200 P003.0974;09800 P003.0987;12587 P003.0976;10972 P003.0\
    988;13390 P003.0978;13601 P003.1010;13804 P003.1008;14027 P003.0990;14303 P003.0982"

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

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (75375) 33554432, degreeTerms% "02205 1;02210 -1;\
    05265 -1;08842 -1;06588 -1;09322 -1;07475 -1;12086 -1;09030 -1;12200 -1;09800 -1;13601 -1;1258\
    7 -1;13804 -1;10972 -1;14027 -1;13390 -1;14303 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02205 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-90531) 16777216, degreeTerms% "02205 1;0220\
    6 -1;08598 -1;12829 -1;12425 -1;13027 -1;09800 -2;13601 -2;12587 -2;13804 -2;10972 -1;1402\
    7 -1;13390 -1;14303 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02206 P003.0966;08598 P003.0997;12425 P003.0975;09800 P003.0987;12587 P003.0976;09800 P003.099\
    3;12587 P003.1002;10972 P003.0988;13390 P003.0978;12829 P003.0996;13027 P003.0979;13601 P003.1\
    010;13804 P003.1008;13601 P003.1011;13804 P003.1009;14027 P003.0990;14303 P003.0982"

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
  DegreeReuse.fromVerified 4 ⟨758, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05880 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (19027) 33554432, degreeTerms% "05880 1;05883 -1;\
    16484 -1;17253 -1;18554 -2;19353 -2;22608 -1;23180 -1;22356 -1;24363 -2;26213 -2;26904 -4;3036\
    5 -1;30826 -2;24292 -1;26772 -2;30775 -1;31348 -1;31375 -1;31472 -2;31515 -2;31591 -1;31626 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05883 R003.1193;16484 R003.1129;17253 R003.1130;18554 R003.1131;19353 R003.1132;18554 R003.113\
    3;19353 R003.1134;22608 R003.1135;23180 R003.1136;22356 R003.1137;24363 R003.1138;26213 R003.1\
    139;26904 R003.1140;26213 R003.1141;26904 R003.1142;30365 R003.1143;30826 R003.1144;24292 R003\
    .1145;24363 R003.1146;26772 R003.1147;26904 R003.1148;26772 R003.1149;26904 R003.1150;30775 R0\
    03.1151;30826 R003.1152;31348 R003.1153;31375 R003.1154;31472 R003.1155;31515 R003.1156;31472 \
    R003.1157;31515 R003.1158;31591 R003.1159;31626 R003.1160"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05880 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (19027) 33554432, degreeTerms% "05880 1;05883 -1;\
    16484 -1;17253 -1;18554 -2;19353 -2;22608 -1;23180 -1;24292 -1;24363 -2;26772 -2;26904 -4;3077\
    5 -1;30826 -2;22356 -1;26213 -2;30365 -1;31348 -1;31375 -1;31472 -2;31515 -2;31591 -1;31626 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05883 R003.1193;16484 R003.1129;17253 R003.1130;18554 R003.1131;19353 R003.1132;18554 R003.113\
    3;19353 R003.1134;22608 R003.1135;23180 R003.1136;22356 R003.1137;24363 R003.1138;26213 R003.1\
    139;26904 R003.1140;26213 R003.1141;26904 R003.1142;30365 R003.1143;30826 R003.1144;24292 R003\
    .1145;24363 R003.1146;26772 R003.1147;26904 R003.1148;26772 R003.1149;26904 R003.1150;30775 R0\
    03.1151;30826 R003.1152;31348 R003.1153;31375 R003.1154;31472 R003.1155;31515 R003.1156;31472 \
    R003.1157;31515 R003.1158;31591 R003.1159;31626 R003.1160"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05880 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-114977) 33554432, degreeTerms% "05880 1;05882 -\
    1;17950 -1;18554 -2;19353 -1;22496 -1;22608 -2;23180 -1;26017 -2;26213 -2;26772 -2;26904 -2;30\
    323 -2;30365 -2;30775 -2;30826 -2;31406 -1;31472 -2;31515 -1;31540 -1;31591 -2;31626 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05882 R003.1194;17950 R003.1177;18554 R003.1131;18554 R003.1162;19353 R003.1132;22496 R003.117\
    8;22608 R003.1135;22608 R003.1164;23180 R003.1136;26017 R003.1179;26213 R003.1139;26772 R003.1\
    166;26904 R003.1140;30323 R003.1180;30365 R003.1143;30775 R003.1168;30826 R003.1144;26017 R003\
    .1181;26772 R003.1147;26213 R003.1170;26904 R003.1148;30323 R003.1182;30775 R003.1151;30365 R0\
    03.1172;30826 R003.1152;31406 R003.1183;31472 R003.1155;31472 R003.1174;31515 R003.1156;31540 \
    R003.1184;31591 R003.1159;31591 R003.1176;31626 R003.1160"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-114977) 33554432, degreeTerms% "05880 1;05882 -\
    1;17950 -1;18554 -2;19353 -1;22496 -1;22608 -2;23180 -1;26017 -2;26213 -2;26772 -2;26904 -2;30\
    323 -2;30365 -2;30775 -2;30826 -2;31406 -1;31472 -2;31515 -1;31540 -1;31591 -2;31626 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05880 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-191641) 67108864, degreeTerms% "05880 1;05881 \
    -1;21926 -1;22356 -1;24292 -1;24363 -1;26017 -2;26213 -2;26772 -2;26904 -2;30323 -1;30365 -1;3\
    0775 -1;30826 -1;31309 -1;31348 -2;31375 -1;31406 -2;31472 -4;31515 -2;31540 -1;31591 -2;3162\
    6 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05881 R003.1193;21926 R003.1189;22356 R003.1137;24292 R003.1165;24363 R003.1138;26017 R003.117\
    9;26213 R003.1139;26772 R003.1166;26904 R003.1140;26017 R003.1186;26213 R003.1141;26772 R003.1\
    167;26904 R003.1142;30323 R003.1180;30365 R003.1143;30775 R003.1168;30826 R003.1144;31309 R003\
    .1190;31348 R003.1153;31348 R003.1173;31375 R003.1154;31406 R003.1183;31472 R003.1155;31472 R0\
    03.1174;31515 R003.1156;31406 R003.1188;31472 R003.1157;31472 R003.1175;31515 R003.1158;31540 \
    R003.1184;31591 R003.1159;31591 R003.1176;31626 R003.1160"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05880 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-191641) 67108864, degreeTerms% "05880 1;05881 \
    -1;21926 -1;24292 -1;22356 -1;24363 -1;26017 -2;26772 -2;26213 -2;26904 -2;30323 -1;30775 -1;3\
    0365 -1;30826 -1;31309 -1;31348 -2;31375 -1;31406 -2;31472 -4;31515 -2;31540 -1;31591 -2;3162\
    6 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05881 R003.1193;21926 R003.1189;22356 R003.1137;24292 R003.1165;24363 R003.1138;26017 R003.117\
    9;26213 R003.1139;26772 R003.1166;26904 R003.1140;26017 R003.1186;26213 R003.1141;26772 R003.1\
    167;26904 R003.1142;30323 R003.1180;30365 R003.1143;30775 R003.1168;30826 R003.1144;31309 R003\
    .1190;31348 R003.1153;31348 R003.1173;31375 R003.1154;31406 R003.1183;31472 R003.1155;31472 R0\
    03.1174;31515 R003.1156;31406 R003.1188;31472 R003.1157;31472 R003.1175;31515 R003.1158;31540 \
    R003.1184;31591 R003.1159;31591 R003.1176;31626 R003.1160"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00690 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-116941) 4194304, degreeTerms% "00690 1;00692 -\
    1;02290 -1;03285 -1;03353 -2;03652 -2;03715 -1;03766 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00692 P003.1066;02290 P003.1018;03285 P000.0174;03353 P003.1019;03652 P000.0272;03353 P003.102\
    0;03652 P003.1015;03715 P003.1021;03766 P003.1017"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-116941) 4194304, degreeTerms% "00690 1;00692 -\
    1;02290 -1;03285 -1;03353 -2;03652 -2;03715 -1;03766 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00690 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-440067) 67108864, degreeTerms% "00690 1;00691 \
    -1;02398 -1;03353 -2;03652 -1;03514 -1;03715 -2;03766 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00691 P001.0602;02398 P003.1022;03353 P003.1019;03353 P003.1013;03652 P000.0272;03514 P003.102\
    3;03715 P003.1021;03715 P003.1016;03766 P003.1017"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-440067) 67108864, degreeTerms% "00690 1;00691 \
    -1;02398 -1;03353 -2;03652 -1;03514 -1;03715 -2;03766 -1"⟩

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  rowOK14 H w D hD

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

end EN.Certificate.ReplayDegreeRows.Rows06416
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06432


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02283 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-995127) 67108864, degreeTerms% "02283 1;02286 -\
    1;05887 -1;06815 -1;08913 -2;09362 -2;12141 -1;12238 -1;13033 -1;13192 -1;13830 -2;14106 -2;14\
    330 -1;14422 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02286 P003.1018;05887 P003.1040;06815 P003.1025;08913 P003.1041;09362 P003.1027;08913 P003.104\
    2;09362 P003.1029;12141 P003.1043;12238 P003.1031;13033 P003.1058;13192 P003.1033;13830 P003.1\
    045;14106 P003.1035;13830 P003.1046;14106 P003.1037;14330 P003.1047;14422 P003.1039"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02283 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-986537) 67108864, degreeTerms% "02283 1;02290 -\
    1;04645 -1;06815 -1;06859 -2;09362 -2;09405 -1;12238 -1;12474 -1;13192 -1;13236 -2;14106 -2;14\
    173 -1;14422 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02290 P003.1018;04645 P003.1024;06815 P003.1025;06859 P003.1026;09362 P003.1027;06859 P003.102\
    8;09362 P003.1029;09405 P003.1030;12238 P003.1031;12474 P003.1032;13192 P003.1033;13236 P003.1\
    034;14106 P003.1035;13236 P003.1036;14106 P003.1037;14173 P003.1038;14422 P003.1039"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02283 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-502191) 67108864, degreeTerms% "02283 1;02285 -\
    1;05909 -1;08913 -1;06859 -1;09362 -1;08973 -1;12141 -1;09405 -1;12238 -1;13058 -1;13830 -1;13\
    236 -1;14106 -1;13897 -1;14330 -1;14173 -1;14422 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02285 P003.1048;05909 P003.1049;06859 P003.1026;08913 P003.1041;09362 P003.1027;08973 P003.105\
    0;09405 P003.1030;12141 P003.1043;12238 P003.1031;13058 P003.1051;13236 P003.1034;13830 P003.1\
    045;14106 P003.1035;13897 P003.1052;14173 P003.1038;14330 P003.1047;14422 P003.1039"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-502191) 67108864, degreeTerms% "02283 1;02285 -\
    1;05909 -1;08913 -1;06859 -1;09362 -1;08973 -1;12141 -1;09405 -1;12238 -1;13058 -1;13830 -1;13\
    236 -1;14106 -1;13897 -1;14330 -1;14173 -1;14422 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02283 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-992457) 67108864, degreeTerms% "02283 1;02284 -\
    1;11985 -1;13033 -1;12474 -1;13192 -1;13058 -2;13830 -2;13236 -2;14106 -2;13897 -1;14330 -1;14\
    173 -1;14422 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02284 P003.1018;11985 P003.1053;12474 P003.1032;13033 P003.1058;13192 P003.1033;13058 P003.105\
    1;13236 P003.1034;13830 P003.1045;14106 P003.1035;13058 P003.1054;13236 P003.1036;13830 P003.1\
    046;14106 P003.1037;13897 P003.1052;14173 P003.1038;14330 P003.1047;14422 P003.1039"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05884 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-245819) 33554432, degreeTerms% "05884 1;05887 -\
    1;16485 -1;17254 -1;18557 -2;19355 -2;22612 -1;23182 -1;22396 -1;24364 -2;26216 -2;26905 -4;30\
    366 -1;30827 -2;24293 -1;26773 -2;30776 -1;31674 -1;31716 -1;31811 -2;31877 -2;31966 -1;32017 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05887 R003.1209;16485 R003.1210;17254 R003.1211;18557 R003.1212;19355 R003.1213;18557 R003.121\
    4;19355 R003.1215;22612 R003.1216;23182 R003.1217;22396 R003.1218;24364 R003.1219;26216 R003.1\
    220;26905 R003.1221;26216 R003.1222;26905 R003.1223;30366 R003.1224;30827 R003.1225;24293 R003\
    .1226;24364 R003.1227;26773 R003.1228;26905 R003.1229;26773 R003.1230;26905 R003.1231;30776 R0\
    03.1232;30827 R003.1233;31674 R003.1234;31716 R003.1235;31811 R003.1236;31877 R003.1237;31811 \
    R003.1238;31877 R003.1239;31966 R003.1240;32017 R003.1241"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05884 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-245819) 33554432, degreeTerms% "05884 1;05887 -\
    1;16485 -1;17254 -1;18557 -2;19355 -2;22612 -1;23182 -1;24293 -1;24364 -2;26773 -2;26905 -4;30\
    776 -1;30827 -2;22396 -1;26216 -2;30366 -1;31674 -1;31716 -1;31811 -2;31877 -2;31966 -1;32017 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05887 R003.1209;16485 R003.1210;17254 R003.1211;18557 R003.1212;19355 R003.1213;18557 R003.121\
    4;19355 R003.1215;22612 R003.1216;23182 R003.1217;22396 R003.1218;24364 R003.1219;26216 R003.1\
    220;26905 R003.1221;26216 R003.1222;26905 R003.1223;30366 R003.1224;30827 R003.1225;24293 R003\
    .1226;24364 R003.1227;26773 R003.1228;26905 R003.1229;26773 R003.1230;26905 R003.1231;30776 R0\
    03.1232;30827 R003.1233;31674 R003.1234;31716 R003.1235;31811 R003.1236;31877 R003.1237;31811 \
    R003.1238;31877 R003.1239;31966 R003.1240;32017 R003.1241"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05884 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-33847) 67108864, degreeTerms% "05884 1;0588\
    6 -1;18374 -1;18557 -2;19355 -1;22500 -1;22612 -2;23182 -1;26027 -2;26216 -2;26773 -2;2690\
    5 -2;30324 -2;30366 -2;30776 -2;30827 -2;31748 -1;31811 -2;31877 -1;31914 -1;31966 -2;3201\
    7 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05886 R003.1242;18374 R003.1243;18557 R003.1212;18557 R003.1244;19355 R003.1213;22500 R003.124\
    5;22612 R003.1216;22612 R003.1246;23182 R003.1217;26027 R003.1247;26216 R003.1220;26773 R003.1\
    248;26905 R003.1221;30324 R003.1249;30366 R003.1224;30776 R003.1250;30827 R003.1225;26027 R003\
    .1251;26773 R003.1228;26216 R003.1252;26905 R003.1229;30324 R003.1253;30776 R003.1232;30366 R0\
    03.1254;30827 R003.1233;31748 R003.1255;31811 R003.1236;31811 R003.1256;31877 R003.1237;31914 \
    R003.1257;31966 R003.1240;31966 R003.1258;32017 R003.1241"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-33847) 67108864, degreeTerms% "05884 1;0588\
    6 -1;18374 -1;18557 -2;19355 -1;22500 -1;22612 -2;23182 -1;26027 -2;26216 -2;26773 -2;2690\
    5 -2;30324 -2;30366 -2;30776 -2;30827 -2;31748 -1;31811 -2;31877 -1;31914 -1;31966 -2;3201\
    7 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05884 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-228087) 67108864, degreeTerms% "05884 1;05885 -\
    1;21958 -1;22396 -1;24293 -1;24364 -1;26027 -2;26216 -2;26773 -2;26905 -2;30324 -1;30366 -1;30\
    776 -1;30827 -1;31635 -1;31674 -2;31716 -1;31748 -2;31811 -4;31877 -2;31914 -1;31966 -2;32017 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05885 R003.1209;21958 R003.1259;22396 R003.1218;24293 R003.1260;24364 R003.1219;26027 R003.124\
    7;26216 R003.1220;26773 R003.1248;26905 R003.1221;26027 R003.1261;26216 R003.1222;26773 R003.1\
    262;26905 R003.1223;30324 R003.1249;30366 R003.1224;30776 R003.1250;30827 R003.1225;31635 R003\
    .1263;31674 R003.1234;31674 R003.1264;31716 R003.1235;31748 R003.1255;31811 R003.1236;31811 R0\
    03.1256;31877 R003.1237;31748 R003.1265;31811 R003.1238;31811 R003.1266;31877 R003.1239;31914 \
    R003.1257;31966 R003.1240;31966 R003.1258;32017 R003.1241"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05884 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-228087) 67108864, degreeTerms% "05884 1;05885 \
    -1;21958 -1;24293 -1;22396 -1;24364 -1;26027 -2;26773 -2;26216 -2;26905 -2;30324 -1;30776 -1;3\
    0366 -1;30827 -1;31635 -1;31674 -2;31716 -1;31748 -2;31811 -4;31877 -2;31914 -1;31966 -2;3201\
    7 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05885 R003.1209;21958 R003.1259;22396 R003.1218;24293 R003.1260;24364 R003.1219;26027 R003.124\
    7;26216 R003.1220;26773 R003.1248;26905 R003.1221;26027 R003.1261;26216 R003.1222;26773 R003.1\
    262;26905 R003.1223;30324 R003.1249;30366 R003.1224;30776 R003.1250;30827 R003.1225;31635 R003\
    .1263;31674 R003.1234;31674 R003.1264;31716 R003.1235;31748 R003.1255;31811 R003.1236;31811 R0\
    03.1256;31877 R003.1237;31748 R003.1265;31811 R003.1238;31811 R003.1266;31877 R003.1239;31914 \
    R003.1257;31966 R003.1240;31966 R003.1258;32017 R003.1241"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00709 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-517489) 33554432, degreeTerms% "00709 1;00715 \
    -1;02306 -1;03305 -1;03304 -1;03663 -1;03369 -1;03684 -1;03682 -1;03777 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00715 P001.0480;02306 P003.1018;03304 P000.0174;03305 P003.1019;03663 P000.0272;03369 P003.102\
    0;03682 P003.1015;03684 P003.1021;03777 P003.1017"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00709 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1412041) 67108864, degreeTerms% "00709 1;0071\
    1 -1;02343 -1;03305 -1;03406 -1;03663 -1;03461 -1;03684 -1;03742 -1;03777 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00711 P001.0480;02343 P003.1022;03305 P003.1019;03406 P003.1013;03663 P000.0272;03461 P003.102\
    3;03684 P003.1021;03742 P003.1016;03777 P003.1017"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00709 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-4419801) 67108864, degreeTerms% "00709 1;0071\
    2 -1;02337 -1;03304 -1;03406 -1;03663 -1;03451 -1;03682 -1;03742 -1;03777 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00712 P001.0480;02337 P003.1012;03304 P000.0174;03406 P003.1013;03663 P000.0272;03451 P003.101\
    4;03682 P003.1015;03742 P003.1016;03777 P003.1017"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00709 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-2313749) 67108864, degreeTerms% "00709 1;0071\
    0 -1;02413 -1;03369 -1;03461 -1;03684 -1;03451 -1;03682 -1;03742 -1;03777 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00710 P001.0480;02413 P003.1056;03369 P003.1020;03451 P003.1014;03682 P003.1015;03461 P003.102\
    3;03684 P003.1021;03742 P003.1016;03777 P003.1017"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02334 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-21667) 8388608, degreeTerms% "02334 1;0233\
    8 -1;05894 -1;06841 -1;08940 -1;09386 -1;08947 -1;09393 -1;12160 -1;12254 -1;13040 -1;1322\
    4 -1;13878 -1;14154 -1;13885 -1;14161 -1;14365 -1;14457 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02338 P003.1018;05894 P003.1060;06841 P003.1025;08940 P003.1041;09386 P003.1027;08947 P003.104\
    2;09393 P003.1029;12160 P003.1043;12254 P003.1031;13040 P003.1044;13224 P003.1033;13878 P003.1\
    045;14154 P003.1035;13885 P003.1046;14161 P003.1037;14365 P003.1047;14457 P003.1039"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06432
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06448


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02334 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-787083) 67108864, degreeTerms% "02334 1;02343 -\
    1;04662 -1;06841 -1;06886 -1;09386 -1;06907 -1;09393 -1;09428 -1;12254 -1;12490 -1;13224 -1;13\
    270 -1;14154 -1;13284 -1;14161 -1;14204 -1;14457 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02343 P003.1018;04662 P003.1024;06841 P003.1025;06886 P003.1026;09386 P003.1027;06907 P003.102\
    8;09393 P003.1029;09428 P003.1030;12254 P003.1031;12490 P003.1032;13224 P003.1033;13270 P003.1\
    034;14154 P003.1035;13284 P003.1036;14161 P003.1037;14204 P003.1038;14457 P003.1039"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02334 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (63617) 33554432, degreeTerms% "02334 1;02337 -1;\
    05928 -1;08940 -1;06886 -1;09386 -1;08991 -1;12160 -1;09428 -1;12254 -1;13092 -1;13878 -1;1327\
    0 -1;14154 -1;13928 -1;14365 -1;14204 -1;14457 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02337 P003.1018;05928 P003.1049;06886 P003.1026;08940 P003.1041;09386 P003.1027;08991 P003.105\
    0;09428 P003.1030;12160 P003.1043;12254 P003.1031;13092 P003.1061;13270 P003.1034;13878 P003.1\
    045;14154 P003.1035;13928 P003.1052;14204 P003.1038;14365 P003.1047;14457 P003.1039"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02334 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-70923) 16777216, degreeTerms% "02334 1;0233\
    6 -1;05945 -1;08947 -1;06907 -1;09393 -1;08991 -1;12160 -1;09428 -1;12254 -1;13101 -1;1388\
    5 -1;13284 -1;14161 -1;13928 -1;14365 -1;14204 -1;14457 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02336 P003.1018;05945 P003.1059;06907 P003.1028;08947 P003.1042;09393 P003.1029;08991 P003.105\
    0;09428 P003.1030;12160 P003.1043;12254 P003.1031;13101 P003.1054;13284 P003.1036;13885 P003.1\
    046;14161 P003.1037;13928 P003.1052;14204 P003.1038;14365 P003.1047;14457 P003.1039"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02334 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (99753) 33554432, degreeTerms% "02334 1;02335 -1;\
    11998 -1;13040 -1;12490 -1;13224 -1;13092 -1;13878 -1;13270 -1;14154 -1;13101 -1;13885 -1;1328\
    4 -1;14161 -1;13928 -1;14365 -1;14204 -1;14457 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02335 P003.1018;11998 P003.1053;12490 P003.1032;13040 P003.1044;13224 P003.1033;13092 P003.106\
    1;13270 P003.1034;13878 P003.1045;14154 P003.1035;13101 P003.1054;13284 P003.1036;13885 P003.1\
    046;14161 P003.1037;13928 P003.1052;14204 P003.1038;14365 P003.1047;14457 P003.1039"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02298 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1157787) 67108864, degreeTerms% "02298 1;02306 \
    -1;04650 -1;06822 -1;06821 -1;09367 -1;06865 -1;09374 -1;09372 -1;12243 -1;12479 -1;13199 -1;1\
    3198 -1;14112 -1;13242 -1;14119 -1;14117 -1;14428 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02306 P003.1018;04650 P003.1024;06821 P003.1025;06822 P003.1026;09367 P003.1027;06865 P003.102\
    8;09372 P003.1029;09374 P003.1030;12243 P003.1031;12479 P003.1032;13198 P003.1033;13199 P003.1\
    034;14112 P003.1035;13242 P003.1036;14117 P003.1037;14119 P003.1038;14428 P003.1039"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02298 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-892233) 67108864, degreeTerms% "02298 1;02301 -\
    1;05893 -1;06822 -1;08919 -1;09367 -1;08926 -1;09374 -1;12147 -1;12243 -1;13038 -1;13199 -1;13\
    836 -1;14112 -1;13843 -1;14119 -1;14336 -1;14428 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02301 P003.1018;05893 P003.1049;06822 P003.1026;08919 P003.1041;09367 P003.1027;08926 P003.105\
    0;09374 P003.1030;12147 P003.1043;12243 P003.1031;13038 P003.1051;13199 P003.1034;13836 P003.1\
    045;14112 P003.1035;13843 P003.1052;14119 P003.1038;14336 P003.1047;14428 P003.1039"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02298 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2213549) 67108864, degreeTerms% "02298 1;02302 \
    -1;05892 -1;06821 -1;08919 -1;09367 -1;08924 -1;09372 -1;12147 -1;12243 -1;13037 -1;13198 -1;1\
    3836 -1;14112 -1;13841 -1;14117 -1;14336 -1;14428 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02302 P003.1018;05892 P003.1040;06821 P003.1025;08919 P003.1041;09367 P003.1027;08924 P003.104\
    2;09372 P003.1029;12147 P003.1043;12243 P003.1031;13037 P003.1058;13198 P003.1033;13836 P003.1\
    045;14112 P003.1035;13841 P003.1046;14117 P003.1037;14336 P003.1047;14428 P003.1039"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02298 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-307559) 33554432, degreeTerms% "02298 1;02300 -\
    1;05915 -1;06865 -1;08926 -1;09374 -1;08924 -1;09372 -1;12147 -1;12243 -1;13064 -1;13242 -1;13\
    843 -1;14119 -1;13841 -1;14117 -1;14336 -1;14428 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02300 P003.1018;05915 P003.1059;06865 P003.1028;08924 P003.1042;09372 P003.1029;08926 P003.105\
    0;09374 P003.1030;12147 P003.1043;12243 P003.1031;13064 P003.1054;13242 P003.1036;13841 P003.1\
    046;14117 P003.1037;13843 P003.1052;14119 P003.1038;14336 P003.1047;14428 P003.1039"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02298 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-183507) 8388608, degreeTerms% "02298 1;0229\
    9 -1;11991 -1;12479 -1;13038 -1;13199 -1;13037 -1;13198 -1;13836 -1;14112 -1;13064 -1;1324\
    2 -1;13843 -1;14119 -1;13841 -1;14117 -1;14336 -1;14428 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02299 P003.1018;11991 P003.1053;12479 P003.1032;13037 P003.1058;13198 P003.1033;13038 P003.105\
    1;13199 P003.1034;13836 P003.1045;14112 P003.1035;13064 P003.1054;13242 P003.1036;13841 P003.1\
    046;14117 P003.1037;13843 P003.1052;14119 P003.1038;14336 P003.1047;14428 P003.1039"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05888 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (181179) 16777216, degreeTerms% "05888 1;0589\
    4 -1;16486 -1;17255 -1;18558 -1;19356 -1;18559 -1;19357 -1;22613 -1;23183 -1;22397 -1;2436\
    6 -1;26217 -1;26907 -1;26219 -1;26908 -1;30368 -1;30829 -1;24297 -1;24369 -1;26778 -1;2691\
    1 -1;26779 -1;26912 -1;30780 -1;30832 -1;31675 -1;31717 -1;31812 -1;31878 -1;31813 -1;3187\
    9 -1;31967 -1;32018 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05894 R003.1267;16486 R003.1210;17255 R003.1211;18558 R003.1212;19356 R003.1213;18559 R003.121\
    4;19357 R003.1215;22613 R003.1216;23183 R003.1217;22397 R003.1218;24366 R003.1219;26217 R003.1\
    220;26907 R003.1221;26219 R003.1222;26908 R003.1223;30368 R003.1224;30829 R003.1225;24297 R003\
    .1226;24369 R003.1227;26778 R003.1228;26911 R003.1229;26779 R003.1230;26912 R003.1231;30780 R0\
    03.1232;30832 R003.1233;31675 R003.1234;31717 R003.1235;31812 R003.1236;31878 R003.1237;31813 \
    R003.1238;31879 R003.1239;31967 R003.1240;32018 R003.1241"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05888 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-362565) 33554432, degreeTerms% "05888 1;05\
    893 -1;16488 -1;17255 -1;18562 -1;19356 -1;18563 -1;19357 -1;22616 -1;23183 -1;24294 -1;24\
    366 -1;26774 -1;26907 -1;26775 -1;26908 -1;30777 -1;30829 -1;22402 -1;24369 -1;26221 -1;26\
    911 -1;26223 -1;26912 -1;30370 -1;30832 -1;31677 -1;31717 -1;31815 -1;31878 -1;31816 -1;31\
    879 -1;31969 -1;32018 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05893 R003.1267;16488 R003.1268;17255 R003.1211;18562 R003.1244;19356 R003.1213;18563 R003.126\
    9;19357 R003.1215;22616 R003.1246;23183 R003.1217;24294 R003.1260;24366 R003.1219;26774 R003.1\
    248;26907 R003.1221;26775 R003.1262;26908 R003.1223;30777 R003.1250;30829 R003.1225;22402 R003\
    .1270;24369 R003.1227;26221 R003.1252;26911 R003.1229;26223 R003.1271;26912 R003.1231;30370 R0\
    03.1254;30832 R003.1233;31677 R003.1264;31717 R003.1235;31815 R003.1256;31878 R003.1237;31816 \
    R003.1266;31879 R003.1239;31969 R003.1258;32018 R003.1241"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05888 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-493561) 67108864, degreeTerms% "05888 1;05\
    892 -1;18375 -1;18558 -1;18562 -1;19356 -1;22501 -1;22613 -1;22616 -1;23183 -1;26028 -1;26\
    217 -1;26774 -1;26907 -1;30325 -1;30368 -1;30777 -1;30829 -1;26031 -1;26778 -1;26221 -1;26\
    911 -1;30327 -1;30780 -1;30370 -1;30832 -1;31749 -1;31812 -1;31815 -1;31878 -1;31915 -1;31\
    967 -1;31969 -1;32018 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05892 R003.1267;18375 R003.1243;18558 R003.1212;18562 R003.1244;19356 R003.1213;22501 R003.124\
    5;22613 R003.1216;22616 R003.1246;23183 R003.1217;26028 R003.1247;26217 R003.1220;26774 R003.1\
    248;26907 R003.1221;30325 R003.1249;30368 R003.1224;30777 R003.1250;30829 R003.1225;26031 R003\
    .1251;26778 R003.1228;26221 R003.1252;26911 R003.1229;30327 R003.1253;30780 R003.1232;30370 R0\
    03.1254;30832 R003.1233;31749 R003.1255;31812 R003.1236;31815 R003.1256;31878 R003.1237;31915 \
    R003.1257;31967 R003.1240;31969 R003.1258;32018 R003.1241"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05888 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (47139) 8388608, degreeTerms% "05888 1;0589\
    1 -1;18376 -1;18559 -1;18563 -1;19357 -1;22501 -1;22613 -1;22616 -1;23183 -1;26029 -1;2621\
    9 -1;26775 -1;26908 -1;30325 -1;30368 -1;30777 -1;30829 -1;26033 -1;26779 -1;26223 -1;2691\
    2 -1;30327 -1;30780 -1;30370 -1;30832 -1;31750 -1;31813 -1;31816 -1;31879 -1;31915 -1;3196\
    7 -1;31969 -1;32018 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05891 R003.1267;18376 R003.1272;18559 R003.1214;18563 R003.1269;19357 R003.1215;22501 R003.124\
    5;22613 R003.1216;22616 R003.1246;23183 R003.1217;26029 R003.1261;26219 R003.1222;26775 R003.1\
    262;26908 R003.1223;30325 R003.1249;30368 R003.1224;30777 R003.1250;30829 R003.1225;26033 R003\
    .1273;26779 R003.1230;26223 R003.1271;26912 R003.1231;30327 R003.1253;30780 R003.1232;30370 R0\
    03.1254;30832 R003.1233;31750 R003.1265;31813 R003.1238;31816 R003.1266;31879 R003.1239;31915 \
    R003.1257;31967 R003.1240;31969 R003.1258;32018 R003.1241"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05888 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (377797) 67108864, degreeTerms% "05888 1;05890 -\
    1;21959 -1;22397 -1;24294 -1;24366 -1;26028 -1;26217 -1;26774 -1;26907 -1;26029 -1;26219 -1;26\
    775 -1;26908 -1;30325 -1;30368 -1;30777 -1;30829 -1;31636 -1;31675 -1;31677 -1;31717 -1;31749 \
    -1;31812 -1;31815 -1;31878 -1;31750 -1;31813 -1;31816 -1;31879 -1;31915 -1;31967 -1;31969 -1;3\
    2018 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05890 R003.1267;21959 R003.1259;22397 R003.1218;24294 R003.1260;24366 R003.1219;26028 R003.124\
    7;26217 R003.1220;26774 R003.1248;26907 R003.1221;26029 R003.1261;26219 R003.1222;26775 R003.1\
    262;26908 R003.1223;30325 R003.1249;30368 R003.1224;30777 R003.1250;30829 R003.1225;31636 R003\
    .1263;31675 R003.1234;31677 R003.1264;31717 R003.1235;31749 R003.1255;31812 R003.1236;31815 R0\
    03.1256;31878 R003.1237;31750 R003.1265;31813 R003.1238;31816 R003.1266;31879 R003.1239;31915 \
    R003.1257;31967 R003.1240;31969 R003.1258;32018 R003.1241"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05888 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-85905) 16777216, degreeTerms% "05888 1;05889 -\
    1;21963 -1;24297 -1;22402 -1;24369 -1;26031 -1;26778 -1;26221 -1;26911 -1;26033 -1;26779 -1;26\
    223 -1;26912 -1;30327 -1;30780 -1;30370 -1;30832 -1;31636 -1;31675 -1;31677 -1;31717 -1;31749 \
    -1;31812 -1;31815 -1;31878 -1;31750 -1;31813 -1;31816 -1;31879 -1;31915 -1;31967 -1;31969 -1;3\
    2018 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05889 R003.1267;21963 R003.1274;24297 R003.1226;22402 R003.1270;24369 R003.1227;26031 R003.125\
    1;26778 R003.1228;26221 R003.1252;26911 R003.1229;26033 R003.1273;26779 R003.1230;26223 R003.1\
    271;26912 R003.1231;30327 R003.1253;30780 R003.1232;30370 R003.1254;30832 R003.1233;31636 R003\
    .1263;31675 R003.1234;31677 R003.1264;31717 R003.1235;31749 R003.1255;31812 R003.1236;31815 R0\
    03.1256;31878 R003.1237;31750 R003.1265;31813 R003.1238;31816 R003.1266;31879 R003.1239;31915 \
    R003.1257;31967 R003.1240;31969 R003.1258;32018 R003.1241"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02315 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-75871) 16777216, degreeTerms% "02315 1;02322 -\
    1;04656 -1;06834 -1;06879 -2;09380 -2;09416 -1;12248 -1;12453 -1;13205 -1;13249 -2;14126 -2;14\
    179 -1;14434 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02322 P003.1018;04656 P003.1024;06834 P003.1025;06879 P003.1026;09380 P003.1027;06879 P003.102\
    8;09380 P003.1029;09416 P003.1030;12248 P003.1031;12453 P003.1032;13205 P003.1033;13249 P003.1\
    034;14126 P003.1035;13249 P003.1036;14126 P003.1037;14179 P003.1038;14434 P003.1039"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06448
end
end

/- ENReplay.Batches.Degree.B0101 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows06464


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02315 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-321949) 33554432, degreeTerms% "02315 1;02318 -\
    1;05899 -1;06834 -1;08933 -2;09380 -2;12153 -1;12248 -1;13044 -1;13205 -1;13850 -2;14126 -2;14\
    342 -1;14434 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02318 P003.1018;05899 P003.1040;06834 P003.1025;08933 P003.1041;09380 P003.1027;08933 P003.104\
    2;09380 P003.1029;12153 P003.1043;12248 P003.1031;13044 P003.1058;13205 P003.1033;13850 P003.1\
    045;14126 P003.1035;13850 P003.1046;14126 P003.1037;14342 P003.1047;14434 P003.1039"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02315 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1334801) 67108864, degreeTerms% "02315 1;02317 \
    -1;05922 -1;06879 -1;08933 -1;09380 -1;08979 -1;09416 -1;12153 -1;12248 -1;13071 -1;13249 -1;1\
    3850 -1;14126 -1;13903 -1;14179 -1;14342 -1;14434 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02317 P003.1048;05922 P003.1049;06879 P003.1026;08933 P003.1041;09380 P003.1027;08979 P003.105\
    0;09416 P003.1030;12153 P003.1043;12248 P003.1031;13071 P003.1051;13249 P003.1034;13850 P003.1\
    045;14126 P003.1035;13903 P003.1052;14179 P003.1038;14342 P003.1047;14434 P003.1039"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1334801) 67108864, degreeTerms% "02315 1;02317 \
    -1;05922 -1;06879 -1;08933 -1;09380 -1;08979 -1;09416 -1;12153 -1;12248 -1;13071 -1;13249 -1;1\
    3850 -1;14126 -1;13903 -1;14179 -1;14342 -1;14434 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02315 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-592953) 67108864, degreeTerms% "02315 1;02316 -\
    1;11956 -1;12453 -1;13044 -1;13205 -1;13071 -2;13249 -2;13850 -2;14126 -2;13903 -1;14179 -1;14\
    342 -1;14434 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02316 P003.1018;11956 P003.1053;12453 P003.1032;13044 P003.1058;13205 P003.1033;13071 P003.105\
    1;13249 P003.1034;13850 P003.1045;14126 P003.1035;13071 P003.1054;13249 P003.1036;13850 P003.1\
    046;14126 P003.1037;13903 P003.1052;14179 P003.1038;14342 P003.1047;14434 P003.1039"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05895 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-330459) 16777216, degreeTerms% "05895 1;05900 -\
    1;16487 -1;17257 -1;18561 -2;19358 -2;22615 -1;23184 -1;22399 -1;24367 -1;26220 -2;26909 -2;30\
    369 -1;30830 -1;24296 -1;24370 -1;26780 -2;26913 -2;30781 -1;30833 -1;31676 -1;31718 -1;31814 \
    -2;31880 -2;31968 -1;32019 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05900 R003.1267;16487 R003.1210;17257 R003.1211;18561 R003.1212;19358 R003.1213;18561 R003.121\
    4;19358 R003.1215;22615 R003.1216;23184 R003.1217;22399 R003.1218;24367 R003.1219;26220 R003.1\
    220;26909 R003.1221;26220 R003.1222;26909 R003.1223;30369 R003.1224;30830 R003.1225;24296 R003\
    .1226;24370 R003.1227;26780 R003.1228;26913 R003.1229;26780 R003.1230;26913 R003.1231;30781 R0\
    03.1232;30833 R003.1233;31676 R003.1234;31718 R003.1235;31814 R003.1236;31880 R003.1237;31814 \
    R003.1238;31880 R003.1239;31968 R003.1240;32019 R003.1241"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05895 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-465899) 33554432, degreeTerms% "05895 1;05899 -\
    1;16489 -1;17257 -1;18564 -2;19358 -2;22617 -1;23184 -1;24295 -1;24367 -1;26776 -2;26909 -2;30\
    778 -1;30830 -1;22400 -1;24370 -1;26222 -2;26913 -2;30371 -1;30833 -1;31678 -1;31718 -1;31817 \
    -2;31880 -2;31970 -1;32019 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05899 R003.1267;16489 R003.1268;17257 R003.1211;18564 R003.1244;19358 R003.1213;18564 R003.126\
    9;19358 R003.1215;22617 R003.1246;23184 R003.1217;24295 R003.1260;24367 R003.1219;26776 R003.1\
    248;26909 R003.1221;26776 R003.1262;26909 R003.1223;30778 R003.1250;30830 R003.1225;22400 R003\
    .1270;24370 R003.1227;26222 R003.1252;26913 R003.1229;26222 R003.1271;26913 R003.1231;30371 R0\
    03.1254;30833 R003.1233;31678 R003.1264;31718 R003.1235;31817 R003.1256;31880 R003.1237;31817 \
    R003.1266;31880 R003.1239;31970 R003.1258;32019 R003.1241"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05895 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (306623) 33554432, degreeTerms% "05895 1;0589\
    8 -1;18377 -1;18561 -1;18564 -1;19358 -1;22502 -1;22615 -1;22617 -1;23184 -1;26030 -1;2622\
    0 -1;26776 -1;26909 -1;30326 -1;30369 -1;30778 -1;30830 -1;26032 -1;26780 -1;26222 -1;2691\
    3 -1;30328 -1;30781 -1;30371 -1;30833 -1;31751 -1;31814 -1;31817 -1;31880 -1;31916 -1;3196\
    8 -1;31970 -1;32019 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05898 R003.1275;18377 R003.1243;18561 R003.1212;18564 R003.1244;19358 R003.1213;22502 R003.124\
    5;22615 R003.1216;22617 R003.1246;23184 R003.1217;26030 R003.1247;26220 R003.1220;26776 R003.1\
    248;26909 R003.1221;30326 R003.1249;30369 R003.1224;30778 R003.1250;30830 R003.1225;26032 R003\
    .1251;26780 R003.1228;26222 R003.1252;26913 R003.1229;30328 R003.1253;30781 R003.1232;30371 R0\
    03.1254;30833 R003.1233;31751 R003.1255;31814 R003.1236;31817 R003.1256;31880 R003.1237;31916 \
    R003.1257;31968 R003.1240;31970 R003.1258;32019 R003.1241"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (306623) 33554432, degreeTerms% "05895 1;0589\
    8 -1;18377 -1;18561 -1;18564 -1;19358 -1;22502 -1;22615 -1;22617 -1;23184 -1;26030 -1;2622\
    0 -1;26776 -1;26909 -1;30326 -1;30369 -1;30778 -1;30830 -1;26032 -1;26780 -1;26222 -1;2691\
    3 -1;30328 -1;30781 -1;30371 -1;30833 -1;31751 -1;31814 -1;31817 -1;31880 -1;31916 -1;3196\
    8 -1;31970 -1;32019 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05895 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-762271) 67108864, degreeTerms% "05895 1;05897 -\
    1;21960 -1;22399 -1;24295 -1;24367 -1;26030 -2;26220 -2;26776 -2;26909 -2;30326 -1;30369 -1;30\
    778 -1;30830 -1;31637 -1;31676 -1;31678 -1;31718 -1;31751 -2;31814 -2;31817 -2;31880 -2;31916 \
    -1;31968 -1;31970 -1;32019 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05897 R003.1267;21960 R003.1259;22399 R003.1218;24295 R003.1260;24367 R003.1219;26030 R003.124\
    7;26220 R003.1220;26776 R003.1248;26909 R003.1221;26030 R003.1261;26220 R003.1222;26776 R003.1\
    262;26909 R003.1223;30326 R003.1249;30369 R003.1224;30778 R003.1250;30830 R003.1225;31637 R003\
    .1263;31676 R003.1234;31678 R003.1264;31718 R003.1235;31751 R003.1255;31814 R003.1236;31817 R0\
    03.1256;31880 R003.1237;31751 R003.1265;31814 R003.1238;31817 R003.1266;31880 R003.1239;31916 \
    R003.1257;31968 R003.1240;31970 R003.1258;32019 R003.1241"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05895 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (339175) 33554432, degreeTerms% "05895 1;0589\
    6 -1;21961 -1;24296 -1;22400 -1;24370 -1;26032 -2;26780 -2;26222 -2;26913 -2;30328 -1;3078\
    1 -1;30371 -1;30833 -1;31637 -1;31676 -1;31678 -1;31718 -1;31751 -2;31814 -2;31817 -2;3188\
    0 -2;31916 -1;31968 -1;31970 -1;32019 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05896 R003.1267;21961 R003.1274;24296 R003.1226;22400 R003.1270;24370 R003.1227;26032 R003.125\
    1;26780 R003.1228;26222 R003.1252;26913 R003.1229;26032 R003.1273;26780 R003.1230;26222 R003.1\
    271;26913 R003.1231;30328 R003.1253;30781 R003.1232;30371 R003.1254;30833 R003.1233;31637 R003\
    .1263;31676 R003.1234;31678 R003.1264;31718 R003.1235;31751 R003.1255;31814 R003.1236;31817 R0\
    03.1256;31880 R003.1237;31751 R003.1265;31814 R003.1238;31817 R003.1266;31880 R003.1239;31916 \
    R003.1257;31968 R003.1240;31970 R003.1258;32019 R003.1241"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (2, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00721 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (144357) 67108864, degreeTerms% "00721 1;00722 -\
    1;02359 -1;03334 -1;03418 -2;03701 -2;03694 -1;03785 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00722 P001.0602;02359 P003.1065;03418 P003.1019;03418 P003.1013;03694 P000.0272;03334 P003.102\
    3;03701 R000.0002;03701 R003.1276;03785 P003.1017"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (144357) 67108864, degreeTerms% "00721 1;00722 -\
    1;02359 -1;03334 -1;03418 -2;03701 -2;03694 -1;03785 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (2, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00721 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (281373) 33554432, degreeTerms% "00721 1;00725 -\
    1;02351 -1;03418 -2;03701 -1;03329 -1;03694 -2;03785 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00725 P003.1066;02351 P003.1018;03329 P000.0174;03418 P003.1019;03694 P000.0272;03418 P003.102\
    0;03694 P003.1015;03701 R000.0002;03785 P003.1017"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (281373) 33554432, degreeTerms% "00721 1;00725 -\
    1;02351 -1;03418 -2;03701 -1;03329 -1;03694 -2;03785 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02352 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-398949) 33554432, degreeTerms% "02352 1;02355 \
    -1;05904 -1;06853 -1;08961 -2;09400 -2;12172 -1;12260 -1;13054 -1;13230 -1;13892 -2;14168 -2;1\
    4371 -1;14463 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02355 P003.1018;05904 P003.1040;06853 P003.1025;08961 P003.1041;09400 P003.1027;08961 P003.104\
    2;09400 P003.1029;12172 P003.1043;12260 P003.1031;13054 P003.1058;13230 P003.1033;13892 P003.1\
    045;14168 P003.1035;13892 P003.1046;14168 P003.1037;14371 P003.1047;14463 P003.1039"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02352 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1157293) 67108864, degreeTerms% "02352 1;0\
    2359 -1;04667 -1;06853 -1;06893 -2;09400 -2;09422 -1;12260 -1;12495 -1;13230 -1;13277 -2;1\
    4168 -2;14198 -1;14463 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02359 P003.1018;04667 P003.1024;06853 P003.1025;06893 P003.1026;09400 P003.1027;06893 P003.102\
    8;09400 P003.1029;09422 P003.1030;12260 P003.1031;12495 P003.1032;13230 P003.1033;13277 P003.1\
    034;14168 P003.1035;13277 P003.1036;14168 P003.1037;14198 P003.1038;14463 P003.1039"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06464
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06480


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02352 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-890937) 67108864, degreeTerms% "02352 1;02354 -\
    1;05932 -1;08961 -1;06893 -1;09400 -1;08985 -1;12172 -1;09422 -1;12260 -1;13096 -1;13892 -1;13\
    277 -1;14168 -1;13922 -1;14371 -1;14198 -1;14463 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02354 P003.1048;05932 R001.0375;06893 P003.1026;08961 P003.1041;09400 P003.1027;08985 P003.105\
    0;09422 P003.1030;12172 P003.1043;12260 P003.1031;13096 P003.1067;13277 P003.1034;13892 P003.1\
    045;14168 P003.1035;13922 P003.1052;14198 P003.1038;14371 P003.1047;14463 P003.1039"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-890937) 67108864, degreeTerms% "02352 1;02354 -\
    1;05932 -1;08961 -1;06893 -1;09400 -1;08985 -1;12172 -1;09422 -1;12260 -1;13096 -1;13892 -1;13\
    277 -1;14168 -1;13922 -1;14371 -1;14198 -1;14463 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02352 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-531081) 67108864, degreeTerms% "02352 1;02353 -\
    1;12004 -1;13054 -1;12495 -1;13230 -1;13096 -2;13892 -2;13277 -2;14168 -2;13922 -1;14371 -1;14\
    198 -1;14463 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02353 P003.1018;12004 P003.1053;12495 P003.1032;13054 P003.1058;13230 P003.1033;13096 P003.106\
    7;13277 P003.1034;13892 P003.1045;14168 P003.1035;13096 P003.1068;13277 P003.1036;13892 P003.1\
    046;14168 P003.1037;13922 P003.1052;14198 P003.1038;14371 P003.1047;14463 P003.1039"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05901 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-55345) 33554432, degreeTerms% "05901 1;0590\
    4 -1;16490 -1;17258 -1;18565 -2;19359 -2;22618 -1;23185 -1;22403 -1;24372 -2;26225 -2;2691\
    6 -4;30374 -1;30836 -2;24299 -1;26783 -2;30784 -1;31679 -1;31719 -1;31818 -2;31881 -2;3197\
    1 -1;32020 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05904 R003.1209;16490 R003.1210;17258 R003.1211;18565 R003.1212;19359 R003.1213;18565 R003.121\
    4;19359 R003.1215;22618 R003.1216;23185 R003.1217;22403 R003.1218;24372 R003.1219;26225 R003.1\
    220;26916 R003.1221;26225 R003.1222;26916 R003.1223;30374 R003.1224;30836 R003.1225;24299 R003\
    .1226;24372 R003.1227;26783 R003.1228;26916 R003.1229;26783 R003.1230;26916 R003.1231;30784 R0\
    03.1232;30836 R003.1233;31679 R003.1234;31719 R003.1235;31818 R003.1236;31881 R003.1237;31818 \
    R003.1238;31881 R003.1239;31971 R003.1240;32020 R003.1241"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05901 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-55345) 33554432, degreeTerms% "05901 1;0590\
    4 -1;16490 -1;17258 -1;18565 -2;19359 -2;22618 -1;23185 -1;24299 -1;24372 -2;26783 -2;2691\
    6 -4;30784 -1;30836 -2;22403 -1;26225 -2;30374 -1;31679 -1;31719 -1;31818 -2;31881 -2;3197\
    1 -1;32020 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05904 R003.1209;16490 R003.1210;17258 R003.1211;18565 R003.1212;19359 R003.1213;18565 R003.121\
    4;19359 R003.1215;22618 R003.1216;23185 R003.1217;22403 R003.1218;24372 R003.1219;26225 R003.1\
    220;26916 R003.1221;26225 R003.1222;26916 R003.1223;30374 R003.1224;30836 R003.1225;24299 R003\
    .1226;24372 R003.1227;26783 R003.1228;26916 R003.1229;26783 R003.1230;26916 R003.1231;30784 R0\
    03.1232;30836 R003.1233;31679 R003.1234;31719 R003.1235;31818 R003.1236;31881 R003.1237;31818 \
    R003.1238;31881 R003.1239;31971 R003.1240;32020 R003.1241"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05901 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1137) 2097152, degreeTerms% "05901 1;05903 -1;1\
    8378 -1;18565 -2;19359 -1;22503 -1;22618 -2;23185 -1;26035 -2;26225 -2;26783 -2;26916 -2;3033\
    1 -2;30374 -2;30784 -2;30836 -2;31752 -1;31818 -2;31881 -1;31917 -1;31971 -2;32020 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05903 R003.1242;18378 R003.1243;18565 R003.1212;18565 R003.1244;19359 R003.1213;22503 R003.124\
    5;22618 R003.1216;22618 R003.1246;23185 R003.1217;26035 R003.1247;26225 R003.1220;26783 R003.1\
    248;26916 R003.1221;30331 R003.1249;30374 R003.1224;30784 R003.1250;30836 R003.1225;26035 R003\
    .1251;26783 R003.1228;26225 R003.1252;26916 R003.1229;30331 R003.1253;30784 R003.1232;30374 R0\
    03.1254;30836 R003.1233;31752 R003.1255;31818 R003.1236;31818 R003.1256;31881 R003.1237;31917 \
    R003.1257;31971 R003.1240;31971 R003.1258;32020 R003.1241"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1137) 2097152, degreeTerms% "05901 1;05903 -1;1\
    8378 -1;18565 -2;19359 -1;22503 -1;22618 -2;23185 -1;26035 -2;26225 -2;26783 -2;26916 -2;3033\
    1 -2;30374 -2;30784 -2;30836 -2;31752 -1;31818 -2;31881 -1;31917 -1;31971 -2;32020 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05901 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (102359) 16777216, degreeTerms% "05901 1;0590\
    2 -1;21964 -1;22403 -1;24299 -1;24372 -1;26035 -2;26225 -2;26783 -2;26916 -2;30331 -1;3037\
    4 -1;30784 -1;30836 -1;31638 -1;31679 -2;31719 -1;31752 -2;31818 -4;31881 -2;31917 -1;3197\
    1 -2;32020 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05902 R003.1209;21964 R003.1259;22403 R003.1218;24299 R003.1260;24372 R003.1219;26035 R003.124\
    7;26225 R003.1220;26783 R003.1248;26916 R003.1221;26035 R003.1261;26225 R003.1222;26783 R003.1\
    262;26916 R003.1223;30331 R003.1249;30374 R003.1224;30784 R003.1250;30836 R003.1225;31638 R003\
    .1263;31679 R003.1234;31679 R003.1264;31719 R003.1235;31752 R003.1255;31818 R003.1236;31818 R0\
    03.1256;31881 R003.1237;31752 R003.1265;31818 R003.1238;31818 R003.1266;31881 R003.1239;31917 \
    R003.1257;31971 R003.1240;31971 R003.1258;32020 R003.1241"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05901 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (102359) 16777216, degreeTerms% "05901 1;0590\
    2 -1;21964 -1;24299 -1;22403 -1;24372 -1;26035 -2;26783 -2;26225 -2;26916 -2;30331 -1;3078\
    4 -1;30374 -1;30836 -1;31638 -1;31679 -2;31719 -1;31752 -2;31818 -4;31881 -2;31917 -1;3197\
    1 -2;32020 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05902 R003.1209;21964 R003.1259;22403 R003.1218;24299 R003.1260;24372 R003.1219;26035 R003.124\
    7;26225 R003.1220;26783 R003.1248;26916 R003.1221;26035 R003.1261;26225 R003.1222;26783 R003.1\
    262;26916 R003.1223;30331 R003.1249;30374 R003.1224;30784 R003.1250;30836 R003.1225;31638 R003\
    .1263;31679 R003.1234;31679 R003.1264;31719 R003.1235;31752 R003.1255;31818 R003.1236;31818 R0\
    03.1256;31881 R003.1237;31752 R003.1265;31818 R003.1238;31818 R003.1266;31881 R003.1239;31917 \
    R003.1257;31971 R003.1240;31971 R003.1258;32020 R003.1241"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00684 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-401101) 67108864, degreeTerms% "00684 1;00688 -\
    1;02289 -1;03354 -1;03283 -1;03650 -1;03352 -1;03716 -1;03649 -1;03764 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00688 P001.0480;02289 P003.1012;03283 P000.0174;03352 P003.1013;03649 P000.0281;03354 P003.101\
    4;03650 P003.1015;03716 P003.1016;03764 P003.1070"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00684 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-582627) 67108864, degreeTerms% "00684 1;00685 \
    -1;02402 -1;03354 -1;03348 -1;03650 -1;03517 -1;03716 -1;03710 -1;03764 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00685 P001.0480;02402 P003.1056;03348 P003.1020;03354 P003.1014;03650 P003.1015;03517 P003.102\
    3;03710 P003.1021;03716 P003.1016;03764 P003.1070"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00684 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-11205) 2097152, degreeTerms% "00684 1;0069\
    1 -1;02285 -1;03283 -1;03348 -1;03650 -1;03343 -1;03649 -1;03710 -1;03764 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00691 P001.0480;02285 P003.1018;03283 P000.0174;03343 P003.1019;03649 P000.0281;03348 P003.102\
    0;03650 P003.1015;03710 P003.1021;03764 P003.1070"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00684 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-424091) 33554432, degreeTerms% "00684 1;00686 \
    -1;02396 -1;03352 -1;03517 -1;03716 -1;03343 -1;03649 -1;03710 -1;03764 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00686 P001.0480;02396 P003.1022;03343 P003.1019;03352 P003.1013;03649 P000.0281;03517 P003.102\
    3;03710 P003.1021;03716 P003.1016;03764 P003.1070"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02394 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-298031) 67108864, degreeTerms% "02394 1;02397 \
    -1;05911 -1;06971 -1;09032 -1;09459 -1;09053 -1;09473 -1;12202 -1;12274 -1;13061 -1;13367 -1;1\
    4028 -1;14304 -1;14042 -1;14318 -1;14392 -1;14484 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02397 P003.1018;05911 P003.1072;06971 P003.1026;09032 P003.1041;09459 P003.1027;09053 P003.105\
    0;09473 P003.1030;12202 P003.1043;12274 P003.1031;13061 P003.1061;13367 P003.1034;14028 P003.1\
    045;14304 P003.1035;14042 P003.1052;14318 P003.1038;14392 P003.1047;14484 P003.1039"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02394 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-331809) 67108864, degreeTerms% "02394 1;02402 \
    -1;04687 -1;06971 -1;06970 -1;09459 -1;07008 -1;09473 -1;09471 -1;12274 -1;12509 -1;13367 -1;1\
    3366 -1;14304 -1;13385 -1;14318 -1;14316 -1;14484 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02402 P003.1018;04687 P003.1024;06970 P003.1025;06971 P003.1026;09459 P003.1027;07008 P003.102\
    8;09471 P003.1029;09473 P003.1030;12274 P003.1031;12509 P003.1032;13366 P003.1033;13367 P003.1\
    034;14304 P003.1035;13385 P003.1036;14316 P003.1037;14318 P003.1038;14484 P003.1039"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02394 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (4401) 67108864, degreeTerms% "02394 1;02398 -1;\
    05909 -1;09032 -1;06970 -1;09459 -1;09051 -1;12202 -1;09471 -1;12274 -1;13058 -1;14028 -1;1336\
    6 -1;14304 -1;14040 -1;14392 -1;14316 -1;14484 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02398 P003.1018;05909 P003.1060;06970 P003.1025;09032 P003.1041;09459 P003.1027;09051 P003.104\
    2;09471 P003.1029;12202 P003.1043;12274 P003.1031;13058 P003.1044;13366 P003.1033;14028 P003.1\
    045;14304 P003.1035;14040 P003.1046;14316 P003.1037;14392 P003.1047;14484 P003.1039"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06480
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06496


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02394 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-174583) 16777216, degreeTerms% "02394 1;02396 -\
    1;05966 -1;09053 -1;07008 -1;09473 -1;09051 -1;12202 -1;09471 -1;12274 -1;13137 -1;14042 -1;13\
    385 -1;14318 -1;14040 -1;14392 -1;14316 -1;14484 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02396 P003.1018;05966 P003.1059;07008 P003.1028;09051 P003.1042;09471 P003.1029;09053 P003.105\
    0;09473 P003.1030;12202 P003.1043;12274 P003.1031;13137 P003.1071;13385 P003.1036;14040 P003.1\
    046;14316 P003.1037;14042 P003.1052;14318 P003.1038;14392 P003.1047;14484 P003.1039"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02394 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-277499) 67108864, degreeTerms% "02394 1;02395 -\
    1;12010 -1;13061 -1;12509 -1;13367 -1;13058 -1;14028 -1;13366 -1;14304 -1;13137 -1;14042 -1;13\
    385 -1;14318 -1;14040 -1;14392 -1;14316 -1;14484 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02395 P003.1018;12010 P003.1053;12509 P003.1032;13058 P003.1044;13366 P003.1033;13061 P003.106\
    1;13367 P003.1034;14028 P003.1045;14304 P003.1035;13137 P003.1071;13385 P003.1036;14040 P003.1\
    046;14316 P003.1037;14042 P003.1052;14318 P003.1038;14392 P003.1047;14484 P003.1039"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02279 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-185453) 16777216, degreeTerms% "02279 1;02289 -\
    1;04644 -1;06860 -1;06814 -1;09361 -1;06858 -1;09406 -1;09360 -1;12237 -1;12473 -1;13237 -1;13\
    191 -1;14105 -1;13235 -1;14174 -1;14104 -1;14421 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02289 P003.1018;04644 P003.1024;06814 P003.1025;06858 P003.1026;09360 R003.1277;06860 P003.102\
    8;09361 P003.1029;09406 P003.1030;12237 R003.1278;12473 P003.1032;13191 P003.1033;13235 P003.1\
    034;14104 P003.1035;13237 P003.1036;14105 P003.1037;14174 P003.1038;14421 P003.1039"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02279 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (95657) 16777216, degreeTerms% "02279 1;02281 -1;\
    05910 -1;06860 -1;08912 -1;09361 -1;08974 -1;09406 -1;12140 -1;12237 -1;13059 -1;13237 -1;1382\
    9 -1;14105 -1;13898 -1;14174 -1;14329 -1;14421 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02281 P003.1018;05910 P003.1059;06860 P003.1028;08912 P003.1042;09361 P003.1029;08974 P003.105\
    0;09406 P003.1030;12140 P003.1043;12237 R003.1278;13059 P003.1054;13237 P003.1036;13829 P003.1\
    046;14105 P003.1037;13898 P003.1052;14174 P003.1038;14329 P003.1047;14421 P003.1039"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02279 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (10091) 16777216, degreeTerms% "02279 1;02285 -1;\
    05886 -1;06814 -1;08912 -1;09361 -1;08911 -1;09360 -1;12140 -1;12237 -1;13032 -1;13191 -1;1382\
    9 -1;14105 -1;13828 -1;14104 -1;14329 -1;14421 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02285 P003.1018;05886 P003.1040;06814 P003.1025;08911 P003.1041;09360 R003.1277;08912 P003.104\
    2;09361 P003.1029;12140 P003.1043;12237 R003.1278;13032 P003.1044;13191 P003.1033;13828 P003.1\
    045;14104 P003.1035;13829 P003.1046;14105 P003.1037;14329 P003.1047;14421 P003.1039"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02279 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-961119) 33554432, degreeTerms% "02279 1;02282 -\
    1;05908 -1;06858 -1;08974 -1;09406 -1;08911 -1;09360 -1;12140 -1;12237 -1;13057 -1;13235 -1;13\
    898 -1;14174 -1;13828 -1;14104 -1;14329 -1;14421 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02282 P003.1018;05908 P003.1049;06858 P003.1026;08911 P003.1041;09360 R003.1277;08974 P003.105\
    0;09406 P003.1030;12140 P003.1043;12237 R003.1278;13057 P003.1051;13235 P003.1034;13828 P003.1\
    045;14104 P003.1035;13898 P003.1052;14174 P003.1038;14329 P003.1047;14421 P003.1039"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02279 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (150611) 67108864, degreeTerms% "02279 1;0228\
    0 -1;11984 -1;12473 -1;13059 -1;13237 -1;13032 -1;13191 -1;13829 -1;14105 -1;13057 -1;1323\
    5 -1;13898 -1;14174 -1;13828 -1;14104 -1;14329 -1;14421 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02280 P003.1018;11984 P003.1053;12473 P003.1032;13032 P003.1044;13191 P003.1033;13057 P003.105\
    1;13235 P003.1034;13828 P003.1045;14104 P003.1035;13059 P003.1054;13237 P003.1036;13829 P003.1\
    046;14105 P003.1037;13898 P003.1052;14174 P003.1038;14329 P003.1047;14421 P003.1039"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05905 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (8653) 67108864, degreeTerms% "05905 1;05911 \
    -1;16491 -1;17259 -1;18567 -1;19360 -1;18576 -1;19367 -1;22620 -1;23186 -1;22404 -1;24381 \
    -1;26227 -1;26928 -1;26246 -1;26938 -1;30375 -1;30837 -1;24318 -1;24401 -1;26818 -1;26962 \
    -1;26824 -1;26968 -1;30809 -1;30854 -1;31680 -1;31720 -1;31819 -1;31882 -1;31826 -1;31889 \
    -1;31972 -1;32021 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05911 R003.1267;16491 R003.1210;17259 R003.1211;18567 R003.1212;19360 R003.1213;18576 R003.121\
    4;19367 R003.1215;22620 R003.1216;23186 R003.1217;22404 R003.1218;24381 R003.1219;26227 R003.1\
    220;26928 R003.1221;26246 R003.1222;26938 R003.1223;30375 R003.1224;30837 R003.1225;24318 R003\
    .1226;24401 R003.1227;26818 R003.1228;26962 R003.1229;26824 R003.1230;26968 R003.1231;30809 R0\
    03.1232;30854 R003.1233;31680 R003.1234;31720 R003.1235;31819 R003.1236;31882 R003.1237;31826 \
    R003.1238;31889 R003.1239;31972 R003.1240;32021 R003.1241"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05905 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (26597) 4194304, degreeTerms% "05905 1;05910 \
    -1;16503 -1;17259 -1;18597 -1;19360 -1;18602 -1;19367 -1;22641 -1;23186 -1;24300 -1;24381 \
    -1;26784 -1;26928 -1;26794 -1;26938 -1;30785 -1;30837 -1;22431 -1;24401 -1;26261 -1;26962 \
    -1;26272 -1;26968 -1;30386 -1;30854 -1;31691 -1;31720 -1;31837 -1;31882 -1;31841 -1;31889 \
    -1;31983 -1;32021 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05910 R003.1267;16503 R003.1268;17259 R003.1211;18597 R003.1244;19360 R003.1213;18602 R003.126\
    9;19367 R003.1215;22641 R003.1246;23186 R003.1217;24300 R003.1260;24381 R003.1219;26784 R003.1\
    248;26928 R003.1221;26794 R003.1262;26938 R003.1223;30785 R003.1250;30837 R003.1225;22431 R003\
    .1270;24401 R003.1227;26261 R003.1252;26962 R003.1229;26272 R003.1271;26968 R003.1231;30386 R0\
    03.1254;30854 R003.1233;31691 R003.1264;31720 R003.1235;31837 R003.1256;31882 R003.1237;31841 \
    R003.1266;31889 R003.1239;31983 R003.1258;32021 R003.1241"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05905 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (274625) 67108864, degreeTerms% "05905 1;0590\
    9 -1;18374 -1;18567 -1;18597 -1;19360 -1;22505 -1;22620 -1;22641 -1;23186 -1;26027 -1;2622\
    7 -1;26784 -1;26928 -1;30332 -1;30375 -1;30785 -1;30837 -1;26048 -1;26818 -1;26261 -1;2696\
    2 -1;30348 -1;30809 -1;30386 -1;30854 -1;31753 -1;31819 -1;31837 -1;31882 -1;31918 -1;3197\
    2 -1;31983 -1;32021 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05909 R003.1267;18374 R003.1279;18567 R003.1212;18597 R003.1244;19360 R003.1213;22505 R003.124\
    5;22620 R003.1216;22641 R003.1246;23186 R003.1217;26027 R004.1280;26227 R003.1220;26784 R003.1\
    248;26928 R003.1221;30332 R003.1249;30375 R003.1224;30785 R003.1250;30837 R003.1225;26048 R003\
    .1251;26818 R003.1228;26261 R003.1252;26962 R003.1229;30348 R003.1253;30809 R003.1232;30386 R0\
    03.1254;30854 R003.1233;31753 R003.1255;31819 R003.1236;31837 R003.1256;31882 R003.1237;31918 \
    R003.1257;31972 R003.1240;31983 R003.1258;32021 R003.1241"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05905 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-124359) 33554432, degreeTerms% "05905 1;05\
    908 -1;18380 -1;18576 -1;18602 -1;19367 -1;22505 -1;22620 -1;22641 -1;23186 -1;26037 -1;26\
    246 -1;26794 -1;26938 -1;30332 -1;30375 -1;30785 -1;30837 -1;26057 -1;26824 -1;26272 -1;26\
    968 -1;30348 -1;30809 -1;30386 -1;30854 -1;31760 -1;31826 -1;31841 -1;31889 -1;31918 -1;31\
    972 -1;31983 -1;32021 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05908 R003.1267;18380 R003.1272;18576 R003.1214;18602 R003.1269;19367 R003.1215;22505 R003.124\
    5;22620 R003.1216;22641 R003.1246;23186 R003.1217;26037 R003.1261;26246 R003.1222;26794 R003.1\
    262;26938 R003.1223;30332 R003.1249;30375 R003.1224;30785 R003.1250;30837 R003.1225;26057 R003\
    .1273;26824 R003.1230;26272 R003.1271;26968 R003.1231;30348 R003.1253;30809 R003.1232;30386 R0\
    03.1254;30854 R003.1233;31760 R003.1265;31826 R003.1238;31841 R003.1266;31889 R003.1239;31918 \
    R003.1257;31972 R003.1240;31983 R003.1258;32021 R003.1241"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05905 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-43951) 67108864, degreeTerms% "05905 1;05907 -\
    1;21965 -1;22404 -1;24300 -1;24381 -1;26027 -1;26227 -1;26784 -1;26928 -1;26037 -1;26246 -1;26\
    794 -1;26938 -1;30332 -1;30375 -1;30785 -1;30837 -1;31639 -1;31680 -1;31691 -1;31720 -1;31753 \
    -1;31819 -1;31837 -1;31882 -1;31760 -1;31826 -1;31841 -1;31889 -1;31918 -1;31972 -1;31983 -1;3\
    2021 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05907 R003.1267;21965 R003.1259;22404 R003.1218;24300 R003.1260;24381 R003.1219;26027 R004.128\
    0;26227 R003.1220;26784 R003.1248;26928 R003.1221;26037 R003.1261;26246 R003.1222;26794 R003.1\
    262;26938 R003.1223;30332 R003.1249;30375 R003.1224;30785 R003.1250;30837 R003.1225;31639 R003\
    .1263;31680 R003.1234;31691 R003.1264;31720 R003.1235;31753 R003.1255;31819 R003.1236;31837 R0\
    03.1256;31882 R003.1237;31760 R003.1265;31826 R003.1238;31841 R003.1266;31889 R003.1239;31918 \
    R003.1257;31972 R003.1240;31983 R003.1258;32021 R003.1241"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05905 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-417579) 33554432, degreeTerms% "05905 1;05\
    906 -1;21985 -1;24318 -1;22431 -1;24401 -1;26048 -1;26818 -1;26261 -1;26962 -1;26057 -1;26\
    824 -1;26272 -1;26968 -1;30348 -1;30809 -1;30386 -1;30854 -1;31639 -1;31680 -1;31691 -1;31\
    720 -1;31753 -1;31819 -1;31837 -1;31882 -1;31760 -1;31826 -1;31841 -1;31889 -1;31918 -1;31\
    972 -1;31983 -1;32021 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05906 R003.1267;21985 R003.1274;24318 R003.1226;22431 R003.1270;24401 R003.1227;26048 R003.125\
    1;26818 R003.1228;26261 R003.1252;26962 R003.1229;26057 R003.1273;26824 R003.1230;26272 R003.1\
    271;26968 R003.1231;30348 R003.1253;30809 R003.1232;30386 R003.1254;30854 R003.1233;31639 R003\
    .1263;31680 R003.1234;31691 R003.1264;31720 R003.1235;31753 R003.1255;31819 R003.1236;31837 R0\
    03.1256;31882 R003.1237;31760 R003.1265;31826 R003.1238;31841 R003.1266;31889 R003.1239;31918 \
    R003.1257;31972 R003.1240;31983 R003.1258;32021 R003.1241"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00707 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-25223) 67108864, degreeTerms% "00707 1;00714 -\
    1;02305 -1;03370 -1;03303 -2;03683 -2;03662 -1;03776 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00714 P001.0480;02305 P003.1018;03303 P000.0174;03303 P003.1019;03662 P000.0281;03370 P003.102\
    0;03683 P003.1015;03683 P003.1021;03776 P003.1070"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00707 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-518947) 33554432, degreeTerms% "00707 1;00708 \
    -1;02418 -1;03370 -1;03456 -2;03683 -2;03738 -1;03776 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00708 P001.0480;02418 P003.1056;03370 P003.1020;03456 P003.1014;03683 P003.1015;03456 P003.102\
    3;03683 P003.1021;03738 P003.1016;03776 P003.1070"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00707 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1868219) 67108864, degreeTerms% "00707 1;0071\
    0 -1;02336 -1;03303 -1;03456 -1;03683 -1;03401 -1;03662 -1;03738 -1;03776 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00710 P003.1055;02336 P003.1012;03303 P000.0174;03401 P003.1013;03662 P000.0281;03456 P003.101\
    4;03683 P003.1015;03738 P003.1016;03776 P003.1070"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06496
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06512


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00707 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1868219) 67108864, degreeTerms% "00707 1;00710 \
    -1;02336 -1;03303 -1;03456 -1;03683 -1;03401 -1;03662 -1;03738 -1;03776 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00710 P003.1055;02336 P003.1012;03303 P000.0174;03401 P003.1013;03662 P000.0281;03456 P003.101\
    4;03683 P003.1015;03738 P003.1016;03776 P003.1070"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02411 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-404519) 33554432, degreeTerms% "02411 1;02414 -\
    1;05917 -1;06977 -1;09039 -2;09466 -2;12208 -1;12280 -1;13067 -1;13373 -1;14035 -2;14311 -2;14\
    397 -1;14489 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02414 P003.1018;05917 P003.1060;06977 P003.1025;09039 P003.1041;09466 P003.1027;09039 P003.104\
    2;09466 P003.1029;12208 P003.1043;12280 P003.1031;13067 P003.1044;13373 P003.1033;14035 P003.1\
    045;14311 P003.1035;14035 P003.1046;14311 P003.1037;14397 P003.1047;14489 P003.1039"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02411 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-868027) 67108864, degreeTerms% "02411 1;02418 -\
    1;04692 -1;06977 -1;06990 -2;09466 -2;09484 -1;12280 -1;12514 -1;13373 -1;13379 -2;14311 -2;14\
    323 -1;14489 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02418 P003.1018;04692 P003.1024;06977 P003.1025;06990 P003.1026;09466 P003.1027;06990 P003.102\
    8;09466 P003.1029;09484 P003.1030;12280 P003.1031;12514 P003.1032;13373 P003.1033;13379 P003.1\
    034;14311 P003.1035;13379 P003.1036;14311 P003.1037;14323 P003.1038;14489 P003.1039"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02411 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-531913) 67108864, degreeTerms% "02411 1;02413 -\
    1;05945 -1;09039 -1;06990 -1;09466 -1;09065 -1;12208 -1;09484 -1;12280 -1;13101 -1;14035 -1;13\
    379 -1;14311 -1;14047 -1;14397 -1;14323 -1;14489 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02413 P003.1048;05945 P003.1072;06990 P003.1026;09039 P003.1041;09466 P003.1027;09065 P003.105\
    0;09484 P003.1030;12208 P003.1043;12280 P003.1031;13101 P003.1061;13379 P003.1034;14035 P003.1\
    045;14311 P003.1035;14047 P003.1052;14323 P003.1038;14397 P003.1047;14489 P003.1039"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-531913) 67108864, degreeTerms% "02411 1;02413 -\
    1;05945 -1;09039 -1;06990 -1;09466 -1;09065 -1;12208 -1;09484 -1;12280 -1;13101 -1;14035 -1;13\
    379 -1;14311 -1;14047 -1;14397 -1;14323 -1;14489 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02411 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1731909) 67108864, degreeTerms% "02411 1;02412 \
    -1;12016 -1;13067 -1;12514 -1;13373 -1;13101 -2;14035 -2;13379 -2;14311 -2;14047 -1;14397 -1;1\
    4323 -1;14489 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02412 P003.1018;12016 P003.1053;12514 P003.1032;13067 P003.1044;13373 P003.1033;13101 P003.106\
    1;13379 P003.1034;14035 P003.1045;14311 P003.1035;13101 P003.1071;13379 P003.1036;14035 P003.1\
    046;14311 P003.1037;14047 P003.1052;14323 P003.1038;14397 P003.1047;14489 P003.1039"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02295 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1147361) 67108864, degreeTerms% "02295 1;02305 \
    -1;04649 -1;06866 -1;06820 -2;09373 -2;09366 -1;12242 -1;12478 -1;13243 -1;13197 -2;14118 -2;1\
    4111 -1;14427 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02305 P003.1018;04649 P003.1024;06820 P003.1025;06820 P003.1026;09366 R003.1277;06866 P003.102\
    8;09373 P003.1029;09373 P003.1030;12242 R003.1278;12478 P003.1032;13197 P003.1033;13197 P003.1\
    034;14111 P003.1035;13243 P003.1036;14118 P003.1037;14118 P003.1038;14427 P003.1039"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02295 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-268879) 67108864, degreeTerms% "02295 1;02297 -\
    1;05916 -1;06866 -1;08925 -2;09373 -2;12146 -1;12242 -1;13065 -1;13243 -1;13842 -2;14118 -2;14\
    335 -1;14427 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02297 P003.1018;05916 P003.1059;06866 P003.1028;08925 P003.1042;09373 P003.1029;08925 P003.105\
    0;09373 P003.1030;12146 P003.1043;12242 R003.1278;13065 P003.1054;13243 P003.1036;13842 P003.1\
    046;14118 P003.1037;13842 P003.1052;14118 P003.1038;14335 P003.1047;14427 P003.1039"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02295 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-54969) 16777216, degreeTerms% "02295 1;0230\
    0 -1;05891 -1;06820 -1;08925 -1;09373 -1;08918 -1;09366 -1;12146 -1;12242 -1;13036 -1;1319\
    7 -1;13842 -1;14118 -1;13835 -1;14111 -1;14335 -1;14427 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02300 P003.1057;05891 P003.1040;06820 P003.1025;08918 P003.1041;09366 R003.1277;08925 P003.104\
    2;09373 P003.1029;12146 P003.1043;12242 R003.1278;13036 P003.1058;13197 P003.1033;13835 P003.1\
    045;14111 P003.1035;13842 P003.1046;14118 P003.1037;14335 P003.1047;14427 P003.1039"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-54969) 16777216, degreeTerms% "02295 1;0230\
    0 -1;05891 -1;06820 -1;08925 -1;09373 -1;08918 -1;09366 -1;12146 -1;12242 -1;13036 -1;1319\
    7 -1;13842 -1;14118 -1;13835 -1;14111 -1;14335 -1;14427 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02295 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-362069) 33554432, degreeTerms% "02295 1;02296 \
    -1;11990 -1;12478 -1;13065 -1;13243 -1;13036 -2;13197 -2;13842 -2;14118 -2;13835 -1;14111 -1;1\
    4335 -1;14427 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02296 P003.1018;11990 P003.1053;12478 P003.1032;13036 P003.1058;13197 P003.1033;13036 P003.105\
    1;13197 P003.1034;13835 P003.1045;14111 P003.1035;13065 P003.1054;13243 P003.1036;13842 P003.1\
    046;14118 P003.1037;13842 P003.1052;14118 P003.1038;14335 P003.1047;14427 P003.1039"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05912 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-231255) 33554432, degreeTerms% "05912 1;05917 \
    -1;16492 -1;17260 -1;18568 -2;19361 -2;22621 -1;23187 -1;22405 -1;24382 -1;26229 -2;26929 -2;3\
    0376 -1;30838 -1;24319 -1;24402 -1;26819 -2;26963 -2;30810 -1;30855 -1;31681 -1;31721 -1;3182\
    0 -2;31883 -2;31973 -1;32022 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05917 R003.1267;16492 R003.1210;17260 R003.1211;18568 R003.1212;19361 R003.1213;18568 R003.121\
    4;19361 R003.1215;22621 R003.1216;23187 R003.1217;22405 R003.1218;24382 R003.1219;26229 R003.1\
    220;26929 R003.1221;26229 R003.1222;26929 R003.1223;30376 R003.1224;30838 R003.1225;24319 R003\
    .1226;24402 R003.1227;26819 R003.1228;26963 R003.1229;26819 R003.1230;26963 R003.1231;30810 R0\
    03.1232;30855 R003.1233;31681 R003.1234;31721 R003.1235;31820 R003.1236;31883 R003.1237;31820 \
    R003.1238;31883 R003.1239;31973 R003.1240;32022 R003.1241"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05912 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-431465) 67108864, degreeTerms% "05912 1;05916 \
    -1;16504 -1;17260 -1;18598 -2;19361 -2;22642 -1;23187 -1;24301 -1;24382 -1;26785 -2;26929 -2;3\
    0786 -1;30838 -1;22432 -1;24402 -1;26263 -2;26963 -2;30387 -1;30855 -1;31692 -1;31721 -1;3183\
    8 -2;31883 -2;31984 -1;32022 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05916 R003.1267;16504 R003.1268;17260 R003.1211;18598 R003.1244;19361 R003.1213;18598 R003.126\
    9;19361 R003.1215;22642 R003.1246;23187 R003.1217;24301 R003.1260;24382 R003.1219;26785 R003.1\
    248;26929 R003.1221;26785 R003.1262;26929 R003.1223;30786 R003.1250;30838 R003.1225;22432 R003\
    .1270;24402 R003.1227;26263 R003.1252;26963 R003.1229;26263 R003.1271;26963 R003.1231;30387 R0\
    03.1254;30855 R003.1233;31692 R003.1264;31721 R003.1235;31838 R003.1256;31883 R003.1237;31838 \
    R003.1266;31883 R003.1239;31984 R003.1258;32022 R003.1241"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05912 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (27303) 33554432, degreeTerms% "05912 1;0591\
    5 -1;18376 -1;18568 -1;18598 -1;19361 -1;22506 -1;22621 -1;22642 -1;23187 -1;26029 -1;2622\
    9 -1;26785 -1;26929 -1;30333 -1;30376 -1;30786 -1;30838 -1;26050 -1;26819 -1;26263 -1;2696\
    3 -1;30349 -1;30810 -1;30387 -1;30855 -1;31754 -1;31820 -1;31838 -1;31883 -1;31919 -1;3197\
    3 -1;31984 -1;32022 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05915 R003.1275;18376 R003.1279;18568 R003.1212;18598 R003.1244;19361 R003.1213;22506 R003.124\
    5;22621 R003.1216;22642 R003.1246;23187 R003.1217;26029 R004.1280;26229 R003.1220;26785 R003.1\
    248;26929 R003.1221;30333 R003.1249;30376 R003.1224;30786 R003.1250;30838 R003.1225;26050 R003\
    .1251;26819 R003.1228;26263 R003.1252;26963 R003.1229;30349 R003.1253;30810 R003.1232;30387 R0\
    03.1254;30855 R003.1233;31754 R003.1255;31820 R003.1236;31838 R003.1256;31883 R003.1237;31919 \
    R003.1257;31973 R003.1240;31984 R003.1258;32022 R003.1241"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (27303) 33554432, degreeTerms% "05912 1;0591\
    5 -1;18376 -1;18568 -1;18598 -1;19361 -1;22506 -1;22621 -1;22642 -1;23187 -1;26029 -1;2622\
    9 -1;26785 -1;26929 -1;30333 -1;30376 -1;30786 -1;30838 -1;26050 -1;26819 -1;26263 -1;2696\
    3 -1;30349 -1;30810 -1;30387 -1;30855 -1;31754 -1;31820 -1;31838 -1;31883 -1;31919 -1;3197\
    3 -1;31984 -1;32022 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05912 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-154505) 16777216, degreeTerms% "05912 1;05914 \
    -1;21966 -1;22405 -1;24301 -1;24382 -1;26029 -2;26229 -2;26785 -2;26929 -2;30333 -1;30376 -1;3\
    0786 -1;30838 -1;31640 -1;31681 -1;31692 -1;31721 -1;31754 -2;31820 -2;31838 -2;31883 -2;3191\
    9 -1;31973 -1;31984 -1;32022 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05914 R003.1267;21966 R003.1259;22405 R003.1218;24301 R003.1260;24382 R003.1219;26029 R004.128\
    0;26229 R003.1220;26785 R003.1248;26929 R003.1221;26029 R004.1281;26229 R003.1222;26785 R003.1\
    262;26929 R003.1223;30333 R003.1249;30376 R003.1224;30786 R003.1250;30838 R003.1225;31640 R003\
    .1263;31681 R003.1234;31692 R003.1264;31721 R003.1235;31754 R003.1255;31820 R003.1236;31838 R0\
    03.1256;31883 R003.1237;31754 R003.1265;31820 R003.1238;31838 R003.1266;31883 R003.1239;31919 \
    R003.1257;31973 R003.1240;31984 R003.1258;32022 R003.1241"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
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

end EN.Certificate.ReplayDegreeRows.Rows06512
end
end
end

/- ENReplay.Batches.Degree.B0102 -/
section
/- ENReplay.Batches.Degree.B0102 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows06528


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05912 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-830173) 67108864, degreeTerms% "05912 1;05913 -\
    1;21986 -1;24319 -1;22432 -1;24402 -1;26050 -2;26819 -2;26263 -2;26963 -2;30349 -1;30810 -1;30\
    387 -1;30855 -1;31640 -1;31681 -1;31692 -1;31721 -1;31754 -2;31820 -2;31838 -2;31883 -2;31919 \
    -1;31973 -1;31984 -1;32022 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05913 R003.1267;21986 R003.1274;24319 R003.1226;22432 R003.1270;24402 R003.1227;26050 R003.125\
    1;26819 R003.1228;26263 R003.1252;26963 R003.1229;26050 R003.1273;26819 R003.1230;26263 R003.1\
    271;26963 R003.1231;30349 R003.1253;30810 R003.1232;30387 R003.1254;30855 R003.1233;31640 R003\
    .1263;31681 R003.1234;31692 R003.1264;31721 R003.1235;31754 R003.1255;31820 R003.1236;31838 R0\
    03.1256;31883 R003.1237;31754 R003.1265;31820 R003.1238;31838 R003.1266;31883 R003.1239;31919 \
    R003.1257;31973 R003.1240;31984 R003.1258;32022 R003.1241"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02311 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-366469) 16777216, degreeTerms% "02311 1;02321 -\
    1;04655 -1;06880 -1;06833 -1;09379 -1;06878 -1;09417 -1;09378 -1;12247 -1;12452 -1;13250 -1;13\
    204 -1;14125 -1;13248 -1;14180 -1;14124 -1;14433 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02321 P003.1018;04655 P003.1024;06833 P003.1025;06878 P003.1026;09378 R003.1277;06880 P003.102\
    8;09379 P003.1029;09417 P003.1030;12247 R003.1278;12452 P003.1032;13204 P003.1033;13248 P003.1\
    034;14124 P003.1035;13250 P003.1036;14125 P003.1037;14180 P003.1038;14433 P003.1039"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02311 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1160275) 67108864, degreeTerms% "02311 1;02313 \
    -1;05923 -1;06880 -1;08932 -1;09379 -1;08980 -1;09417 -1;12152 -1;12247 -1;13072 -1;13250 -1;1\
    3849 -1;14125 -1;13904 -1;14180 -1;14341 -1;14433 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02313 P003.1018;05923 P003.1059;06880 P003.1028;08932 P003.1042;09379 P003.1029;08980 P003.105\
    0;09417 P003.1030;12152 P003.1043;12247 R003.1278;13072 P003.1054;13250 P003.1036;13849 P003.1\
    046;14125 P003.1037;13904 P003.1052;14180 P003.1038;14341 P003.1047;14433 P003.1039"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02311 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (18025) 67108864, degreeTerms% "02311 1;02317 -1;\
    05898 -1;06833 -1;08932 -1;09379 -1;08931 -1;09378 -1;12152 -1;12247 -1;13043 -1;13204 -1;1384\
    9 -1;14125 -1;13848 -1;14124 -1;14341 -1;14433 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02317 P003.1018;05898 P003.1040;06833 P003.1025;08931 P003.1041;09378 R003.1277;08932 P003.104\
    2;09379 P003.1029;12152 P003.1043;12247 R003.1278;13043 P003.1058;13204 P003.1033;13848 P003.1\
    045;14124 P003.1035;13849 P003.1046;14125 P003.1037;14341 P003.1047;14433 P003.1039"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02311 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-859669) 16777216, degreeTerms% "02311 1;02314 -\
    1;05921 -1;06878 -1;08980 -1;09417 -1;08931 -1;09378 -1;12152 -1;12247 -1;13070 -1;13248 -1;13\
    904 -1;14180 -1;13848 -1;14124 -1;14341 -1;14433 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02314 P003.1018;05921 P003.1049;06878 P003.1026;08931 P003.1041;09378 R003.1277;08980 P003.105\
    0;09417 P003.1030;12152 P003.1043;12247 R003.1278;13070 P003.1051;13248 P003.1034;13848 P003.1\
    045;14124 P003.1035;13904 P003.1052;14180 P003.1038;14341 P003.1047;14433 P003.1039"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02311 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-161861) 16777216, degreeTerms% "02311 1;02312 -\
    1;11955 -1;12452 -1;13072 -1;13250 -1;13043 -1;13204 -1;13849 -1;14125 -1;13070 -1;13248 -1;13\
    904 -1;14180 -1;13848 -1;14124 -1;14341 -1;14433 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02312 P003.1018;11955 P003.1053;12452 P003.1032;13043 P003.1058;13204 P003.1033;13070 P003.105\
    1;13248 P003.1034;13848 P003.1045;14124 P003.1035;13072 P003.1054;13250 P003.1036;13849 P003.1\
    046;14125 P003.1037;13904 P003.1052;14180 P003.1038;14341 P003.1047;14433 P003.1039"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05918 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (76093) 67108864, degreeTerms% "05918 1;0592\
    4 -1;16493 -1;17262 -1;18570 -1;19362 -1;18578 -1;19369 -1;22623 -1;23188 -1;22407 -1;2438\
    3 -1;26230 -1;26930 -1;26247 -1;26939 -1;30377 -1;30839 -1;24314 -1;24403 -1;26820 -1;2696\
    4 -1;26825 -1;26969 -1;30811 -1;30856 -1;31682 -1;31722 -1;31821 -1;31884 -1;31827 -1;3189\
    0 -1;31974 -1;32023 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05924 R003.1267;16493 R003.1210;17262 R003.1211;18570 R003.1212;19362 R003.1213;18578 R003.121\
    4;19369 R003.1215;22623 R003.1216;23188 R003.1217;22407 R003.1218;24383 R003.1219;26230 R003.1\
    220;26930 R003.1221;26247 R003.1222;26939 R003.1223;30377 R003.1224;30839 R003.1225;24314 R003\
    .1226;24403 R003.1227;26820 R003.1228;26964 R003.1229;26825 R003.1230;26969 R003.1231;30811 R0\
    03.1232;30856 R003.1233;31682 R003.1234;31722 R003.1235;31821 R003.1236;31884 R003.1237;31827 \
    R003.1238;31890 R003.1239;31974 R003.1240;32023 R003.1241"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05918 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-386263) 33554432, degreeTerms% "05918 1;05923 -\
    1;16505 -1;17262 -1;18599 -1;19362 -1;18603 -1;19369 -1;22643 -1;23188 -1;24302 -1;24383 -1;26\
    786 -1;26930 -1;26795 -1;26939 -1;30787 -1;30839 -1;22426 -1;24403 -1;26262 -1;26964 -1;26268 \
    -1;26969 -1;30388 -1;30856 -1;31693 -1;31722 -1;31839 -1;31884 -1;31842 -1;31890 -1;31985 -1;3\
    2023 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05923 R003.1267;16505 R003.1268;17262 R003.1211;18599 R003.1244;19362 R003.1213;18603 R003.126\
    9;19369 R003.1215;22643 R003.1246;23188 R003.1217;24302 R003.1260;24383 R003.1219;26786 R003.1\
    248;26930 R003.1221;26795 R003.1262;26939 R003.1223;30787 R003.1250;30839 R003.1225;22426 R003\
    .1270;24403 R003.1227;26262 R003.1252;26964 R003.1229;26268 R003.1271;26969 R003.1231;30388 R0\
    03.1254;30856 R003.1233;31693 R003.1264;31722 R003.1235;31839 R003.1256;31884 R003.1237;31842 \
    R003.1266;31890 R003.1239;31985 R003.1258;32023 R003.1241"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05918 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (17459) 33554432, degreeTerms% "05918 1;0592\
    2 -1;18377 -1;18570 -1;18599 -1;19362 -1;22507 -1;22623 -1;22643 -1;23188 -1;26030 -1;2623\
    0 -1;26786 -1;26930 -1;30334 -1;30377 -1;30787 -1;30839 -1;26049 -1;26820 -1;26262 -1;2696\
    4 -1;30350 -1;30811 -1;30388 -1;30856 -1;31755 -1;31821 -1;31839 -1;31884 -1;31920 -1;3197\
    4 -1;31985 -1;32023 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05922 R003.1267;18377 R003.1279;18570 R003.1212;18599 R003.1244;19362 R003.1213;22507 R003.124\
    5;22623 R003.1216;22643 R003.1246;23188 R003.1217;26030 R004.1280;26230 R003.1220;26786 R003.1\
    248;26930 R003.1221;30334 R003.1249;30377 R003.1224;30787 R003.1250;30839 R003.1225;26049 R003\
    .1251;26820 R003.1228;26262 R003.1252;26964 R003.1229;30350 R003.1253;30811 R003.1232;30388 R0\
    03.1254;30856 R003.1233;31755 R003.1255;31821 R003.1236;31839 R003.1256;31884 R003.1237;31920 \
    R003.1257;31974 R003.1240;31985 R003.1258;32023 R003.1241"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05918 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-392985) 67108864, degreeTerms% "05918 1;05921 -\
    1;18381 -1;18578 -1;18603 -1;19369 -1;22507 -1;22623 -1;22643 -1;23188 -1;26038 -1;26247 -1;26\
    795 -1;26939 -1;30334 -1;30377 -1;30787 -1;30839 -1;26053 -1;26825 -1;26268 -1;26969 -1;30350 \
    -1;30811 -1;30388 -1;30856 -1;31761 -1;31827 -1;31842 -1;31890 -1;31920 -1;31974 -1;31985 -1;3\
    2023 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05921 R003.1267;18381 R003.1272;18578 R003.1214;18603 R003.1269;19369 R003.1215;22507 R003.124\
    5;22623 R003.1216;22643 R003.1246;23188 R003.1217;26038 R003.1261;26247 R003.1222;26795 R003.1\
    262;26939 R003.1223;30334 R003.1249;30377 R003.1224;30787 R003.1250;30839 R003.1225;26053 R003\
    .1273;26825 R003.1230;26268 R003.1271;26969 R003.1231;30350 R003.1253;30811 R003.1232;30388 R0\
    03.1254;30856 R003.1233;31761 R003.1265;31827 R003.1238;31842 R003.1266;31890 R003.1239;31920 \
    R003.1257;31974 R003.1240;31985 R003.1258;32023 R003.1241"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05918 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-817487) 67108864, degreeTerms% "05918 1;05\
    920 -1;21967 -1;22407 -1;24302 -1;24383 -1;26030 -1;26230 -1;26786 -1;26930 -1;26038 -1;26\
    247 -1;26795 -1;26939 -1;30334 -1;30377 -1;30787 -1;30839 -1;31641 -1;31682 -1;31693 -1;31\
    722 -1;31755 -1;31821 -1;31839 -1;31884 -1;31761 -1;31827 -1;31842 -1;31890 -1;31920 -1;31\
    974 -1;31985 -1;32023 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05920 R003.1267;21967 R003.1259;22407 R003.1218;24302 R003.1260;24383 R003.1219;26030 R004.128\
    0;26230 R003.1220;26786 R003.1248;26930 R003.1221;26038 R003.1261;26247 R003.1222;26795 R003.1\
    262;26939 R003.1223;30334 R003.1249;30377 R003.1224;30787 R003.1250;30839 R003.1225;31641 R003\
    .1263;31682 R003.1234;31693 R003.1264;31722 R003.1235;31755 R003.1255;31821 R003.1236;31839 R0\
    03.1256;31884 R003.1237;31761 R003.1265;31827 R003.1238;31842 R003.1266;31890 R003.1239;31920 \
    R003.1257;31974 R003.1240;31985 R003.1258;32023 R003.1241"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05918 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1287599) 67108864, degreeTerms% "05918 1;0\
    5919 -1;21980 -1;24314 -1;22426 -1;24403 -1;26049 -1;26820 -1;26262 -1;26964 -1;26053 -1;2\
    6825 -1;26268 -1;26969 -1;30350 -1;30811 -1;30388 -1;30856 -1;31641 -1;31682 -1;31693 -1;3\
    1722 -1;31755 -1;31821 -1;31839 -1;31884 -1;31761 -1;31827 -1;31842 -1;31890 -1;31920 -1;3\
    1974 -1;31985 -1;32023 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05919 R003.1267;21980 R003.1274;24314 R003.1226;22426 R003.1270;24403 R003.1227;26049 R003.125\
    1;26820 R003.1228;26262 R003.1252;26964 R003.1229;26053 R003.1273;26825 R003.1230;26268 R003.1\
    271;26969 R003.1231;30350 R003.1253;30811 R003.1232;30388 R003.1254;30856 R003.1233;31641 R003\
    .1263;31682 R003.1234;31693 R003.1264;31722 R003.1235;31755 R003.1255;31821 R003.1236;31839 R0\
    03.1256;31884 R003.1237;31761 R003.1265;31827 R003.1238;31842 R003.1266;31890 R003.1239;31920 \
    R003.1257;31974 R003.1240;31985 R003.1258;32023 R003.1241"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00703 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-17887) 2097152, degreeTerms% "00703 1;0070\
    5 -1;02342 -1;03408 -1;03299 -1;03660 -1;03460 -1;03745 -1;03677 -1;03774 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00705 P003.1055;02342 P003.1012;03299 P000.0174;03408 P003.1013;03660 P000.0272;03460 P003.101\
    4;03677 P003.1015;03745 P003.1016;03774 P003.1017"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-17887) 2097152, degreeTerms% "00703 1;0070\
    5 -1;02342 -1;03408 -1;03299 -1;03660 -1;03460 -1;03745 -1;03677 -1;03774 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00703 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-5945801) 67108864, degreeTerms% "00703 1;0071\
    2 -1;02302 -1;03299 -2;03660 -1;03362 -1;03677 -2;03774 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00712 P001.0480;02302 P003.1018;03299 P000.0174;03299 P003.1019;03660 P000.0272;03362 P003.102\
    0;03677 P003.1015;03677 P003.1021;03774 P003.1017"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00703 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1136833) 16777216, degreeTerms% "00703 1;0070\
    4 -1;02410 -1;03460 -2;03745 -1;03362 -1;03677 -2;03774 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00704 P001.0480;02410 P003.1056;03362 P003.1020;03460 P003.1014;03677 P003.1015;03460 P003.102\
    3;03677 P003.1021;03745 P003.1016;03774 P003.1017"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex3 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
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

end EN.Certificate.ReplayDegreeRows.Rows06528
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06544


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02330 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-671855) 33554432, degreeTerms% "02330 1;02333 -\
    1;05929 -1;06887 -1;08939 -1;09385 -1;08993 -1;09430 -1;12159 -1;12253 -1;13093 -1;13271 -1;13\
    877 -1;14153 -1;13930 -1;14206 -1;14364 -1;14456 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02333 P003.1018;05929 P003.1049;06887 P003.1026;08939 P003.1041;09385 P003.1027;08993 P003.105\
    0;09430 P003.1030;12159 P003.1043;12253 P003.1031;13093 P003.1051;13271 P003.1034;13877 P003.1\
    045;14153 P003.1035;13930 P003.1052;14206 P003.1038;14364 P003.1047;14456 P003.1039"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02330 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-890883) 67108864, degreeTerms% "02330 1;02342 -\
    1;04661 -1;06887 -1;06840 -1;09385 -1;06906 -1;09430 -1;09391 -1;12253 -1;12489 -1;13271 -1;13\
    223 -1;14153 -1;13283 -1;14206 -1;14159 -1;14456 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02342 P003.1018;04661 P003.1024;06840 P003.1025;06887 P003.1026;09385 P003.1027;06906 P003.102\
    8;09391 P003.1029;09430 P003.1030;12253 P003.1031;12489 P003.1032;13223 P003.1033;13271 P003.1\
    034;14153 P003.1035;13283 P003.1036;14159 P003.1037;14206 P003.1038;14456 P003.1039"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02330 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-109889) 33554432, degreeTerms% "02330 1;02337 -\
    1;05892 -1;08939 -1;06840 -1;09385 -1;08945 -1;12159 -1;09391 -1;12253 -1;13037 -1;13877 -1;13\
    223 -1;14153 -1;13883 -1;14364 -1;14159 -1;14456 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02337 P003.1018;05892 P003.1060;06840 P003.1025;08939 P003.1041;09385 P003.1027;08945 P003.104\
    2;09391 P003.1029;12159 P003.1043;12253 P003.1031;13037 P003.1044;13223 P003.1033;13877 P003.1\
    045;14153 P003.1035;13883 P003.1046;14159 P003.1037;14364 P003.1047;14456 P003.1039"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02330 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-42629) 33554432, degreeTerms% "02330 1;0233\
    2 -1;05944 -1;08993 -1;06906 -1;09430 -1;08945 -1;12159 -1;09391 -1;12253 -1;13100 -1;1393\
    0 -1;13283 -1;14206 -1;13883 -1;14364 -1;14159 -1;14456 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02332 P003.1018;05944 P003.1059;06906 P003.1028;08945 P003.1042;09391 P003.1029;08993 P003.105\
    0;09430 P003.1030;12159 P003.1043;12253 P003.1031;13100 P003.1054;13283 P003.1036;13883 P003.1\
    046;14159 P003.1037;13930 P003.1052;14206 P003.1038;14364 P003.1047;14456 P003.1039"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02330 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-76463) 33554432, degreeTerms% "02330 1;0233\
    1 -1;11997 -1;13093 -1;12489 -1;13271 -1;13037 -1;13877 -1;13223 -1;14153 -1;13100 -1;1393\
    0 -1;13283 -1;14206 -1;13883 -1;14364 -1;14159 -1;14456 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02331 P003.1018;11997 P003.1053;12489 P003.1032;13037 P003.1044;13223 P003.1033;13093 P003.105\
    1;13271 P003.1034;13877 P003.1045;14153 P003.1035;13100 P003.1054;13283 P003.1036;13883 P003.1\
    046;14159 P003.1037;13930 P003.1052;14206 P003.1038;14364 P003.1047;14456 P003.1039"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05925 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (27333) 67108864, degreeTerms% "05925 1;0592\
    9 -1;16494 -1;17263 -1;18571 -1;19363 -1;18580 -1;19370 -1;22624 -1;23189 -1;22410 -1;2438\
    5 -2;26231 -1;26932 -2;26250 -1;26942 -2;30378 -1;30841 -2;24304 -1;26788 -1;26798 -1;3078\
    9 -1;31683 -1;31723 -1;31822 -1;31885 -1;31829 -1;31891 -1;31975 -1;32024 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05929 R003.1209;16494 R003.1210;17263 R003.1211;18571 R003.1212;19363 R003.1213;18580 R003.121\
    4;19370 R003.1215;22624 R003.1216;23189 R003.1217;22410 R003.1218;24385 R003.1219;26231 R003.1\
    220;26932 R003.1221;26250 R003.1222;26942 R003.1223;30378 R003.1224;30841 R003.1225;24304 R003\
    .1226;24385 R003.1227;26788 R003.1228;26932 R003.1229;26798 R003.1230;26942 R003.1231;30789 R0\
    03.1232;30841 R003.1233;31683 R003.1234;31723 R003.1235;31822 R003.1236;31885 R003.1237;31829 \
    R003.1238;31891 R003.1239;31975 R003.1240;32024 R003.1241"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05925 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (27333) 67108864, degreeTerms% "05925 1;0592\
    9 -1;16494 -1;17263 -1;18571 -1;19363 -1;18580 -1;19370 -1;22624 -1;23189 -1;24304 -1;2438\
    5 -2;26788 -1;26932 -2;26798 -1;26942 -2;30789 -1;30841 -2;22410 -1;26231 -1;26250 -1;3037\
    8 -1;31683 -1;31723 -1;31822 -1;31885 -1;31829 -1;31891 -1;31975 -1;32024 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05929 R003.1209;16494 R003.1210;17263 R003.1211;18571 R003.1212;19363 R003.1213;18580 R003.121\
    4;19370 R003.1215;22624 R003.1216;23189 R003.1217;22410 R003.1218;24385 R003.1219;26231 R003.1\
    220;26932 R003.1221;26250 R003.1222;26942 R003.1223;30378 R003.1224;30841 R003.1225;24304 R003\
    .1226;24385 R003.1227;26788 R003.1228;26932 R003.1229;26798 R003.1230;26942 R003.1231;30789 R0\
    03.1232;30841 R003.1233;31683 R003.1234;31723 R003.1235;31822 R003.1236;31885 R003.1237;31829 \
    R003.1238;31891 R003.1239;31975 R003.1240;32024 R003.1241"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05925 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (116919) 33554432, degreeTerms% "05925 1;0592\
    8 -1;18375 -1;18571 -2;19363 -1;22508 -1;22624 -2;23189 -1;26031 -2;26231 -2;26788 -2;2693\
    2 -2;30335 -2;30378 -2;30789 -2;30841 -2;31756 -1;31822 -2;31885 -1;31921 -1;31975 -2;3202\
    4 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05928 R003.1209;18375 R004.1282;18571 R003.1212;18571 R003.1244;19363 R003.1213;22508 R003.124\
    5;22624 R003.1216;22624 R003.1246;23189 R003.1217;26031 R004.1280;26231 R003.1220;26788 R003.1\
    248;26932 R003.1221;30335 R003.1249;30378 R003.1224;30789 R003.1250;30841 R003.1225;26031 R004\
    .1283;26788 R003.1228;26231 R003.1252;26932 R003.1229;30335 R003.1253;30789 R003.1232;30378 R0\
    03.1254;30841 R003.1233;31756 R003.1255;31822 R003.1236;31822 R003.1256;31885 R003.1237;31921 \
    R003.1257;31975 R003.1240;31975 R003.1258;32024 R003.1241"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05925 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (57201) 33554432, degreeTerms% "05925 1;05927 -1;\
    18382 -1;18580 -2;19370 -1;22508 -1;22624 -2;23189 -1;26041 -2;26250 -2;26798 -2;26942 -2;3033\
    5 -2;30378 -2;30789 -2;30841 -2;31762 -1;31829 -2;31891 -1;31921 -1;31975 -2;32024 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05927 R003.1209;18382 R003.1272;18580 R003.1214;18580 R003.1269;19370 R003.1215;22508 R003.124\
    5;22624 R003.1216;22624 R003.1246;23189 R003.1217;26041 R003.1261;26250 R003.1222;26798 R003.1\
    262;26942 R003.1223;30335 R003.1249;30378 R003.1224;30789 R003.1250;30841 R003.1225;26041 R003\
    .1273;26798 R003.1230;26250 R003.1271;26942 R003.1231;30335 R003.1253;30789 R003.1232;30378 R0\
    03.1254;30841 R003.1233;31762 R003.1265;31829 R003.1238;31829 R003.1266;31891 R003.1239;31921 \
    R003.1257;31975 R003.1240;31975 R003.1258;32024 R003.1241"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05925 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (338093) 67108864, degreeTerms% "05925 1;0592\
    6 -1;21970 -1;22410 -1;24304 -1;24385 -1;26031 -1;26231 -1;26788 -1;26932 -1;26041 -1;2625\
    0 -1;26798 -1;26942 -1;30335 -1;30378 -1;30789 -1;30841 -1;31642 -1;31683 -2;31723 -1;3175\
    6 -1;31822 -2;31885 -1;31762 -1;31829 -2;31891 -1;31921 -1;31975 -2;32024 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05926 R003.1209;21970 R003.1259;22410 R003.1218;24304 R003.1260;24385 R003.1219;26031 R004.128\
    0;26231 R003.1220;26788 R003.1248;26932 R003.1221;26041 R003.1261;26250 R003.1222;26798 R003.1\
    262;26942 R003.1223;30335 R003.1249;30378 R003.1224;30789 R003.1250;30841 R003.1225;31642 R003\
    .1263;31683 R003.1234;31683 R003.1264;31723 R003.1235;31756 R003.1255;31822 R003.1236;31822 R0\
    03.1256;31885 R003.1237;31762 R003.1265;31829 R003.1238;31829 R003.1266;31891 R003.1239;31921 \
    R003.1257;31975 R003.1240;31975 R003.1258;32024 R003.1241"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05925 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (338093) 67108864, degreeTerms% "05925 1;05926 -\
    1;21970 -1;24304 -1;22410 -1;24385 -1;26031 -1;26788 -1;26231 -1;26932 -1;26041 -1;26798 -1;26\
    250 -1;26942 -1;30335 -1;30789 -1;30378 -1;30841 -1;31642 -1;31683 -2;31723 -1;31756 -1;31822 \
    -2;31885 -1;31762 -1;31829 -2;31891 -1;31921 -1;31975 -2;32024 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05926 R003.1209;21970 R003.1259;22410 R003.1218;24304 R003.1260;24385 R003.1219;26031 R004.128\
    0;26231 R003.1220;26788 R003.1248;26932 R003.1221;26041 R003.1261;26250 R003.1222;26798 R003.1\
    262;26942 R003.1223;30335 R003.1249;30378 R003.1224;30789 R003.1250;30841 R003.1225;31642 R003\
    .1263;31683 R003.1234;31683 R003.1264;31723 R003.1235;31756 R003.1255;31822 R003.1236;31822 R0\
    03.1256;31885 R003.1237;31762 R003.1265;31829 R003.1238;31829 R003.1266;31891 R003.1239;31921 \
    R003.1257;31975 R003.1240;31975 R003.1258;32024 R003.1241"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (2, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00723 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-472515) 67108864, degreeTerms% "00723 1;00724 \
    -1;02358 -1;03421 -1;03332 -1;03699 -2;03419 -1;03698 -1;03786 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00724 R004.1284;02358 P003.1012;03332 P000.0174;03419 R004.1285;03698 P000.0272;03421 P003.101\
    4;03699 P003.1015;03699 P003.1064;03786 P003.1017"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (2, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00723 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-472515) 67108864, degreeTerms% "00723 1;00724 \
    -1;02358 -1;03421 -1;03419 -1;03699 -2;03332 -1;03698 -1;03786 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00724 R004.1284;02358 P003.1012;03332 P000.0174;03419 R004.1285;03698 P000.0272;03421 P003.101\
    4;03699 P003.1015;03699 P003.1064;03786 P003.1017"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (2, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00723 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1378759) 67108864, degreeTerms% "00723 1;0072\
    5 -1;02354 -1;03332 -1;03419 -1;03699 -1;03415 -1;03698 -2;03786 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00725 R004.1284;02354 P003.1018;03332 P000.0174;03415 P003.1019;03698 P000.0272;03419 P003.102\
    0;03699 P003.1015;03698 P003.1063;03786 P003.1017"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (2, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00723 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1378759) 67108864, degreeTerms% "00723 1;0072\
    5 -1;02354 -1;03419 -1;03332 -1;03699 -1;03415 -1;03698 -2;03786 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00725 R004.1284;02354 P003.1018;03332 P000.0174;03415 P003.1019;03698 P000.0272;03419 P003.102\
    0;03699 P003.1015;03698 P003.1063;03786 P003.1017"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02348 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-442381) 67108864, degreeTerms% "02348 1;02350 \
    -1;05933 -1;06894 -1;08986 -1;09423 -1;08960 -1;09399 -1;12171 -1;12259 -1;13097 -1;13278 -1;1\
    3923 -1;14199 -1;13891 -1;14167 -1;14370 -1;14462 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02350 P003.1018;05933 P003.1059;06894 P003.1028;08960 P003.1042;09399 P003.1029;08986 P003.105\
    0;09423 P003.1030;12171 P003.1043;12259 P003.1031;13097 P003.1054;13278 P003.1036;13891 P003.1\
    046;14167 P003.1037;13923 P003.1052;14199 P003.1038;14370 P003.1047;14462 P003.1039"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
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

end EN.Certificate.ReplayDegreeRows.Rows06544
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06560


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02348 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-462591) 33554432, degreeTerms% "02348 1;02358 -\
    1;04666 -1;06894 -1;06892 -1;09423 -1;06852 -1;09399 -1;09398 -1;12259 -1;12494 -1;13278 -1;13\
    276 -1;14199 -1;13229 -1;14167 -1;14166 -1;14462 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02358 P003.1018;04666 P003.1024;06852 P003.1025;06892 P003.1026;09398 P003.1027;06894 P003.102\
    8;09399 P003.1029;09423 P003.1030;12259 P003.1031;12494 P003.1032;13229 P003.1033;13276 P003.1\
    034;14166 P003.1035;13278 P003.1036;14167 P003.1037;14199 P003.1038;14462 P003.1039"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02348 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-161837) 16777216, degreeTerms% "02348 1;02351 -\
    1;05932 -1;08986 -1;06892 -1;09423 -1;08959 -1;12171 -1;09398 -1;12259 -1;13096 -1;13923 -1;13\
    276 -1;14199 -1;13890 -1;14370 -1;14166 -1;14462 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02351 P003.1018;05932 P003.1049;06892 P003.1026;08959 P003.1041;09398 P003.1027;08986 P003.105\
    0;09423 P003.1030;12171 P003.1043;12259 P003.1031;13096 P003.1051;13276 P003.1034;13890 P003.1\
    045;14166 P003.1035;13923 P003.1052;14199 P003.1038;14370 P003.1047;14462 P003.1039"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02348 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-602257) 67108864, degreeTerms% "02348 1;02354 -\
    1;05903 -1;08960 -1;06852 -1;09399 -1;08959 -1;12171 -1;09398 -1;12259 -1;13053 -1;13891 -1;13\
    229 -1;14167 -1;13890 -1;14370 -1;14166 -1;14462 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02354 P003.1018;05903 P003.1040;06852 P003.1025;08959 P003.1041;09398 P003.1027;08960 P003.104\
    2;09399 P003.1029;12171 P003.1043;12259 P003.1031;13053 P003.1044;13229 P003.1033;13890 P003.1\
    045;14166 P003.1035;13891 P003.1046;14167 P003.1037;14370 P003.1047;14462 P003.1039"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02348 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-676775) 67108864, degreeTerms% "02348 1;02349 -\
    1;12003 -1;13097 -1;12494 -1;13278 -1;13096 -1;13923 -1;13276 -1;14199 -1;13053 -1;13891 -1;13\
    229 -1;14167 -1;13890 -1;14370 -1;14166 -1;14462 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02349 P003.1018;12003 P003.1053;12494 P003.1032;13053 P003.1044;13229 P003.1033;13096 P003.105\
    1;13276 P003.1034;13890 P003.1045;14166 P003.1035;13097 P003.1054;13278 P003.1036;13891 P003.1\
    046;14167 P003.1037;13923 P003.1052;14199 P003.1038;14370 P003.1047;14462 P003.1039"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05930 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (65739) 16777216, degreeTerms% "05930 1;0593\
    3 -1;16495 -1;17264 -1;18572 -1;19364 -2;18579 -1;22625 -1;23190 -1;22411 -1;24386 -2;2623\
    3 -1;26933 -2;26248 -1;26941 -2;30379 -1;30842 -2;24305 -1;26797 -1;26789 -1;30790 -1;3168\
    4 -1;31724 -1;31823 -1;31886 -2;31828 -1;31976 -1;32025 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05933 R003.1242;16495 R003.1210;17264 R003.1211;18572 R003.1212;19364 R003.1213;18579 R003.121\
    4;19364 R004.1286;22625 R003.1216;23190 R003.1217;22411 R003.1218;24386 R003.1219;26233 R003.1\
    220;26933 R003.1221;26248 R003.1222;26941 R003.1223;30379 R003.1224;30842 R003.1225;24305 R004\
    .1287;24386 R004.1288;26797 R003.1228;26941 R003.1229;26789 R003.1230;26933 R003.1231;30790 R0\
    04.1289;30842 R004.1290;31684 R003.1234;31724 R003.1235;31823 R003.1236;31886 R003.1237;31828 \
    R003.1238;31886 R004.1291;31976 R003.1240;32025 R003.1241"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05930 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (65739) 16777216, degreeTerms% "05930 1;0593\
    3 -1;16495 -1;17264 -1;18579 -1;19364 -2;18572 -1;22625 -1;23190 -1;24305 -1;24386 -2;2678\
    9 -1;26933 -2;26797 -1;26941 -2;30790 -1;30842 -2;22411 -1;26248 -1;26233 -1;30379 -1;3168\
    4 -1;31724 -1;31828 -1;31886 -2;31823 -1;31976 -1;32025 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05933 R003.1242;16495 R003.1210;17264 R003.1211;18572 R003.1212;19364 R003.1213;18579 R003.121\
    4;19364 R004.1286;22625 R003.1216;23190 R003.1217;22411 R003.1218;24386 R003.1219;26233 R003.1\
    220;26933 R003.1221;26248 R003.1222;26941 R003.1223;30379 R003.1224;30842 R003.1225;24305 R004\
    .1287;24386 R004.1288;26797 R003.1228;26941 R003.1229;26789 R003.1230;26933 R003.1231;30790 R0\
    04.1289;30842 R004.1290;31684 R003.1234;31724 R003.1235;31823 R003.1236;31886 R003.1237;31828 \
    R003.1238;31886 R004.1291;31976 R003.1240;32025 R003.1241"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05930 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-183531) 67108864, degreeTerms% "05930 1;05932 -\
    1;18378 -1;18572 -1;18579 -1;19364 -1;22509 -1;22625 -2;23190 -1;26035 -1;26233 -1;26789 -1;26\
    933 -1;30336 -2;30379 -2;30790 -2;30842 -2;26039 -1;26797 -1;26248 -1;26941 -1;31757 -1;31823 \
    -1;31828 -1;31886 -1;31922 -1;31976 -2;32025 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05932 R003.1242;18378 R003.1279;18572 R003.1212;18579 R003.1244;19364 R003.1213;22509 R003.124\
    5;22625 R003.1216;22625 R004.1292;23190 R003.1217;26035 R004.1280;26233 R003.1220;26789 R003.1\
    248;26933 R003.1221;30336 R003.1249;30379 R003.1224;30790 R003.1250;30842 R003.1225;26039 R003\
    .1251;26797 R003.1228;26248 R003.1252;26941 R003.1229;30336 R004.1293;30790 R004.1289;30379 R0\
    04.1294;30842 R004.1290;31757 R003.1255;31823 R003.1236;31828 R003.1256;31886 R003.1237;31922 \
    R003.1257;31976 R003.1240;31976 R004.1295;32025 R003.1241"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05930 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-183531) 67108864, degreeTerms% "05930 1;05932 -\
    1;18378 -1;18579 -1;18572 -1;19364 -1;22509 -1;22625 -2;23190 -1;26039 -1;26248 -1;26797 -1;26\
    941 -1;30336 -2;30379 -2;30790 -2;30842 -2;26035 -1;26789 -1;26233 -1;26933 -1;31757 -1;31828 \
    -1;31823 -1;31886 -1;31922 -1;31976 -2;32025 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05932 R003.1242;18378 R003.1279;18572 R003.1212;18579 R003.1244;19364 R003.1213;22509 R003.124\
    5;22625 R003.1216;22625 R004.1292;23190 R003.1217;26035 R004.1280;26233 R003.1220;26789 R003.1\
    248;26933 R003.1221;30336 R003.1249;30379 R003.1224;30790 R003.1250;30842 R003.1225;26039 R003\
    .1251;26797 R003.1228;26248 R003.1252;26941 R003.1229;30336 R004.1293;30790 R004.1289;30379 R0\
    04.1294;30842 R004.1290;31757 R003.1255;31823 R003.1236;31828 R003.1256;31886 R003.1237;31922 \
    R003.1257;31976 R003.1240;31976 R004.1295;32025 R003.1241"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05930 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-513411) 67108864, degreeTerms% "05930 1;05931 -\
    1;21971 -1;22411 -1;24305 -1;24386 -1;26035 -1;26233 -1;26789 -1;26933 -1;26039 -1;26248 -1;26\
    797 -1;26941 -1;30336 -1;30379 -1;30790 -1;30842 -1;31643 -1;31684 -2;31724 -1;31757 -2;31823 \
    -2;31828 -2;31886 -2;31922 -1;31976 -2;32025 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05931 R003.1242;21971 R003.1259;22411 R003.1218;24305 R003.1260;24386 R003.1219;26035 R004.128\
    0;26233 R003.1220;26789 R003.1248;26933 R003.1221;26039 R003.1261;26248 R003.1222;26797 R003.1\
    262;26941 R003.1223;30336 R003.1249;30379 R003.1224;30790 R003.1250;30842 R003.1225;31643 R003\
    .1263;31684 R003.1234;31684 R004.1296;31724 R003.1235;31757 R003.1255;31823 R003.1236;31828 R0\
    03.1256;31886 R003.1237;31757 R004.1297;31828 R003.1238;31823 R003.1266;31886 R004.1291;31922 \
    R003.1257;31976 R003.1240;31976 R004.1295;32025 R003.1241"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05930 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-513411) 67108864, degreeTerms% "05930 1;05931 -\
    1;21971 -1;24305 -1;22411 -1;24386 -1;26039 -1;26797 -1;26248 -1;26941 -1;26035 -1;26789 -1;26\
    233 -1;26933 -1;30336 -1;30790 -1;30379 -1;30842 -1;31643 -1;31684 -2;31724 -1;31757 -2;31823 \
    -2;31828 -2;31886 -2;31922 -1;31976 -2;32025 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05931 R003.1242;21971 R003.1259;22411 R003.1218;24305 R003.1260;24386 R003.1219;26035 R004.128\
    0;26233 R003.1220;26789 R003.1248;26933 R003.1221;26039 R003.1261;26248 R003.1222;26797 R003.1\
    262;26941 R003.1223;30336 R003.1249;30379 R003.1224;30790 R003.1250;30842 R003.1225;31643 R003\
    .1263;31684 R003.1234;31684 R004.1296;31724 R003.1235;31757 R003.1255;31823 R003.1236;31828 R0\
    03.1256;31886 R003.1237;31757 R004.1297;31828 R003.1238;31823 R003.1266;31886 R004.1291;31922 \
    R003.1257;31976 R003.1240;31976 R004.1295;32025 R003.1241"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02378 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-4602627) 67108864, degreeTerms% "02378 1;0\
    2381 -1;05940 -1;06952 -1;09012 -1;09447 -1;09019 -1;09454 -1;12190 -1;12269 -1;13081 -1;1\
    3310 -1;13955 -1;14231 -1;13962 -1;14238 -1;14386 -1;14478 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02381 P003.1018;05940 P003.1072;06952 P003.1026;09012 P003.1041;09447 P003.1027;09019 P003.105\
    0;09454 P003.1030;12190 P003.1043;12269 P003.1031;13081 P003.1061;13310 P003.1034;13955 P003.1\
    045;14231 P003.1035;13962 P003.1052;14238 P003.1038;14386 P003.1047;14478 P003.1039"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02378 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-113547) 8388608, degreeTerms% "02378 1;02386 -\
    1;04682 -1;06952 -1;06951 -1;09447 -1;06963 -1;09454 -1;09452 -1;12269 -1;12468 -1;13310 -1;13\
    309 -1;14231 -1;13315 -1;14238 -1;14236 -1;14478 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02386 P003.1018;04682 P003.1024;06951 P003.1025;06952 P003.1026;09447 P003.1027;06963 P003.102\
    8;09452 P003.1029;09454 P003.1030;12269 P003.1031;12468 P003.1032;13309 P003.1033;13310 P003.1\
    034;14231 P003.1035;13315 P003.1036;14236 P003.1037;14238 P003.1038;14478 P003.1039"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02378 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1888833) 33554432, degreeTerms% "02378 1;0\
    2382 -1;05938 -1;09012 -1;06951 -1;09447 -1;09017 -1;12190 -1;09452 -1;12269 -1;13078 -1;1\
    3955 -1;13309 -1;14231 -1;13960 -1;14386 -1;14236 -1;14478 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02382 P003.1018;05938 P003.1060;06951 P003.1025;09012 P003.1041;09447 P003.1027;09017 P003.104\
    2;09452 P003.1029;12190 P003.1043;12269 P003.1031;13078 P003.1044;13309 P003.1033;13955 P003.1\
    045;14231 P003.1035;13960 P003.1046;14236 P003.1037;14386 P003.1047;14478 P003.1039"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02378 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-415747) 33554432, degreeTerms% "02378 1;02380 \
    -1;05961 -1;09019 -1;06963 -1;09454 -1;09017 -1;12190 -1;09452 -1;12269 -1;13123 -1;13962 -1;1\
    3315 -1;14238 -1;13960 -1;14386 -1;14236 -1;14478 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02380 P003.1018;05961 P003.1059;06963 P003.1028;09017 P003.1042;09452 P003.1029;09019 P003.105\
    0;09454 P003.1030;12190 P003.1043;12269 P003.1031;13123 P003.1054;13315 P003.1036;13960 P003.1\
    046;14236 P003.1037;13962 P003.1052;14238 P003.1038;14386 P003.1047;14478 P003.1039"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02378 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-240031) 33554432, degreeTerms% "02378 1;02379 \
    -1;11962 -1;13081 -1;12468 -1;13310 -1;13078 -1;13955 -1;13309 -1;14231 -1;13123 -1;13962 -1;1\
    3315 -1;14238 -1;13960 -1;14386 -1;14236 -1;14478 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02379 P003.1018;11962 P003.1053;12468 P003.1032;13078 P003.1044;13309 P003.1033;13081 P003.106\
    1;13310 P003.1034;13955 P003.1045;14231 P003.1035;13123 P003.1054;13315 P003.1036;13960 P003.1\
    046;14236 P003.1037;13962 P003.1052;14238 P003.1038;14386 P003.1047;14478 P003.1039"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05934 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-398861) 33554432, degreeTerms% "05934 1;05\
    940 -1;16496 -1;17266 -1;18573 -1;19365 -1;18581 -1;19372 -1;22626 -1;23191 -1;22408 -1;24\
    387 -1;26232 -1;26934 -1;26249 -1;26943 -1;30380 -1;30843 -1;24310 -1;24392 -1;26805 -1;26\
    949 -1;26806 -1;26950 -1;30798 -1;30847 -1;31685 -1;31725 -1;31824 -1;31887 -1;31830 -1;31\
    892 -1;31977 -1;32026 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05940 R003.1267;16496 R003.1210;17266 R003.1211;18573 R003.1212;19365 R003.1213;18581 R003.121\
    4;19372 R003.1215;22626 R003.1216;23191 R003.1217;22408 R003.1218;24387 R003.1219;26232 R003.1\
    220;26934 R003.1221;26249 R003.1222;26943 R003.1223;30380 R003.1224;30843 R003.1225;24310 R003\
    .1226;24392 R003.1227;26805 R003.1228;26949 R003.1229;26806 R003.1230;26950 R003.1231;30798 R0\
    03.1232;30847 R003.1233;31685 R003.1234;31725 R003.1235;31824 R003.1236;31887 R003.1237;31830 \
    R003.1238;31892 R003.1239;31977 R003.1240;32026 R003.1241"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06560
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06576


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05934 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1585245) 67108864, degreeTerms% "05934 1;05\
    939 -1;16500 -1;17266 -1;18592 -1;19365 -1;18593 -1;19372 -1;22637 -1;23191 -1;24303 -1;24\
    387 -1;26790 -1;26934 -1;26799 -1;26943 -1;30791 -1;30843 -1;22422 -1;24392 -1;26255 -1;26\
    949 -1;26257 -1;26950 -1;30383 -1;30847 -1;31688 -1;31725 -1;31833 -1;31887 -1;31834 -1;31\
    892 -1;31980 -1;32026 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05939 R003.1267;16500 R003.1268;17266 R003.1211;18592 R003.1244;19365 R003.1213;18593 R003.126\
    9;19372 R003.1215;22637 R003.1246;23191 R003.1217;24303 R003.1260;24387 R003.1219;26790 R003.1\
    248;26934 R003.1221;26799 R003.1262;26943 R003.1223;30791 R003.1250;30843 R003.1225;22422 R003\
    .1270;24392 R003.1227;26255 R003.1252;26949 R003.1229;26257 R003.1271;26950 R003.1231;30383 R0\
    03.1254;30847 R003.1233;31688 R003.1264;31725 R003.1235;31833 R003.1256;31887 R003.1237;31834 \
    R003.1266;31892 R003.1239;31980 R003.1258;32026 R003.1241"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05934 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-7131) 8388608, degreeTerms% "05934 1;05938 \
    -1;18379 -1;18573 -1;18592 -1;19365 -1;22510 -1;22626 -1;22637 -1;23191 -1;26034 -1;26232 \
    -1;26790 -1;26934 -1;30337 -1;30380 -1;30791 -1;30843 -1;26044 -1;26805 -1;26255 -1;26949 \
    -1;30343 -1;30798 -1;30383 -1;30847 -1;31758 -1;31824 -1;31833 -1;31887 -1;31923 -1;31977 \
    -1;31980 -1;32026 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05938 R003.1267;18379 R003.1279;18573 R003.1212;18592 R003.1244;19365 R003.1213;22510 R003.124\
    5;22626 R003.1216;22637 R003.1246;23191 R003.1217;26034 R004.1280;26232 R003.1220;26790 R003.1\
    248;26934 R003.1221;30337 R003.1249;30380 R003.1224;30791 R003.1250;30843 R003.1225;26044 R003\
    .1251;26805 R003.1228;26255 R003.1252;26949 R003.1229;30343 R003.1253;30798 R003.1232;30383 R0\
    03.1254;30847 R003.1233;31758 R003.1255;31824 R003.1236;31833 R003.1256;31887 R003.1237;31923 \
    R003.1257;31977 R003.1240;31980 R003.1258;32026 R003.1241"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05934 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-393863) 67108864, degreeTerms% "05934 1;05937 -\
    1;18383 -1;18581 -1;18593 -1;19372 -1;22510 -1;22626 -1;22637 -1;23191 -1;26040 -1;26249 -1;26\
    799 -1;26943 -1;30337 -1;30380 -1;30791 -1;30843 -1;26046 -1;26806 -1;26257 -1;26950 -1;30343 \
    -1;30798 -1;30383 -1;30847 -1;31763 -1;31830 -1;31834 -1;31892 -1;31923 -1;31977 -1;31980 -1;3\
    2026 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05937 R003.1267;18383 R003.1272;18581 R003.1214;18593 R003.1269;19372 R003.1215;22510 R003.124\
    5;22626 R003.1216;22637 R003.1246;23191 R003.1217;26040 R003.1261;26249 R003.1222;26799 R003.1\
    262;26943 R003.1223;30337 R003.1249;30380 R003.1224;30791 R003.1250;30843 R003.1225;26046 R003\
    .1273;26806 R003.1230;26257 R003.1271;26950 R003.1231;30343 R003.1253;30798 R003.1232;30383 R0\
    03.1254;30847 R003.1233;31763 R003.1265;31830 R003.1238;31834 R003.1266;31892 R003.1239;31923 \
    R003.1257;31977 R003.1240;31980 R003.1258;32026 R003.1241"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05934 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (42269) 16777216, degreeTerms% "05934 1;0593\
    6 -1;21968 -1;22408 -1;24303 -1;24387 -1;26034 -1;26232 -1;26790 -1;26934 -1;26040 -1;2624\
    9 -1;26799 -1;26943 -1;30337 -1;30380 -1;30791 -1;30843 -1;31644 -1;31685 -1;31688 -1;3172\
    5 -1;31758 -1;31824 -1;31833 -1;31887 -1;31763 -1;31830 -1;31834 -1;31892 -1;31923 -1;3197\
    7 -1;31980 -1;32026 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05936 R003.1267;21968 R003.1259;22408 R003.1218;24303 R003.1260;24387 R003.1219;26034 R004.128\
    0;26232 R003.1220;26790 R003.1248;26934 R003.1221;26040 R003.1261;26249 R003.1222;26799 R003.1\
    262;26943 R003.1223;30337 R003.1249;30380 R003.1224;30791 R003.1250;30843 R003.1225;31644 R003\
    .1263;31685 R003.1234;31688 R003.1264;31725 R003.1235;31758 R003.1255;31824 R003.1236;31833 R0\
    03.1256;31887 R003.1237;31763 R003.1265;31830 R003.1238;31834 R003.1266;31892 R003.1239;31923 \
    R003.1257;31977 R003.1240;31980 R003.1258;32026 R003.1241"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05934 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (207051) 33554432, degreeTerms% "05934 1;0593\
    5 -1;21976 -1;24310 -1;22422 -1;24392 -1;26044 -1;26805 -1;26255 -1;26949 -1;26046 -1;2680\
    6 -1;26257 -1;26950 -1;30343 -1;30798 -1;30383 -1;30847 -1;31644 -1;31685 -1;31688 -1;3172\
    5 -1;31758 -1;31824 -1;31833 -1;31887 -1;31763 -1;31830 -1;31834 -1;31892 -1;31923 -1;3197\
    7 -1;31980 -1;32026 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05935 R003.1267;21976 R003.1274;24310 R003.1226;22422 R003.1270;24392 R003.1227;26044 R003.125\
    1;26805 R003.1228;26255 R003.1252;26949 R003.1229;26046 R003.1273;26806 R003.1230;26257 R003.1\
    271;26950 R003.1231;30343 R003.1253;30798 R003.1232;30383 R003.1254;30847 R003.1233;31644 R003\
    .1263;31685 R003.1234;31688 R003.1264;31725 R003.1235;31758 R003.1255;31824 R003.1236;31833 R0\
    03.1256;31887 R003.1237;31763 R003.1265;31830 R003.1238;31834 R003.1266;31892 R003.1239;31923 \
    R003.1257;31977 R003.1240;31980 R003.1258;32026 R003.1241"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00698 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-2024929) 67108864, degreeTerms% "00698 1;00701 \
    -1;02341 -1;03462 -1;03298 -1;03678 -1;03405 -1;03743 -1;03658 -1;03772 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00701 P001.0480;02341 P003.1022;03298 P003.1019;03405 P003.1013;03658 P000.0281;03462 P003.102\
    3;03678 P003.1021;03743 P003.1016;03772 P003.1070"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00698 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-61751) 8388608, degreeTerms% "00698 1;00699 -1;\
    02417 -1;03462 -1;03365 -1;03678 -1;03455 -1;03743 -1;03673 -1;03772 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00699 P001.0480;02417 P003.1056;03365 P003.1020;03455 P003.1014;03673 P003.1015;03462 P003.102\
    3;03678 P003.1021;03743 P003.1016;03772 P003.1070"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00698 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1614055) 67108864, degreeTerms% "00698 1;00710 \
    -1;02300 -1;03298 -1;03365 -1;03678 -1;03294 -1;03658 -1;03673 -1;03772 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00710 P001.0480;02300 P003.1018;03294 P000.0174;03298 P003.1019;03658 P000.0281;03365 P003.102\
    0;03673 P003.1015;03678 P003.1021;03772 P003.1070"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00698 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-610675) 33554432, degreeTerms% "00698 1;00704 -\
    1;02332 -1;03405 -1;03455 -1;03743 -1;03294 -1;03658 -1;03673 -1;03772 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00704 P001.0480;02332 P003.1012;03294 P000.0174;03405 P003.1013;03658 P000.0281;03455 P003.101\
    4;03673 P003.1015;03743 P003.1016;03772 P003.1070"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02407 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (404869) 67108864, degreeTerms% "02407 1;0240\
    9 -1;05947 -1;06991 -1;09038 -1;09465 -1;09066 -1;09485 -1;12207 -1;12279 -1;13104 -1;1338\
    0 -1;14034 -1;14310 -1;14048 -1;14324 -1;14396 -1;14488 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02409 P003.1018;05947 R001.0379;06991 P003.1028;09038 P003.1042;09465 P003.1029;09066 P003.105\
    0;09485 P003.1030;12207 P003.1043;12279 P003.1031;13104 P003.1071;13380 P003.1036;14034 P003.1\
    046;14310 P003.1037;14048 P003.1052;14324 P003.1038;14396 P003.1047;14488 P003.1039"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02407 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (50091) 33554432, degreeTerms% "02407 1;0241\
    7 -1;04691 -1;06991 -1;06976 -1;09465 -1;06989 -1;09485 -1;09464 -1;12279 -1;12513 -1;1338\
    0 -1;13372 -1;14310 -1;13378 -1;14324 -1;14309 -1;14488 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02417 P003.1018;04691 P003.1024;06976 P003.1025;06989 P003.1026;09464 P003.1027;06991 P003.102\
    8;09465 P003.1029;09485 P003.1030;12279 P003.1031;12513 P003.1032;13372 P003.1033;13378 P003.1\
    034;14309 P003.1035;13380 P003.1036;14310 P003.1037;14324 P003.1038;14488 P003.1039"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02407 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (62493) 16777216, degreeTerms% "02407 1;0241\
    3 -1;05915 -1;09038 -1;06976 -1;09465 -1;09037 -1;12207 -1;09464 -1;12279 -1;13064 -1;1403\
    4 -1;13372 -1;14310 -1;14033 -1;14396 -1;14309 -1;14488 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02413 P003.1018;05915 P003.1060;06976 P003.1025;09037 P003.1041;09464 P003.1027;09038 P003.104\
    2;09465 P003.1029;12207 P003.1043;12279 P003.1031;13064 P003.1044;13372 P003.1033;14033 P003.1\
    045;14309 P003.1035;14034 P003.1046;14310 P003.1037;14396 P003.1047;14488 P003.1039"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02407 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-2339027) 67108864, degreeTerms% "02407 1;0\
    2410 -1;05944 -1;09066 -1;06989 -1;09485 -1;09037 -1;12207 -1;09464 -1;12279 -1;13100 -1;1\
    4048 -1;13378 -1;14324 -1;14033 -1;14396 -1;14309 -1;14488 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02410 P003.1018;05944 P003.1072;06989 P003.1026;09037 P003.1041;09464 P003.1027;09066 P003.105\
    0;09485 P003.1030;12207 P003.1043;12279 P003.1031;13100 P003.1061;13378 P003.1034;14033 P003.1\
    045;14309 P003.1035;14048 P003.1052;14324 P003.1038;14396 P003.1047;14488 P003.1039"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02407 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-3877) 8388608, degreeTerms% "02407 1;02408 -1;\
    12015 -1;13104 -1;12513 -1;13380 -1;13064 -1;14034 -1;13372 -1;14310 -1;13100 -1;14048 -1;1337\
    8 -1;14324 -1;14033 -1;14396 -1;14309 -1;14488 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02408 P003.1018;12015 P003.1053;12513 P003.1032;13064 P003.1044;13372 P003.1033;13100 P003.106\
    1;13378 P003.1034;14033 P003.1045;14309 P003.1035;13104 P003.1071;13380 P003.1036;14034 P003.1\
    046;14310 P003.1037;14048 P003.1052;14324 P003.1038;14396 P003.1047;14488 P003.1039"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02327 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-68495) 33554432, degreeTerms% "02327 1;02341 -\
    1;04660 -1;06908 -1;06839 -1;09392 -1;06885 -1;09429 -1;09384 -1;12252 -1;12488 -1;13285 -1;13\
    222 -1;14160 -1;13269 -1;14205 -1;14152 -1;14455 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02341 P003.1018;04660 P003.1024;06839 P003.1025;06885 P003.1026;09384 R003.1277;06908 P003.102\
    8;09392 P003.1029;09429 P003.1030;12252 R003.1278;12488 P003.1032;13222 P003.1033;13269 P003.1\
    034;14152 P003.1035;13285 P003.1036;14160 P003.1037;14205 P003.1038;14455 P003.1039"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02327 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (91199) 67108864, degreeTerms% "02327 1;0232\
    9 -1;05946 -1;06908 -1;08946 -1;09392 -1;08992 -1;09429 -1;12158 -1;12252 -1;13102 -1;1328\
    5 -1;13884 -1;14160 -1;13929 -1;14205 -1;14363 -1;14455 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02329 P003.1018;05946 P003.1059;06908 P003.1028;08946 P003.1042;09392 P003.1029;08992 P003.105\
    0;09429 P003.1030;12158 P003.1043;12252 R003.1278;13102 P003.1054;13285 P003.1036;13884 P003.1\
    046;14160 P003.1037;13929 P003.1052;14205 P003.1038;14363 P003.1047;14455 P003.1039"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06576
end
end

/- ENReplay.Batches.Degree.B0103 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows06592


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02327 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (7847) 33554432, degreeTerms% "02327 1;02336 -1;0\
    5891 -1;06839 -1;08946 -1;09392 -1;08938 -1;09384 -1;12158 -1;12252 -1;13036 -1;13222 -1;1388\
    4 -1;14160 -1;13876 -1;14152 -1;14363 -1;14455 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02336 P003.1018;05891 P003.1060;06839 P003.1025;08938 P003.1041;09384 R003.1277;08946 P003.104\
    2;09392 P003.1029;12158 P003.1043;12252 R003.1278;13036 P003.1044;13222 P003.1033;13876 P003.1\
    045;14152 P003.1035;13884 P003.1046;14160 P003.1037;14363 P003.1047;14455 P003.1039"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02327 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-339225) 33554432, degreeTerms% "02327 1;02332 -\
    1;05927 -1;06885 -1;08992 -1;09429 -1;08938 -1;09384 -1;12158 -1;12252 -1;13091 -1;13269 -1;13\
    929 -1;14205 -1;13876 -1;14152 -1;14363 -1;14455 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02332 P003.1018;05927 P003.1049;06885 P003.1026;08938 P003.1041;09384 R003.1277;08992 P003.105\
    0;09429 P003.1030;12158 P003.1043;12252 R003.1278;13091 P003.1061;13269 P003.1034;13876 P003.1\
    045;14152 P003.1035;13929 P003.1052;14205 P003.1038;14363 P003.1047;14455 P003.1039"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02327 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-659091) 67108864, degreeTerms% "02327 1;02328 -\
    1;11996 -1;12488 -1;13102 -1;13285 -1;13036 -1;13222 -1;13884 -1;14160 -1;13091 -1;13269 -1;13\
    929 -1;14205 -1;13876 -1;14152 -1;14363 -1;14455 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02328 P003.1018;11996 P003.1053;12488 P003.1032;13036 P003.1044;13222 P003.1033;13091 P003.106\
    1;13269 P003.1034;13876 P003.1045;14152 P003.1035;13102 P003.1054;13285 P003.1036;13884 P003.1\
    046;14160 P003.1037;13929 P003.1052;14205 P003.1038;14363 P003.1047;14455 P003.1039"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05941 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (104797) 33554432, degreeTerms% "05941 1;0594\
    7 -1;16497 -1;17267 -1;18574 -1;19366 -1;18582 -1;19373 -1;22627 -1;23192 -1;22412 -1;2438\
    9 -1;26235 -1;26937 -1;26252 -1;26946 -1;30381 -1;30844 -1;24321 -1;24405 -1;26823 -1;2696\
    7 -1;26828 -1;26972 -1;30815 -1;30860 -1;31686 -1;31726 -1;31825 -1;31888 -1;31831 -1;3189\
    3 -1;31978 -1;32027 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05947 R003.1267;16497 R003.1210;17267 R003.1211;18574 R003.1212;19366 R003.1213;18582 R003.121\
    4;19373 R003.1215;22627 R003.1216;23192 R003.1217;22412 R003.1218;24389 R003.1219;26235 R003.1\
    220;26937 R003.1221;26252 R003.1222;26946 R003.1223;30381 R003.1224;30844 R003.1225;24321 R003\
    .1226;24405 R003.1227;26823 R003.1228;26967 R003.1229;26828 R003.1230;26972 R003.1231;30815 R0\
    03.1232;30860 R003.1233;31686 R003.1234;31726 R003.1235;31825 R003.1236;31888 R003.1237;31831 \
    R003.1238;31893 R003.1239;31978 R003.1240;32027 R003.1241"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05941 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (267825) 33554432, degreeTerms% "05941 1;0594\
    6 -1;16506 -1;17267 -1;18600 -1;19366 -1;18604 -1;19373 -1;22644 -1;23192 -1;24307 -1;2438\
    9 -1;26793 -1;26937 -1;26802 -1;26946 -1;30795 -1;30844 -1;22433 -1;24405 -1;26265 -1;2696\
    7 -1;26274 -1;26972 -1;30392 -1;30860 -1;31694 -1;31726 -1;31840 -1;31888 -1;31843 -1;3189\
    3 -1;31986 -1;32027 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05946 R003.1267;16506 R003.1268;17267 R003.1211;18600 R003.1244;19366 R003.1213;18604 R003.126\
    9;19373 R003.1215;22644 R003.1246;23192 R003.1217;24307 R003.1260;24389 R003.1219;26793 R003.1\
    248;26937 R003.1221;26802 R003.1262;26946 R003.1223;30795 R003.1250;30844 R003.1225;22433 R003\
    .1270;24405 R003.1227;26265 R003.1252;26967 R003.1229;26274 R003.1271;26972 R003.1231;30392 R0\
    03.1254;30860 R003.1233;31694 R003.1264;31726 R003.1235;31840 R003.1256;31888 R003.1237;31843 \
    R003.1266;31893 R003.1239;31986 R003.1258;32027 R003.1241"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05941 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-59299) 33554432, degreeTerms% "05941 1;0594\
    5 -1;18376 -1;18574 -1;18600 -1;19366 -1;22511 -1;22627 -1;22644 -1;23192 -1;26033 -1;2623\
    5 -1;26793 -1;26937 -1;30341 -1;30381 -1;30795 -1;30844 -1;26050 -1;26823 -1;26265 -1;2696\
    7 -1;30354 -1;30815 -1;30392 -1;30860 -1;31759 -1;31825 -1;31840 -1;31888 -1;31924 -1;3197\
    8 -1;31986 -1;32027 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05945 R003.1267;18376 R004.1282;18574 R003.1212;18600 R003.1244;19366 R003.1213;22511 R003.124\
    5;22627 R003.1216;22644 R003.1246;23192 R003.1217;26033 R004.1280;26235 R003.1220;26793 R003.1\
    248;26937 R003.1221;30341 R003.1249;30381 R003.1224;30795 R003.1250;30844 R003.1225;26050 R004\
    .1283;26823 R003.1228;26265 R003.1252;26967 R003.1229;30354 R003.1253;30815 R003.1232;30392 R0\
    03.1254;30860 R003.1233;31759 R003.1255;31825 R003.1236;31840 R003.1256;31888 R003.1237;31924 \
    R003.1257;31978 R003.1240;31986 R003.1258;32027 R003.1241"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05941 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-770493) 67108864, degreeTerms% "05941 1;05944 -\
    1;18382 -1;18582 -1;18604 -1;19373 -1;22511 -1;22627 -1;22644 -1;23192 -1;26041 -1;26252 -1;26\
    802 -1;26946 -1;30341 -1;30381 -1;30795 -1;30844 -1;26058 -1;26828 -1;26274 -1;26972 -1;30354 \
    -1;30815 -1;30392 -1;30860 -1;31764 -1;31831 -1;31843 -1;31893 -1;31924 -1;31978 -1;31986 -1;3\
    2027 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05944 R003.1267;18382 R004.1298;18582 R003.1214;18604 R003.1269;19373 R003.1215;22511 R003.124\
    5;22627 R003.1216;22644 R003.1246;23192 R003.1217;26041 R004.1281;26252 R003.1222;26802 R003.1\
    262;26946 R003.1223;30341 R003.1249;30381 R003.1224;30795 R003.1250;30844 R003.1225;26058 R003\
    .1273;26828 R003.1230;26274 R003.1271;26972 R003.1231;30354 R003.1253;30815 R003.1232;30392 R0\
    03.1254;30860 R003.1233;31764 R003.1265;31831 R003.1238;31843 R003.1266;31893 R003.1239;31924 \
    R003.1257;31978 R003.1240;31986 R003.1258;32027 R003.1241"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05941 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1425355) 67108864, degreeTerms% "05941 1;05\
    943 -1;21972 -1;22412 -1;24307 -1;24389 -1;26033 -1;26235 -1;26793 -1;26937 -1;26041 -1;26\
    252 -1;26802 -1;26946 -1;30341 -1;30381 -1;30795 -1;30844 -1;31645 -1;31686 -1;31694 -1;31\
    726 -1;31759 -1;31825 -1;31840 -1;31888 -1;31764 -1;31831 -1;31843 -1;31893 -1;31924 -1;31\
    978 -1;31986 -1;32027 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05943 R003.1267;21972 R003.1259;22412 R003.1218;24307 R003.1260;24389 R003.1219;26033 R004.128\
    0;26235 R003.1220;26793 R003.1248;26937 R003.1221;26041 R004.1281;26252 R003.1222;26802 R003.1\
    262;26946 R003.1223;30341 R003.1249;30381 R003.1224;30795 R003.1250;30844 R003.1225;31645 R003\
    .1263;31686 R003.1234;31694 R003.1264;31726 R003.1235;31759 R003.1255;31825 R003.1236;31840 R0\
    03.1256;31888 R003.1237;31764 R003.1265;31831 R003.1238;31843 R003.1266;31893 R003.1239;31924 \
    R003.1257;31978 R003.1240;31986 R003.1258;32027 R003.1241"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05941 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-364559) 67108864, degreeTerms% "05941 1;05942 -\
    1;21987 -1;24321 -1;22433 -1;24405 -1;26050 -1;26823 -1;26265 -1;26967 -1;26058 -1;26828 -1;26\
    274 -1;26972 -1;30354 -1;30815 -1;30392 -1;30860 -1;31645 -1;31686 -1;31694 -1;31726 -1;31759 \
    -1;31825 -1;31840 -1;31888 -1;31764 -1;31831 -1;31843 -1;31893 -1;31924 -1;31978 -1;31986 -1;3\
    2027 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05942 R003.1267;21987 R003.1274;24321 R003.1226;22433 R003.1270;24405 R003.1227;26050 R004.128\
    3;26823 R003.1228;26265 R003.1252;26967 R003.1229;26058 R003.1273;26828 R003.1230;26274 R003.1\
    271;26972 R003.1231;30354 R003.1253;30815 R003.1232;30392 R003.1254;30860 R003.1233;31645 R003\
    .1263;31686 R003.1234;31694 R003.1264;31726 R003.1235;31759 R003.1255;31825 R003.1236;31840 R0\
    03.1256;31888 R003.1237;31764 R003.1265;31831 R003.1238;31843 R003.1266;31893 R003.1239;31924 \
    R003.1257;31978 R003.1240;31986 R003.1258;32027 R003.1241"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02364 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1258147) 33554432, degreeTerms% "02364 1;02370 \
    -1;04672 -1;06945 -1;06944 -2;09442 -2;09441 -1;12264 -1;12447 -1;13291 -1;13290 -2;14212 -2;1\
    4211 -1;14468 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02370 P003.1018;04672 P003.1024;06944 P003.1025;06944 P003.1026;09441 R003.1277;06945 P003.102\
    8;09442 P003.1029;09442 P003.1030;12264 R003.1278;12447 P003.1032;13290 P003.1033;13290 P003.1\
    034;14211 P003.1035;13291 P003.1036;14212 P003.1037;14212 P003.1038;14468 P003.1039"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02364 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1224141) 33554432, degreeTerms% "02364 1;0\
    2366 -1;05952 -1;06945 -1;09006 -2;09442 -2;12184 -1;12264 -1;13108 -1;13291 -1;13936 -2;1\
    4212 -2;14376 -1;14468 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02366 P003.1018;05952 P003.1059;06945 P003.1028;09006 P003.1042;09442 P003.1029;09006 P003.105\
    0;09442 P003.1030;12184 P003.1043;12264 R003.1278;13108 P003.1054;13291 P003.1036;13936 P003.1\
    046;14212 P003.1037;13936 P003.1052;14212 P003.1038;14376 P003.1047;14468 P003.1039"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02364 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-637119) 67108864, degreeTerms% "02364 1;02367 \
    -1;05951 -1;06944 -1;09006 -1;09442 -1;09005 -1;09441 -1;12184 -1;12264 -1;13107 -1;13290 -1;1\
    3936 -1;14212 -1;13935 -1;14211 -1;14376 -1;14468 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02367 P003.1057;05951 P003.1040;06944 P003.1025;09005 P003.1041;09441 R003.1277;09006 P003.104\
    2;09442 P003.1029;12184 P003.1043;12264 R003.1278;13107 P003.1058;13290 P003.1033;13935 P003.1\
    045;14211 P003.1035;13936 P003.1046;14212 P003.1037;14376 P003.1047;14468 P003.1039"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-637119) 67108864, degreeTerms% "02364 1;02367 \
    -1;05951 -1;06944 -1;09006 -1;09442 -1;09005 -1;09441 -1;12184 -1;12264 -1;13107 -1;13290 -1;1\
    3936 -1;14212 -1;13935 -1;14211 -1;14376 -1;14468 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02364 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-277601) 67108864, degreeTerms% "02364 1;02365 \
    -1;11945 -1;12447 -1;13108 -1;13291 -1;13107 -2;13290 -2;13936 -2;14212 -2;13935 -1;14211 -1;1\
    4376 -1;14468 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02365 P003.1018;11945 P003.1053;12447 P003.1032;13107 P003.1058;13290 P003.1033;13107 P003.105\
    1;13290 P003.1034;13935 P003.1045;14211 P003.1035;13108 P003.1054;13291 P003.1036;13936 P003.1\
    046;14212 P003.1037;13936 P003.1052;14212 P003.1038;14376 P003.1047;14468 P003.1039"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05948 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-198399) 16777216, degreeTerms% "05948 1;05953 \
    -1;16498 -1;17273 -1;18591 -2;19375 -2;22636 -1;23194 -1;22419 -1;24390 -1;26254 -2;26947 -2;3\
    0382 -1;30845 -1;24313 -1;24406 -1;26829 -2;26973 -2;30816 -1;30861 -1;31687 -1;31727 -1;3183\
    2 -2;31894 -2;31979 -1;32028 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05953 R003.1267;16498 R003.1210;17273 R003.1211;18591 R003.1212;19375 R003.1213;18591 R003.121\
    4;19375 R003.1215;22636 R003.1216;23194 R003.1217;22419 R003.1218;24390 R003.1219;26254 R003.1\
    220;26947 R003.1221;26254 R003.1222;26947 R003.1223;30382 R003.1224;30845 R003.1225;24313 R003\
    .1226;24406 R003.1227;26829 R003.1228;26973 R003.1229;26829 R003.1230;26973 R003.1231;30816 R0\
    03.1232;30861 R003.1233;31687 R003.1234;31727 R003.1235;31832 R003.1236;31894 R003.1237;31832 \
    R003.1238;31894 R003.1239;31979 R003.1240;32028 R003.1241"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05948 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-145485) 8388608, degreeTerms% "05948 1;05952 -\
    1;16507 -1;17273 -1;18606 -2;19375 -2;22647 -1;23194 -1;24308 -1;24390 -1;26803 -2;26947 -2;30\
    796 -1;30845 -1;22424 -1;24406 -1;26267 -2;26973 -2;30393 -1;30861 -1;31695 -1;31727 -1;31844 \
    -2;31894 -2;31987 -1;32028 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05952 R003.1267;16507 R003.1268;17273 R003.1211;18606 R003.1244;19375 R003.1213;18606 R003.126\
    9;19375 R003.1215;22647 R003.1246;23194 R003.1217;24308 R003.1260;24390 R003.1219;26803 R003.1\
    248;26947 R003.1221;26803 R003.1262;26947 R003.1223;30796 R003.1250;30845 R003.1225;22424 R003\
    .1270;24406 R003.1227;26267 R003.1252;26973 R003.1229;26267 R003.1271;26973 R003.1231;30393 R0\
    03.1254;30861 R003.1233;31695 R003.1264;31727 R003.1235;31844 R003.1256;31894 R003.1237;31844 \
    R003.1266;31894 R003.1239;31987 R003.1258;32028 R003.1241"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06592
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06608


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05948 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (142211) 33554432, degreeTerms% "05948 1;0595\
    1 -1;18384 -1;18591 -1;18606 -1;19375 -1;22514 -1;22636 -1;22647 -1;23194 -1;26043 -1;2625\
    4 -1;26803 -1;26947 -1;30342 -1;30382 -1;30796 -1;30845 -1;26052 -1;26829 -1;26267 -1;2697\
    3 -1;30355 -1;30816 -1;30393 -1;30861 -1;31765 -1;31832 -1;31844 -1;31894 -1;31925 -1;3197\
    9 -1;31987 -1;32028 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05951 R003.1275;18384 R003.1243;18591 R003.1212;18606 R003.1244;19375 R003.1213;22514 R003.124\
    5;22636 R003.1216;22647 R003.1246;23194 R003.1217;26043 R003.1247;26254 R003.1220;26803 R003.1\
    248;26947 R003.1221;30342 R003.1249;30382 R003.1224;30796 R003.1250;30845 R003.1225;26052 R003\
    .1251;26829 R003.1228;26267 R003.1252;26973 R003.1229;30355 R003.1253;30816 R003.1232;30393 R0\
    03.1254;30861 R003.1233;31765 R003.1255;31832 R003.1236;31844 R003.1256;31894 R003.1237;31925 \
    R003.1257;31979 R003.1240;31987 R003.1258;32028 R003.1241"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (142211) 33554432, degreeTerms% "05948 1;0595\
    1 -1;18384 -1;18591 -1;18606 -1;19375 -1;22514 -1;22636 -1;22647 -1;23194 -1;26043 -1;2625\
    4 -1;26803 -1;26947 -1;30342 -1;30382 -1;30796 -1;30845 -1;26052 -1;26829 -1;26267 -1;2697\
    3 -1;30355 -1;30816 -1;30393 -1;30861 -1;31765 -1;31832 -1;31844 -1;31894 -1;31925 -1;3197\
    9 -1;31987 -1;32028 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05948 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1121305) 67108864, degreeTerms% "05948 1;05950 \
    -1;21973 -1;22419 -1;24308 -1;24390 -1;26043 -2;26254 -2;26803 -2;26947 -2;30342 -1;30382 -1;3\
    0796 -1;30845 -1;31646 -1;31687 -1;31695 -1;31727 -1;31765 -2;31832 -2;31844 -2;31894 -2;3192\
    5 -1;31979 -1;31987 -1;32028 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05950 R003.1267;21973 R003.1259;22419 R003.1218;24308 R003.1260;24390 R003.1219;26043 R003.124\
    7;26254 R003.1220;26803 R003.1248;26947 R003.1221;26043 R003.1261;26254 R003.1222;26803 R003.1\
    262;26947 R003.1223;30342 R003.1249;30382 R003.1224;30796 R003.1250;30845 R003.1225;31646 R003\
    .1263;31687 R003.1234;31695 R003.1264;31727 R003.1235;31765 R003.1255;31832 R003.1236;31844 R0\
    03.1256;31894 R003.1237;31765 R003.1265;31832 R003.1238;31844 R003.1266;31894 R003.1239;31925 \
    R003.1257;31979 R003.1240;31987 R003.1258;32028 R003.1241"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05948 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1197099) 67108864, degreeTerms% "05948 1;05949 \
    -1;21978 -1;24313 -1;22424 -1;24406 -1;26052 -2;26829 -2;26267 -2;26973 -2;30355 -1;30816 -1;3\
    0393 -1;30861 -1;31646 -1;31687 -1;31695 -1;31727 -1;31765 -2;31832 -2;31844 -2;31894 -2;3192\
    5 -1;31979 -1;31987 -1;32028 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05949 R003.1267;21978 R003.1274;24313 R003.1226;22424 R003.1270;24406 R003.1227;26052 R003.125\
    1;26829 R003.1228;26267 R003.1252;26973 R003.1229;26052 R003.1273;26829 R003.1230;26267 R003.1\
    271;26973 R003.1231;30355 R003.1253;30816 R003.1232;30393 R003.1254;30861 R003.1233;31646 R003\
    .1263;31687 R003.1234;31695 R003.1264;31727 R003.1235;31765 R003.1255;31832 R003.1236;31844 R0\
    03.1256;31894 R003.1237;31765 R003.1265;31832 R003.1238;31844 R003.1266;31894 R003.1239;31925 \
    R003.1257;31979 R003.1240;31987 R003.1258;32028 R003.1241"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05954 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-874179) 67108864, degreeTerms% "05954 1;05957 -\
    1;16501 -1;17274 -1;18594 -2;19376 -2;22638 -1;23195 -1;22420 -1;24393 -2;26256 -2;26951 -4;30\
    384 -1;30848 -2;24309 -1;26807 -2;30799 -1;31689 -1;31728 -1;31835 -2;31895 -2;31981 -1;32029 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05957 R003.1209;16501 R003.1210;17274 R003.1211;18594 R003.1212;19376 R003.1213;18594 R003.121\
    4;19376 R003.1215;22638 R003.1216;23195 R003.1217;22420 R003.1218;24393 R003.1219;26256 R003.1\
    220;26951 R003.1221;26256 R003.1222;26951 R003.1223;30384 R003.1224;30848 R003.1225;24309 R003\
    .1226;24393 R003.1227;26807 R003.1228;26951 R003.1229;26807 R003.1230;26951 R003.1231;30799 R0\
    03.1232;30848 R003.1233;31689 R003.1234;31728 R003.1235;31835 R003.1236;31895 R003.1237;31835 \
    R003.1238;31895 R003.1239;31981 R003.1240;32029 R003.1241"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05954 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-874179) 67108864, degreeTerms% "05954 1;05957 -\
    1;16501 -1;17274 -1;18594 -2;19376 -2;22638 -1;23195 -1;24309 -1;24393 -2;26807 -2;26951 -4;30\
    799 -1;30848 -2;22420 -1;26256 -2;30384 -1;31689 -1;31728 -1;31835 -2;31895 -2;31981 -1;32029 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05957 R003.1209;16501 R003.1210;17274 R003.1211;18594 R003.1212;19376 R003.1213;18594 R003.121\
    4;19376 R003.1215;22638 R003.1216;23195 R003.1217;22420 R003.1218;24393 R003.1219;26256 R003.1\
    220;26951 R003.1221;26256 R003.1222;26951 R003.1223;30384 R003.1224;30848 R003.1225;24309 R003\
    .1226;24393 R003.1227;26807 R003.1228;26951 R003.1229;26807 R003.1230;26951 R003.1231;30799 R0\
    03.1232;30848 R003.1233;31689 R003.1234;31728 R003.1235;31835 R003.1236;31895 R003.1237;31835 \
    R003.1238;31895 R003.1239;31981 R003.1240;32029 R003.1241"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05954 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1632417) 67108864, degreeTerms% "05954 1;05956 \
    -1;18385 -1;18594 -2;19376 -1;22515 -1;22638 -2;23195 -1;26045 -2;26256 -2;26807 -2;26951 -2;3\
    0344 -2;30384 -2;30799 -2;30848 -2;31766 -1;31835 -2;31895 -1;31926 -1;31981 -2;32029 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05956 R003.1242;18385 R003.1243;18594 R003.1212;18594 R003.1244;19376 R003.1213;22515 R003.124\
    5;22638 R003.1216;22638 R003.1246;23195 R003.1217;26045 R003.1247;26256 R003.1220;26807 R003.1\
    248;26951 R003.1221;30344 R003.1249;30384 R003.1224;30799 R003.1250;30848 R003.1225;26045 R003\
    .1251;26807 R003.1228;26256 R003.1252;26951 R003.1229;30344 R003.1253;30799 R003.1232;30384 R0\
    03.1254;30848 R003.1233;31766 R003.1255;31835 R003.1236;31835 R003.1256;31895 R003.1237;31926 \
    R003.1257;31981 R003.1240;31981 R003.1258;32029 R003.1241"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1632417) 67108864, degreeTerms% "05954 1;05956 \
    -1;18385 -1;18594 -2;19376 -1;22515 -1;22638 -2;23195 -1;26045 -2;26256 -2;26807 -2;26951 -2;3\
    0344 -2;30384 -2;30799 -2;30848 -2;31766 -1;31835 -2;31895 -1;31926 -1;31981 -2;32029 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05954 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-392173) 67108864, degreeTerms% "05954 1;05955 -\
    1;21974 -1;22420 -1;24309 -1;24393 -1;26045 -2;26256 -2;26807 -2;26951 -2;30344 -1;30384 -1;30\
    799 -1;30848 -1;31647 -1;31689 -2;31728 -1;31766 -2;31835 -4;31895 -2;31926 -1;31981 -2;32029 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05955 R003.1209;21974 R003.1259;22420 R003.1218;24309 R003.1260;24393 R003.1219;26045 R003.124\
    7;26256 R003.1220;26807 R003.1248;26951 R003.1221;26045 R003.1261;26256 R003.1222;26807 R003.1\
    262;26951 R003.1223;30344 R003.1249;30384 R003.1224;30799 R003.1250;30848 R003.1225;31647 R003\
    .1263;31689 R003.1234;31689 R003.1264;31728 R003.1235;31766 R003.1255;31835 R003.1236;31835 R0\
    03.1256;31895 R003.1237;31766 R003.1265;31835 R003.1238;31835 R003.1266;31895 R003.1239;31926 \
    R003.1257;31981 R003.1240;31981 R003.1258;32029 R003.1241"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05954 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-392173) 67108864, degreeTerms% "05954 1;05955 -\
    1;21974 -1;24309 -1;22420 -1;24393 -1;26045 -2;26807 -2;26256 -2;26951 -2;30344 -1;30799 -1;30\
    384 -1;30848 -1;31647 -1;31689 -2;31728 -1;31766 -2;31835 -4;31895 -2;31926 -1;31981 -2;32029 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05955 R003.1209;21974 R003.1259;22420 R003.1218;24309 R003.1260;24393 R003.1219;26045 R003.124\
    7;26256 R003.1220;26807 R003.1248;26951 R003.1221;26045 R003.1261;26256 R003.1222;26807 R003.1\
    262;26951 R003.1223;30344 R003.1249;30384 R003.1224;30799 R003.1250;30848 R003.1225;31647 R003\
    .1263;31689 R003.1234;31689 R003.1264;31728 R003.1235;31766 R003.1255;31835 R003.1236;31835 R0\
    03.1256;31895 R003.1237;31766 R003.1265;31835 R003.1238;31835 R003.1266;31895 R003.1239;31926 \
    R003.1257;31981 R003.1240;31981 R003.1258;32029 R003.1241"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02375 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-731583) 67108864, degreeTerms% "02375 1;02385 \
    -1;04681 -1;06964 -1;06950 -2;09453 -2;09446 -1;12268 -1;12467 -1;13316 -1;13308 -2;14237 -2;1\
    4230 -1;14477 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02385 P003.1018;04681 P003.1024;06950 P003.1025;06950 P003.1026;09446 R003.1277;06964 P003.102\
    8;09453 P003.1029;09453 P003.1030;12268 R003.1278;12467 P003.1032;13308 P003.1033;13308 P003.1\
    034;14230 P003.1035;13316 P003.1036;14237 P003.1037;14237 P003.1038;14477 P003.1039"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02375 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2609105) 67108864, degreeTerms% "02375 1;0\
    2377 -1;05962 -1;06964 -1;09018 -2;09453 -2;12189 -1;12268 -1;13124 -1;13316 -1;13961 -2;1\
    4237 -2;14385 -1;14477 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02377 P003.1018;05962 P003.1059;06964 P003.1028;09018 P003.1042;09453 P003.1029;09018 P003.105\
    0;09453 P003.1030;12189 P003.1043;12268 R003.1278;13124 P003.1054;13316 P003.1036;13961 P003.1\
    046;14237 P003.1037;13961 P003.1052;14237 P003.1038;14385 P003.1047;14477 P003.1039"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02375 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-217417) 33554432, degreeTerms% "02375 1;02380 \
    -1;05937 -1;06950 -1;09018 -1;09453 -1;09011 -1;09446 -1;12189 -1;12268 -1;13077 -1;13308 -1;1\
    3961 -1;14237 -1;13954 -1;14230 -1;14385 -1;14477 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02380 P003.1057;05937 P003.1060;06950 P003.1025;09011 P003.1041;09446 R003.1277;09018 P003.104\
    2;09453 P003.1029;12189 P003.1043;12268 R003.1278;13077 P003.1044;13308 P003.1033;13954 P003.1\
    045;14230 P003.1035;13961 P003.1046;14237 P003.1037;14385 P003.1047;14477 P003.1039"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-217417) 33554432, degreeTerms% "02375 1;02380 \
    -1;05937 -1;06950 -1;09018 -1;09453 -1;09011 -1;09446 -1;12189 -1;12268 -1;13077 -1;13308 -1;1\
    3961 -1;14237 -1;13954 -1;14230 -1;14385 -1;14477 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02375 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (14117) 16777216, degreeTerms% "02375 1;0237\
    6 -1;11961 -1;12467 -1;13124 -1;13316 -1;13077 -2;13308 -2;13961 -2;14237 -2;13954 -1;1423\
    0 -1;14385 -1;14477 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02376 P003.1018;11961 P003.1053;12467 P003.1032;13077 P003.1044;13308 P003.1033;13077 P003.106\
    1;13308 P003.1034;13954 P003.1045;14230 P003.1035;13124 P003.1054;13316 P003.1036;13961 P003.1\
    046;14237 P003.1037;13961 P003.1052;14237 P003.1038;14385 P003.1047;14477 P003.1039"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05958 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-779831) 67108864, degreeTerms% "05958 1;05963 \
    -1;16502 -1;17275 -1;18595 -2;19377 -2;22639 -1;23196 -1;22423 -1;24395 -1;26259 -2;26954 -2;3\
    0385 -1;30849 -1;24317 -1;24408 -1;26832 -2;26976 -2;30819 -1;30863 -1;31690 -1;31729 -1;3183\
    6 -2;31896 -2;31982 -1;32030 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05963 R003.1267;16502 R003.1210;17275 R003.1211;18595 R003.1212;19377 R003.1213;18595 R003.121\
    4;19377 R003.1215;22639 R003.1216;23196 R003.1217;22423 R003.1218;24395 R003.1219;26259 R003.1\
    220;26954 R003.1221;26259 R003.1222;26954 R003.1223;30385 R003.1224;30849 R003.1225;24317 R003\
    .1226;24408 R003.1227;26832 R003.1228;26976 R003.1229;26832 R003.1230;26976 R003.1231;30819 R0\
    03.1232;30863 R003.1233;31690 R003.1234;31729 R003.1235;31836 R003.1236;31896 R003.1237;31836 \
    R003.1238;31896 R003.1239;31982 R003.1240;32030 R003.1241"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06608
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06624


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05958 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (36885) 67108864, degreeTerms% "05958 1;0596\
    2 -1;16508 -1;17275 -1;18607 -2;19377 -2;22648 -1;23196 -1;24312 -1;24395 -1;26810 -2;2695\
    4 -2;30802 -1;30849 -1;22427 -1;24408 -1;26270 -2;26976 -2;30395 -1;30863 -1;31696 -1;3172\
    9 -1;31845 -2;31896 -2;31988 -1;32030 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05962 R003.1267;16508 R003.1268;17275 R003.1211;18607 R003.1244;19377 R003.1213;18607 R003.126\
    9;19377 R003.1215;22648 R003.1246;23196 R003.1217;24312 R003.1260;24395 R003.1219;26810 R003.1\
    248;26954 R003.1221;26810 R003.1262;26954 R003.1223;30802 R003.1250;30849 R003.1225;22427 R003\
    .1270;24408 R003.1227;26270 R003.1252;26976 R003.1229;26270 R003.1271;26976 R003.1231;30395 R0\
    03.1254;30863 R003.1233;31696 R003.1264;31729 R003.1235;31845 R003.1256;31896 R003.1237;31845 \
    R003.1266;31896 R003.1239;31988 R003.1258;32030 R003.1241"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05958 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (6603) 33554432, degreeTerms% "05958 1;05961 \
    -1;18383 -1;18595 -1;18607 -1;19377 -1;22516 -1;22639 -1;22648 -1;23196 -1;26046 -1;26259 \
    -1;26810 -1;26954 -1;30347 -1;30385 -1;30802 -1;30849 -1;26055 -1;26832 -1;26270 -1;26976 \
    -1;30358 -1;30819 -1;30395 -1;30863 -1;31767 -1;31836 -1;31845 -1;31896 -1;31927 -1;31982 \
    -1;31988 -1;32030 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05961 R003.1275;18383 R004.1282;18595 R003.1212;18607 R003.1244;19377 R003.1213;22516 R003.124\
    5;22639 R003.1216;22648 R003.1246;23196 R003.1217;26046 R004.1280;26259 R003.1220;26810 R003.1\
    248;26954 R003.1221;30347 R003.1249;30385 R003.1224;30802 R003.1250;30849 R003.1225;26055 R003\
    .1251;26832 R003.1228;26270 R003.1252;26976 R003.1229;30358 R003.1253;30819 R003.1232;30395 R0\
    03.1254;30863 R003.1233;31767 R003.1255;31836 R003.1236;31845 R003.1256;31896 R003.1237;31927 \
    R003.1257;31982 R003.1240;31988 R003.1258;32030 R003.1241"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (6603) 33554432, degreeTerms% "05958 1;05961 \
    -1;18383 -1;18595 -1;18607 -1;19377 -1;22516 -1;22639 -1;22648 -1;23196 -1;26046 -1;26259 \
    -1;26810 -1;26954 -1;30347 -1;30385 -1;30802 -1;30849 -1;26055 -1;26832 -1;26270 -1;26976 \
    -1;30358 -1;30819 -1;30395 -1;30863 -1;31767 -1;31836 -1;31845 -1;31896 -1;31927 -1;31982 \
    -1;31988 -1;32030 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05958 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-547315) 16777216, degreeTerms% "05958 1;05960 -\
    1;21977 -1;22423 -1;24312 -1;24395 -1;26046 -2;26259 -2;26810 -2;26954 -2;30347 -1;30385 -1;30\
    802 -1;30849 -1;31648 -1;31690 -1;31696 -1;31729 -1;31767 -2;31836 -2;31845 -2;31896 -2;31927 \
    -1;31982 -1;31988 -1;32030 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05960 R003.1267;21977 R003.1259;22423 R003.1218;24312 R003.1260;24395 R003.1219;26046 R004.128\
    0;26259 R003.1220;26810 R003.1248;26954 R003.1221;26046 R004.1281;26259 R003.1222;26810 R003.1\
    262;26954 R003.1223;30347 R003.1249;30385 R003.1224;30802 R003.1250;30849 R003.1225;31648 R003\
    .1263;31690 R003.1234;31696 R003.1264;31729 R003.1235;31767 R003.1255;31836 R003.1236;31845 R0\
    03.1256;31896 R003.1237;31767 R003.1265;31836 R003.1238;31845 R003.1266;31896 R003.1239;31927 \
    R003.1257;31982 R003.1240;31988 R003.1258;32030 R003.1241"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05958 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1119467) 67108864, degreeTerms% "05958 1;05959 \
    -1;21981 -1;24317 -1;22427 -1;24408 -1;26055 -2;26832 -2;26270 -2;26976 -2;30358 -1;30819 -1;3\
    0395 -1;30863 -1;31648 -1;31690 -1;31696 -1;31729 -1;31767 -2;31836 -2;31845 -2;31896 -2;3192\
    7 -1;31982 -1;31988 -1;32030 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05959 R003.1267;21981 R003.1274;24317 R003.1226;22427 R003.1270;24408 R003.1227;26055 R003.125\
    1;26832 R003.1228;26270 R003.1252;26976 R003.1229;26055 R003.1273;26832 R003.1230;26270 R003.1\
    271;26976 R003.1231;30358 R003.1253;30819 R003.1232;30395 R003.1254;30863 R003.1233;31648 R003\
    .1263;31690 R003.1234;31696 R003.1264;31729 R003.1235;31767 R003.1255;31836 R003.1236;31845 R0\
    03.1256;31896 R003.1237;31767 R003.1265;31836 R003.1238;31845 R003.1266;31896 R003.1239;31927 \
    R003.1257;31982 R003.1240;31988 R003.1258;32030 R003.1241"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00681 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-2869993) 67108864, degreeTerms% "00681 1;00682 \
    -1;02401 -1;03519 -1;03347 -2;03712 -2;03646 -1;03762 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00682 P001.0602;02401 P003.1022;03347 P003.1019;03347 P003.1013;03646 P000.0281;03519 P003.102\
    3;03712 P003.1021;03712 P003.1016;03762 R004.1299"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2869993) 67108864, degreeTerms% "00681 1;00682 \
    -1;02401 -1;03519 -1;03347 -2;03712 -2;03646 -1;03762 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00681 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-503215) 67108864, degreeTerms% "00681 1;00686 -\
    1;02282 -1;03347 -2;03712 -1;03280 -1;03646 -2;03762 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00686 P003.1066;02282 P003.1018;03280 P000.0174;03347 P003.1019;03646 P000.0281;03347 P003.102\
    0;03646 R004.1300;03712 P003.1021;03762 R004.1299"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-503215) 67108864, degreeTerms% "00681 1;00686 -\
    1;02282 -1;03347 -2;03712 -1;03280 -1;03646 -2;03762 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02391 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-73775) 16777216, degreeTerms% "02391 1;0239\
    3 -1;05967 -1;07009 -1;09052 -2;09472 -2;12201 -1;12273 -1;13138 -1;13386 -1;14041 -2;1431\
    7 -2;14391 -1;14483 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02393 P003.1018;05967 P003.1059;07009 P003.1028;09052 P003.1042;09472 P003.1029;09052 P003.105\
    0;09472 P003.1030;12201 P003.1043;12273 R003.1278;13138 P003.1054;13386 P003.1036;14041 P003.1\
    046;14317 P003.1037;14041 P003.1052;14317 P003.1038;14391 P003.1047;14483 P003.1039"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02391 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-685881) 67108864, degreeTerms% "02391 1;02401 \
    -1;04686 -1;07009 -1;06969 -2;09472 -2;09458 -1;12273 -1;12508 -1;13386 -1;13365 -2;14317 -2;1\
    4303 -1;14483 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02401 P003.1018;04686 P003.1024;06969 P003.1025;06969 P003.1026;09458 R003.1277;07009 P003.102\
    8;09472 P003.1029;09472 P003.1030;12273 R003.1278;12508 P003.1032;13365 P003.1033;13365 P003.1\
    034;14303 P003.1035;13386 P003.1036;14317 P003.1037;14317 P003.1038;14483 P003.1039"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02391 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-229549) 33554432, degreeTerms% "02391 1;02396 \
    -1;05908 -1;09052 -1;06969 -1;09472 -1;09031 -1;12201 -1;09458 -1;12273 -1;13057 -1;14041 -1;1\
    3365 -1;14317 -1;14027 -1;14391 -1;14303 -1;14483 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02396 P003.1057;05908 P003.1060;06969 P003.1025;09031 P003.1041;09458 R003.1277;09052 P003.104\
    2;09472 P003.1029;12201 P003.1043;12273 R003.1278;13057 P003.1044;13365 P003.1033;14027 P003.1\
    045;14303 P003.1035;14041 P003.1046;14317 P003.1037;14391 P003.1047;14483 P003.1039"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-229549) 33554432, degreeTerms% "02391 1;02396 \
    -1;05908 -1;09052 -1;06969 -1;09472 -1;09031 -1;12201 -1;09458 -1;12273 -1;13057 -1;14041 -1;1\
    3365 -1;14317 -1;14027 -1;14391 -1;14303 -1;14483 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02391 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-934501) 67108864, degreeTerms% "02391 1;02392 \
    -1;12009 -1;13138 -1;12508 -1;13386 -1;13057 -2;14041 -2;13365 -2;14317 -2;14027 -1;14391 -1;1\
    4303 -1;14483 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02392 P003.1018;12009 P003.1053;12508 P003.1032;13057 P003.1044;13365 P003.1033;13057 P003.106\
    1;13365 P003.1034;14027 P003.1045;14303 P003.1035;13138 P003.1054;13386 P003.1036;14041 P003.1\
    046;14317 P003.1037;14041 P003.1052;14317 P003.1038;14391 P003.1047;14483 P003.1039"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05964 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-166159) 67108864, degreeTerms% "05964 1;05967 \
    -1;16509 -1;17276 -1;18609 -2;19378 -2;22650 -1;23197 -1;22434 -1;24411 -2;26279 -2;26982 -4;3\
    0396 -1;30864 -2;24324 -1;26838 -2;30826 -1;31697 -1;31730 -1;31846 -2;31897 -2;31989 -1;3203\
    1 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05967 R003.1209;16509 R003.1210;17276 R003.1211;18609 R003.1212;19378 R003.1213;18609 R003.121\
    4;19378 R003.1215;22650 R003.1216;23197 R003.1217;22434 R003.1218;24411 R003.1219;26279 R003.1\
    220;26982 R003.1221;26279 R003.1222;26982 R003.1223;30396 R003.1224;30864 R003.1225;24324 R003\
    .1226;24411 R003.1227;26838 R003.1228;26982 R003.1229;26838 R003.1230;26982 R003.1231;30826 R0\
    03.1232;30864 R003.1233;31697 R003.1234;31730 R003.1235;31846 R003.1236;31897 R003.1237;31846 \
    R003.1238;31897 R003.1239;31989 R003.1240;32031 R003.1241"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05964 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-166159) 67108864, degreeTerms% "05964 1;05967 \
    -1;16509 -1;17276 -1;18609 -2;19378 -2;22650 -1;23197 -1;24324 -1;24411 -2;26838 -2;26982 -4;3\
    0826 -1;30864 -2;22434 -1;26279 -2;30396 -1;31697 -1;31730 -1;31846 -2;31897 -2;31989 -1;3203\
    1 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05967 R003.1209;16509 R003.1210;17276 R003.1211;18609 R003.1212;19378 R003.1213;18609 R003.121\
    4;19378 R003.1215;22650 R003.1216;23197 R003.1217;22434 R003.1218;24411 R003.1219;26279 R003.1\
    220;26982 R003.1221;26279 R003.1222;26982 R003.1223;30396 R003.1224;30864 R003.1225;24324 R003\
    .1226;24411 R003.1227;26838 R003.1228;26982 R003.1229;26838 R003.1230;26982 R003.1231;30826 R0\
    03.1232;30864 R003.1233;31697 R003.1234;31730 R003.1235;31846 R003.1236;31897 R003.1237;31846 \
    R003.1238;31897 R003.1239;31989 R003.1240;32031 R003.1241"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06624
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06640


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05964 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (22899) 16777216, degreeTerms% "05964 1;05966 -1;\
    18380 -1;18609 -2;19378 -1;22518 -1;22650 -2;23197 -1;26057 -2;26279 -2;26838 -2;26982 -2;3036\
    5 -2;30396 -2;30826 -2;30864 -2;31768 -1;31846 -2;31897 -1;31928 -1;31989 -2;32031 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05966 R003.1242;18380 R004.1282;18609 R003.1212;18609 R003.1244;19378 R003.1213;22518 R003.124\
    5;22650 R003.1216;22650 R003.1246;23197 R003.1217;26057 R004.1280;26279 R003.1220;26838 R003.1\
    248;26982 R003.1221;30365 R003.1249;30396 R003.1224;30826 R003.1250;30864 R003.1225;26057 R004\
    .1283;26838 R003.1228;26279 R003.1252;26982 R003.1229;30365 R003.1253;30826 R003.1232;30396 R0\
    03.1254;30864 R003.1233;31768 R003.1255;31846 R003.1236;31846 R003.1256;31897 R003.1237;31928 \
    R003.1257;31989 R003.1240;31989 R003.1258;32031 R003.1241"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (22899) 16777216, degreeTerms% "05964 1;05966 -1;\
    18380 -1;18609 -2;19378 -1;22518 -1;22650 -2;23197 -1;26057 -2;26279 -2;26838 -2;26982 -2;3036\
    5 -2;30396 -2;30826 -2;30864 -2;31768 -1;31846 -2;31897 -1;31928 -1;31989 -2;32031 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05964 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (35455) 67108864, degreeTerms% "05964 1;05965 -1;\
    21988 -1;22434 -1;24324 -1;24411 -1;26057 -2;26279 -2;26838 -2;26982 -2;30365 -1;30396 -1;3082\
    6 -1;30864 -1;31649 -1;31697 -2;31730 -1;31768 -2;31846 -4;31897 -2;31928 -1;31989 -2;32031 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05965 R003.1209;21988 R003.1259;22434 R003.1218;24324 R003.1260;24411 R003.1219;26057 R004.128\
    0;26279 R003.1220;26838 R003.1248;26982 R003.1221;26057 R004.1281;26279 R003.1222;26838 R003.1\
    262;26982 R003.1223;30365 R003.1249;30396 R003.1224;30826 R003.1250;30864 R003.1225;31649 R003\
    .1263;31697 R003.1234;31697 R003.1264;31730 R003.1235;31768 R003.1255;31846 R003.1236;31846 R0\
    03.1256;31897 R003.1237;31768 R003.1265;31846 R003.1238;31846 R003.1266;31897 R003.1239;31928 \
    R003.1257;31989 R003.1240;31989 R003.1258;32031 R003.1241"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05964 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (35455) 67108864, degreeTerms% "05964 1;05965 -1;\
    21988 -1;24324 -1;22434 -1;24411 -1;26057 -2;26838 -2;26279 -2;26982 -2;30365 -1;30826 -1;3039\
    6 -1;30864 -1;31649 -1;31697 -2;31730 -1;31768 -2;31846 -4;31897 -2;31928 -1;31989 -2;32031 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05965 R003.1209;21988 R003.1259;22434 R003.1218;24324 R003.1260;24411 R003.1219;26057 R004.128\
    0;26279 R003.1220;26838 R003.1248;26982 R003.1221;26057 R004.1281;26279 R003.1222;26838 R003.1\
    262;26982 R003.1223;30365 R003.1249;30396 R003.1224;30826 R003.1250;30864 R003.1225;31649 R003\
    .1263;31697 R003.1234;31697 R003.1264;31730 R003.1235;31768 R003.1255;31846 R003.1236;31846 R0\
    03.1256;31897 R003.1237;31768 R003.1265;31846 R003.1238;31846 R003.1266;31897 R003.1239;31928 \
    R003.1257;31989 R003.1240;31989 R003.1258;32031 R003.1241"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01902 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-2241387) 33554432, degreeTerms% "01902 1;01903 \
    -1;05973 -1;07279 -1;09604 -2;10048 -2;12819 -1;13128 -1;12290 -1;12436 -1;12567 -2;12736 -2;1\
    2986 -1;13345 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01903 P002.0921;05973 P002.0951;12290 P002.0930;07279 P002.0942;12436 P002.0931;09604 P003.096\
    0;12567 P002.0953;10048 P002.0943;12736 P002.0957;09604 P003.0962;12567 P002.0954;10048 P002.0\
    944;12736 P002.0958;12819 P003.0961;12986 P002.0936;13128 P002.0959;13345 P002.0937"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01902 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-27693) 524288, degreeTerms% "01902 1;01909 -1;0\
    4836 -1;07279 -1;07211 -2;10048 -2;11966 -1;13128 -1;06138 -1;12436 -1;08762 -2;12736 -2;1206\
    3 -1;13345 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01909 P002.0921;04836 P002.0938;06138 P002.0923;07211 P002.0939;08762 P002.0925;07211 P002.094\
    0;08762 P002.0927;11966 P002.0941;12063 P002.0929;07279 P002.0942;12436 P002.0931;10048 P002.0\
    943;12736 P002.0957;10048 P002.0944;12736 P002.0958;13128 P002.0959;13345 P002.0937"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01902 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-315071) 16777216, degreeTerms% "01902 1;01905 -\
    1;05194 -1;09604 -1;07211 -1;10048 -1;08571 -1;12819 -1;11966 -1;13128 -1;06299 -1;12567 -1;08\
    762 -1;12736 -1;09126 -1;12986 -1;12063 -1;13345 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01905 P002.0946;05194 P002.0947;06299 P002.0924;07211 P002.0939;08762 P002.0925;08571 P002.094\
    8;09126 P002.0928;11966 P002.0941;12063 P002.0929;09604 P003.0960;12567 P002.0953;10048 P002.0\
    943;12736 P002.0957;12819 P003.0961;12986 P002.0936;13128 P002.0959;13345 P002.0937"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-315071) 16777216, degreeTerms% "01902 1;01905 -\
    1;05194 -1;09604 -1;07211 -1;10048 -1;08571 -1;12819 -1;11966 -1;13128 -1;06299 -1;12567 -1;08\
    762 -1;12736 -1;09126 -1;12986 -1;12063 -1;13345 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01902 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-3555061) 67108864, degreeTerms% "01902 1;01913 \
    -1;04516 -1;12290 -1;06138 -1;12436 -1;06299 -2;12567 -2;08762 -2;12736 -2;09126 -1;12986 -1;1\
    2063 -1;13345 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01913 P002.0921;04516 P002.0922;06138 P002.0923;06299 P002.0924;08762 P002.0925;06299 P002.092\
    6;08762 P002.0927;09126 P002.0928;12063 P002.0929;12290 P002.0930;12436 P002.0931;12567 P002.0\
    953;12736 P002.0957;12567 P002.0954;12736 P002.0958;12986 P002.0936;13345 P002.0937"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05968 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (417077) 67108864, degreeTerms% "05968 1;0597\
    3 -1;16510 -1;17277 -1;18612 -2;19514 -2;22892 -1;23249 -1;22050 -1;24268 -1;25838 -2;2672\
    8 -2;30425 -1;30900 -1;25132 -1;25186 -1;28272 -2;28357 -2;31318 -1;31659 -1;32038 -1;3211\
    2 -1;32189 -2;32310 -2;32402 -1;32508 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05973 R004.1301;16510 R004.1302;17277 R004.1303;18612 R004.1304;19514 R004.1305;18612 R004.130\
    6;19514 R004.1307;22892 R004.1308;23249 R004.1309;22050 R004.1310;24268 R004.1311;25838 R004.1\
    312;26728 R004.1313;25838 R004.1314;26728 R004.1315;30425 R004.1316;30900 R004.1317;25132 R004\
    .1318;25186 R004.1319;28272 R004.1320;28357 R004.1321;28272 R004.1322;28357 R004.1323;31318 R0\
    04.1324;31659 R004.1325;32038 R004.1326;32112 R004.1327;32189 R004.1328;32310 R004.1329;32189 \
    R004.1330;32310 R004.1331;32402 R004.1332;32508 R004.1333"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05968 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-3587339) 33554432, degreeTerms% "05968 1;0\
    5972 -1;16738 -1;17277 -1;19380 -2;19514 -2;23199 -1;23249 -1;24146 -1;24268 -1;26497 -2;2\
    6728 -2;30865 -1;30900 -1;24558 -1;25186 -1;27545 -2;28357 -2;31627 -1;31659 -1;32070 -1;3\
    2112 -1;32244 -2;32310 -2;32450 -1;32508 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05972 R004.1301;16738 R004.1334;17277 R004.1303;19380 R004.1335;19514 R004.1305;19380 R004.133\
    6;19514 R004.1307;23199 R004.1337;23249 R004.1309;24146 R004.1338;24268 R004.1311;26497 R004.1\
    339;26728 R004.1313;26497 R004.1340;26728 R004.1315;30865 R004.1341;30900 R004.1317;24558 R004\
    .1342;25186 R004.1319;27545 R004.1343;28357 R004.1321;27545 R004.1344;28357 R004.1323;31627 R0\
    04.1345;31659 R004.1325;32070 R004.1346;32112 R004.1327;32244 R004.1347;32310 R004.1329;32244 \
    R004.1348;32310 R004.1331;32450 R004.1349;32508 R004.1333"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05968 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (465023) 33554432, degreeTerms% "05968 1;05971 -\
    1;18009 -1;18612 -1;19380 -1;19514 -1;22654 -1;22892 -1;23199 -1;23249 -1;24696 -1;25838 -1;26\
    497 -1;26728 -1;30397 -1;30425 -1;30865 -1;30900 -1;27417 -1;28272 -1;27545 -1;28357 -1;31292 \
    -1;31318 -1;31627 -1;31659 -1;32142 -1;32189 -1;32244 -1;32310 -1;32354 -1;32402 -1;32450 -1;3\
    2508 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05971 R004.1350;18009 R004.1351;18612 R004.1304;19380 R004.1335;19514 R004.1305;22654 R004.135\
    2;22892 R004.1308;23199 R004.1337;23249 R004.1309;24696 R004.1353;25838 R004.1312;26497 R004.1\
    339;26728 R004.1313;30397 R004.1354;30425 R004.1316;30865 R004.1341;30900 R004.1317;27417 R004\
    .1355;28272 R004.1320;27545 R004.1343;28357 R004.1321;31292 R004.1356;31318 R004.1324;31627 R0\
    04.1345;31659 R004.1325;32142 R004.1357;32189 R004.1328;32244 R004.1347;32310 R004.1329;32354 \
    R004.1358;32402 R004.1332;32450 R004.1349;32508 R004.1333"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (465023) 33554432, degreeTerms% "05968 1;05971 -\
    1;18009 -1;18612 -1;19380 -1;19514 -1;22654 -1;22892 -1;23199 -1;23249 -1;24696 -1;25838 -1;26\
    497 -1;26728 -1;30397 -1;30425 -1;30865 -1;30900 -1;27417 -1;28272 -1;27545 -1;28357 -1;31292 \
    -1;31318 -1;31627 -1;31659 -1;32142 -1;32189 -1;32244 -1;32310 -1;32354 -1;32402 -1;32450 -1;3\
    2508 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05968 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-198121) 67108864, degreeTerms% "05968 1;05970 \
    -1;21621 -1;22050 -1;24146 -1;24268 -1;24696 -2;25838 -2;26497 -2;26728 -2;30397 -1;30425 -1;3\
    0865 -1;30900 -1;23487 -1;32038 -1;32070 -1;32112 -1;32142 -2;32189 -2;32244 -2;32310 -2;3235\
    4 -1;32402 -1;32450 -1;32508 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05970 R004.1301;21621 R004.1359;22050 R004.1310;24146 R004.1338;24268 R004.1311;24696 R004.135\
    3;25838 R004.1312;26497 R004.1339;26728 R004.1313;24696 R004.1360;25838 R004.1314;26497 R004.1\
    340;26728 R004.1315;30397 R004.1354;30425 R004.1316;30865 R004.1341;30900 R004.1317;23487 R004\
    .1361;32038 R004.1326;32070 R004.1346;32112 R004.1327;32142 R004.1357;32189 R004.1328;32244 R0\
    04.1347;32310 R004.1329;32142 R004.1362;32189 R004.1330;32244 R004.1348;32310 R004.1331;32354 \
    R004.1358;32402 R004.1332;32450 R004.1349;32508 R004.1333"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05968 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1375033) 33554432, degreeTerms% "05968 1;0\
    5969 -1;22043 -1;25132 -1;24558 -1;25186 -1;27417 -2;28272 -2;27545 -2;28357 -2;31292 -1;3\
    1318 -1;31627 -1;31659 -1;23487 -1;32038 -1;32070 -1;32112 -1;32142 -2;32189 -2;32244 -2;3\
    2310 -2;32354 -1;32402 -1;32450 -1;32508 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05969 R004.1301;22043 R004.1363;25132 R004.1318;24558 R004.1342;25186 R004.1319;27417 R004.135\
    5;28272 R004.1320;27545 R004.1343;28357 R004.1321;27417 R004.1364;28272 R004.1322;27545 R004.1\
    344;28357 R004.1323;31292 R004.1356;31318 R004.1324;31627 R004.1345;31659 R004.1325;23487 R004\
    .1361;32038 R004.1326;32070 R004.1346;32112 R004.1327;32142 R004.1357;32189 R004.1328;32244 R0\
    04.1347;32310 R004.1329;32142 R004.1362;32189 R004.1330;32244 R004.1348;32310 R004.1331;32354 \
    R004.1358;32402 R004.1332;32450 R004.1349;32508 R004.1333"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05974 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (805257) 67108864, degreeTerms% "05974 1;05979 -\
    1;16511 -1;17279 -1;18614 -2;19515 -2;22893 -1;23250 -1;22052 -1;24270 -1;25840 -2;26729 -2;30\
    426 -1;30901 -1;25127 -1;25183 -1;28266 -2;28353 -2;31319 -1;31660 -1;32039 -1;32113 -1;32190 \
    -2;32311 -2;32403 -1;32509 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05979 R004.1301;16511 R004.1302;17279 R004.1303;18614 R004.1304;19515 R004.1305;18614 R004.130\
    6;19515 R004.1307;22893 R004.1308;23250 R004.1309;22052 R004.1310;24270 R004.1311;25840 R004.1\
    312;26729 R004.1313;25840 R004.1314;26729 R004.1315;30426 R004.1316;30901 R004.1317;25127 R004\
    .1318;25183 R004.1319;28266 R004.1320;28353 R004.1321;28266 R004.1322;28353 R004.1323;31319 R0\
    04.1324;31660 R004.1325;32039 R004.1326;32113 R004.1327;32190 R004.1328;32311 R004.1329;32190 \
    R004.1330;32311 R004.1331;32403 R004.1332;32509 R004.1333"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06640
end
end
end
