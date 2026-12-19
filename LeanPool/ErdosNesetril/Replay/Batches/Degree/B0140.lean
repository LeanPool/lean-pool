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
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreePattern
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedTerms
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMasks
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskMoves.Rows08832
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size6Mask00758
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size6Mask00956
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047

public import LeanPool.ErdosNesetril.Replay.Keys.P060

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section

/- ENReplay.Batches.Degree.B0140 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows08960


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07522 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-745377) 16777216, degreeTerms% "07522 1;07526 -\
    1;17106 -1;17535 -1;19476 -1;20398 -1;20266 -1;20681 -1;23763 -1;23944 -1;24844 -2;25345 -2;26\
    665 -2;28974 -2;29804 -2;29969 -2;33283 -2;33907 -2;34895 -1;35182 -1;35664 -1;35874 -1;35955 \
    -1;35991 -1;36089 -1;36133 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07526 B08832.192;17106 B08832.228;17535 B08832.161;19476 B08832.194;20398 B08832.163;20266 B08\
    832.210;20681 B08832.165;23763 B08832.196;23944 B08832.167;24844 B08832.219;25345 B08832.169;2\
    6665 B08832.198;28974 B08832.171;29804 B08832.212;29969 B08832.173;33283 B08832.200;33907 B088\
    32.175;24844 B08832.229;25345 B08832.177;26665 B08832.202;28974 B08832.179;29804 B08832.214;29\
    969 B08832.181;33283 B08832.204;33907 B08832.183;34895 B08832.221;35182 B08832.185;35664 B0883\
    2.206;35874 B08832.187;35955 B08832.216;35991 B08832.189;36089 B08832.208;36133 B08832.191"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07522 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-686239) 33554432, degreeTerms% "07522 1;07525 -\
    1;17753 -1;19469 -1;19476 -1;20398 -1;23636 -1;23743 -1;23763 -1;23944 -1;22812 -2;26655 -2;26\
    665 -2;28974 -2;33136 -2;33259 -2;33283 -2;33907 -2;30634 -1;35653 -1;35664 -1;35874 -1;36026 \
    -1;36080 -1;36089 -1;36133 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07525 B08832.192;17753 B08832.193;19469 B08832.162;19476 B08832.194;20398 B08832.163;23636 B08\
    832.195;23743 B08832.166;23763 B08832.196;23944 B08832.167;22812 B08832.197;26655 B08832.170;2\
    6665 B08832.198;28974 B08832.171;33136 B08832.199;33259 B08832.174;33283 B08832.200;33907 B088\
    32.175;22812 B08832.201;26655 B08832.178;26665 B08832.202;28974 B08832.179;33136 B08832.203;33\
    259 B08832.182;33283 B08832.204;33907 B08832.183;30634 B08832.205;35653 B08832.186;35664 B0883\
    2.206;35874 B08832.187;36026 B08832.207;36080 B08832.190;36089 B08832.208;36133 B08832.191"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07522 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-3615179) 67108864, degreeTerms% "07522 1;07524 \
    -1;20022 -1;20249 -1;20266 -1;20681 -1;23636 -1;23743 -1;23763 -1;23944 -1;29690 -2;29783 -2;2\
    9804 -2;29969 -2;33136 -2;33259 -2;33283 -2;33907 -2;35902 -1;35946 -1;35955 -1;35991 -1;3602\
    6 -1;36080 -1;36089 -1;36133 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07524 B08832.192;20022 B08832.209;20249 B08832.164;20266 B08832.210;20681 B08832.165;23636 B08\
    832.195;23743 B08832.166;23763 B08832.196;23944 B08832.167;29690 B08832.230;29783 B08832.172;2\
    9804 B08832.212;29969 B08832.173;33136 B08832.199;33259 B08832.174;33283 B08832.200;33907 B088\
    32.175;29690 B08832.231;29783 B08832.180;29804 B08832.214;29969 B08832.181;33136 B08832.203;33\
    259 B08832.182;33283 B08832.204;33907 B08832.183;35902 B08832.215;35946 B08832.188;35955 B0883\
    2.216;35991 B08832.189;36026 B08832.207;36080 B08832.190;36089 B08832.208;36133 B08832.191"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07522 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-719769) 67108864, degreeTerms% "07522 1;07523 -\
    1;22485 -1;24818 -1;24844 -1;25345 -1;22812 -1;26655 -1;26665 -1;28974 -1;29690 -1;29783 -1;29\
    804 -1;29969 -1;33136 -1;33259 -1;33283 -1;33907 -1;30304 -1;34883 -1;34895 -1;35182 -1;30634 \
    -1;35653 -1;35664 -1;35874 -1;35902 -1;35946 -1;35955 -1;35991 -1;36026 -1;36080 -1;36089 -1;3\
    6133 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07523 B08832.217;22485 B08832.218;24818 B08832.168;24844 B08832.219;25345 B08832.169;22812 B08\
    832.197;26655 B08832.170;26665 B08832.198;28974 B08832.171;29690 B08832.230;29783 B08832.172;2\
    9804 B08832.212;29969 B08832.173;33136 B08832.199;33259 B08832.174;33283 B08832.200;33907 B088\
    32.175;30304 B08832.220;34883 B08832.184;34895 B08832.221;35182 B08832.185;30634 B08832.205;35\
    653 B08832.186;35664 B08832.206;35874 B08832.187;35902 B08832.215;35946 B08832.188;35955 B0883\
    2.216;35991 B08832.189;36026 B08832.207;36080 B08832.190;36089 B08832.208;36133 B08832.191"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-719769) 67108864, degreeTerms% "07522 1;07523 -\
    1;22485 -1;24818 -1;24844 -1;25345 -1;22812 -1;26655 -1;26665 -1;28974 -1;29690 -1;29783 -1;29\
    804 -1;29969 -1;33136 -1;33259 -1;33283 -1;33907 -1;30304 -1;34883 -1;34895 -1;35182 -1;30634 \
    -1;35653 -1;35664 -1;35874 -1;35902 -1;35946 -1;35955 -1;35991 -1;36026 -1;36080 -1;36089 -1;3\
    6133 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01776 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-337159) 67108864, degreeTerms% "01776 1;01787 -\
    1;04396 -1;04475 -1;07985 -1;08200 -1;07912 -1;08158 -1;11342 -1;11682 -1;07982 -1;08198 -1;11\
    397 -1;11734 -1;11341 -1;11681 -1;11860 -1;11924 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01787 B08832.145;04396 B08832.129;04475 B08832.130;07912 B08832.131;08158 B08832.132;07982 B08\
    832.133;08198 B08832.134;11341 B08832.135;11681 B08832.136;07985 B08832.137;08200 B08832.138;1\
    1342 B08832.139;11682 B08832.140;11397 B08832.141;11734 B08832.142;11860 B08832.143;11924 B088\
    32.144"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01776 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (84851) 33554432, degreeTerms% "01776 1;01783 -1;\
    04438 -1;04475 -1;08045 -1;08200 -1;08023 -1;08158 -1;11423 -1;11682 -1;08042 -1;08198 -1;1145\
    7 -1;11734 -1;11422 -1;11681 -1;11883 -1;11924 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01783 B08832.145;04438 B08832.224;04475 B08832.130;08023 B08832.156;08158 B08832.132;08042 B08\
    832.225;08198 B08832.134;11422 B08832.158;11681 B08832.136;08045 B08832.147;08200 B08832.138;1\
    1423 B08832.149;11682 B08832.140;11457 B08832.151;11734 B08832.142;11883 B08832.153;11924 B088\
    32.144"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01776 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1624815) 67108864, degreeTerms% "01776 1;01777 \
    -1;07532 -1;07985 -1;08045 -1;08200 -1;10997 -1;11342 -1;11423 -1;11682 -1;11049 -1;11397 -1;1\
    1457 -1;11734 -1;11788 -1;11860 -1;11883 -1;11924 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01777 B08832.145;07532 B08832.146;07985 B08832.137;08045 B08832.147;08200 B08832.138;10997 B08\
    832.148;11342 B08832.139;11423 B08832.149;11682 B08832.140;11049 B08832.150;11397 B08832.141;1\
    1457 B08832.151;11734 B08832.142;11788 B08832.152;11860 B08832.143;11883 B08832.153;11924 B088\
    32.144"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01776 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-104707) 33554432, degreeTerms% "01776 1;01780 -\
    1;07498 -1;07912 -1;08023 -1;08158 -1;10997 -1;11342 -1;11423 -1;11682 -1;10996 -1;11341 -1;11\
    422 -1;11681 -1;11788 -1;11860 -1;11883 -1;11924 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01780 B08832.145;07498 B08832.155;07912 B08832.131;08023 B08832.156;08158 B08832.132;10996 B08\
    832.157;11341 B08832.135;11422 B08832.158;11681 B08832.136;10997 B08832.148;11342 B08832.139;1\
    1423 B08832.149;11682 B08832.140;11788 B08832.152;11860 B08832.143;11883 B08832.153;11924 B088\
    32.144"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01776 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-659329) 67108864, degreeTerms% "01776 1;01778 -\
    1;07529 -1;07982 -1;08042 -1;08198 -1;11049 -1;11397 -1;11457 -1;11734 -1;10996 -1;11341 -1;11\
    422 -1;11681 -1;11788 -1;11860 -1;11883 -1;11924 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01778 B08832.145;07529 B08832.227;07982 B08832.133;08042 B08832.225;08198 B08832.134;10996 B08\
    832.157;11341 B08832.135;11422 B08832.158;11681 B08832.136;11049 B08832.150;11397 B08832.141;1\
    1457 B08832.151;11734 B08832.142;11788 B08832.152;11860 B08832.143;11883 B08832.153;11924 B088\
    32.144"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07528 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (397251) 33554432, degreeTerms% "07528 1;07534 -\
    1;17093 -1;17536 -1;19496 -1;20405 -1;20257 -1;20683 -1;23752 -1;23946 -1;24820 -1;25347 -1;26\
    697 -1;28985 -1;29784 -1;29970 -1;33260 -1;33908 -1;24835 -1;25355 -1;26708 -1;28992 -1;29792 \
    -1;29977 -1;33269 -1;33916 -1;34884 -1;35183 -1;35654 -1;35875 -1;35947 -1;35992 -1;36081 -1;3\
    6134 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07534 B08832.192;17093 B08832.160;17536 B08832.161;19496 B08832.162;20405 B08832.163;20257 B08\
    832.164;20683 B08832.165;23752 B08832.166;23946 B08832.167;24820 B08832.168;25347 B08832.169;2\
    6697 B08832.170;28985 B08832.171;29784 B08832.172;29970 B08832.173;33260 B08832.174;33908 B088\
    32.175;24835 B08832.176;25355 B08832.177;26708 B08832.178;28992 B08832.179;29792 B08832.180;29\
    977 B08832.181;33269 B08832.182;33916 B08832.183;34884 B08832.184;35183 B08832.185;35654 B0883\
    2.186;35875 B08832.187;35947 B08832.188;35992 B08832.189;36081 B08832.190;36134 B08832.191"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07528 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1381617) 67108864, degreeTerms% "07528 1;0\
    7533 -1;17107 -1;17536 -1;19503 -1;20405 -1;20268 -1;20683 -1;23765 -1;23946 -1;24846 -1;2\
    5347 -1;26712 -1;28985 -1;29805 -1;29970 -1;33284 -1;33908 -1;24850 -1;25355 -1;26715 -1;2\
    8992 -1;29810 -1;29977 -1;33290 -1;33916 -1;34896 -1;35183 -1;35665 -1;35875 -1;35956 -1;3\
    5992 -1;36090 -1;36134 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07533 B08832.192;17107 B08832.228;17536 B08832.161;19503 B08832.194;20405 B08832.163;20268 B08\
    832.210;20683 B08832.165;23765 B08832.196;23946 B08832.167;24846 B08832.219;25347 B08832.169;2\
    6712 B08832.198;28985 B08832.171;29805 B08832.212;29970 B08832.173;33284 B08832.200;33908 B088\
    32.175;24850 B08832.229;25355 B08832.177;26715 B08832.202;28992 B08832.179;29810 B08832.214;29\
    977 B08832.181;33290 B08832.204;33916 B08832.183;34896 B08832.221;35183 B08832.185;35665 B0883\
    2.206;35875 B08832.187;35956 B08832.216;35992 B08832.189;36090 B08832.208;36134 B08832.191"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07528 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (14279) 16777216, degreeTerms% "07528 1;0753\
    2 -1;17763 -1;19496 -1;19503 -1;20405 -1;23638 -1;23752 -1;23765 -1;23946 -1;22830 -1;2669\
    7 -1;26712 -1;28985 -1;33137 -1;33260 -1;33284 -1;33908 -1;22841 -1;26708 -1;26715 -1;2899\
    2 -1;33145 -1;33269 -1;33290 -1;33916 -1;30648 -1;35654 -1;35665 -1;35875 -1;36027 -1;3608\
    1 -1;36090 -1;36134 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07532 B08832.192;17763 B08832.193;19496 B08832.162;19503 B08832.194;20405 B08832.163;23638 B08\
    832.195;23752 B08832.166;23765 B08832.196;23946 B08832.167;22830 B08832.197;26697 B08832.170;2\
    6712 B08832.198;28985 B08832.171;33137 B08832.199;33260 B08832.174;33284 B08832.200;33908 B088\
    32.175;22841 B08832.201;26708 B08832.178;26715 B08832.202;28992 B08832.179;33145 B08832.203;33\
    269 B08832.182;33290 B08832.204;33916 B08832.183;30648 B08832.205;35654 B08832.186;35665 B0883\
    2.206;35875 B08832.187;36027 B08832.207;36081 B08832.190;36090 B08832.208;36134 B08832.191"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07528 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (533219) 33554432, degreeTerms% "07528 1;07531 -\
    1;20024 -1;20257 -1;20268 -1;20683 -1;23638 -1;23752 -1;23765 -1;23946 -1;29682 -1;29784 -1;29\
    805 -1;29970 -1;33137 -1;33260 -1;33284 -1;33908 -1;29691 -1;29792 -1;29810 -1;29977 -1;33145 \
    -1;33269 -1;33290 -1;33916 -1;35903 -1;35947 -1;35956 -1;35992 -1;36027 -1;36081 -1;36090 -1;3\
    6134 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07531 B08832.192;20024 B08832.209;20257 B08832.164;20268 B08832.210;20683 B08832.165;23638 B08\
    832.195;23752 B08832.166;23765 B08832.196;23946 B08832.167;29682 B08832.211;29784 B08832.172;2\
    9805 B08832.212;29970 B08832.173;33137 B08832.199;33260 B08832.174;33284 B08832.200;33908 B088\
    32.175;29691 B08832.213;29792 B08832.180;29810 B08832.214;29977 B08832.181;33145 B08832.203;33\
    269 B08832.182;33290 B08832.204;33916 B08832.183;35903 B08832.215;35947 B08832.188;35956 B0883\
    2.216;35992 B08832.189;36027 B08832.207;36081 B08832.190;36090 B08832.208;36134 B08832.191"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07528 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (730117) 33554432, degreeTerms% "07528 1;07530 -\
    1;22483 -1;24820 -1;24846 -1;25347 -1;22830 -1;26697 -1;26712 -1;28985 -1;29682 -1;29784 -1;29\
    805 -1;29970 -1;33137 -1;33260 -1;33284 -1;33908 -1;30313 -1;34884 -1;34896 -1;35183 -1;30648 \
    -1;35654 -1;35665 -1;35875 -1;35903 -1;35947 -1;35956 -1;35992 -1;36027 -1;36081 -1;36090 -1;3\
    6134 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07530 B08832.192;22483 B08832.232;24820 B08832.168;24846 B08832.219;25347 B08832.169;22830 B08\
    832.197;26697 B08832.170;26712 B08832.198;28985 B08832.171;29682 B08832.211;29784 B08832.172;2\
    9805 B08832.212;29970 B08832.173;33137 B08832.199;33260 B08832.174;33284 B08832.200;33908 B088\
    32.175;30313 B08832.220;34884 B08832.184;34896 B08832.221;35183 B08832.185;30648 B08832.205;35\
    654 B08832.186;35665 B08832.206;35875 B08832.187;35903 B08832.215;35947 B08832.188;35956 B0883\
    2.216;35992 B08832.189;36027 B08832.207;36081 B08832.190;36090 B08832.208;36134 B08832.191"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07528 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (680321) 33554432, degreeTerms% "07528 1;07529 -\
    1;22498 -1;24835 -1;24850 -1;25355 -1;22841 -1;26708 -1;26715 -1;28992 -1;29691 -1;29792 -1;29\
    810 -1;29977 -1;33145 -1;33269 -1;33290 -1;33916 -1;30313 -1;34884 -1;34896 -1;35183 -1;30648 \
    -1;35654 -1;35665 -1;35875 -1;35903 -1;35947 -1;35956 -1;35992 -1;36027 -1;36081 -1;36090 -1;3\
    6134 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07529 B08832.192;22498 B08832.233;24835 B08832.176;24850 B08832.229;25355 B08832.177;22841 B08\
    832.201;26708 B08832.178;26715 B08832.202;28992 B08832.179;29691 B08832.213;29792 B08832.180;2\
    9810 B08832.214;29977 B08832.181;33145 B08832.203;33269 B08832.182;33290 B08832.204;33916 B088\
    32.183;30313 B08832.220;34884 B08832.184;34896 B08832.221;35183 B08832.185;30648 B08832.205;35\
    654 B08832.186;35665 B08832.206;35875 B08832.187;35903 B08832.215;35947 B08832.188;35956 B0883\
    2.216;35992 B08832.189;36027 B08832.207;36081 B08832.190;36090 B08832.208;36134 B08832.191"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08960
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08976


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01792 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-148207) 8388608, degreeTerms% "01792 1;0180\
    3 -1;04402 -1;04480 -1;07991 -1;08205 -1;07924 -2;08169 -2;11355 -2;11695 -2;11348 -1;1168\
    8 -1;11865 -1;11929 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01803 B08832.145;04402 B08832.129;04480 B08832.130;07924 B08832.131;08169 B08832.132;07924 B08\
    832.133;08169 B08832.134;11348 B08832.135;11688 B08832.136;07991 B08832.137;08205 B08832.138;1\
    1355 B08832.139;11695 B08832.140;11355 B08832.141;11695 B08832.142;11865 B08832.143;11929 B088\
    32.144"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01792 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1707089) 67108864, degreeTerms% "01792 1;01799 \
    -1;04444 -1;04480 -1;08051 -1;08205 -1;08029 -2;08169 -2;11436 -2;11695 -2;11429 -1;11688 -1;1\
    1889 -1;11929 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01799 B08832.145;04444 B08832.224;04480 B08832.130;08029 B08832.156;08169 B08832.132;08029 B08\
    832.225;08169 B08832.134;11429 B08832.158;11688 B08832.136;08051 B08832.147;08205 B08832.138;1\
    1436 B08832.149;11695 B08832.140;11436 B08832.151;11695 B08832.142;11889 B08832.153;11929 B088\
    32.144"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01792 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-3138513) 67108864, degreeTerms% "01792 1;01793 \
    -1;07538 -1;07991 -1;08051 -1;08205 -1;11010 -2;11355 -2;11436 -2;11695 -2;11794 -1;11865 -1;1\
    1889 -1;11929 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01793 B08832.145;07538 B08832.146;07991 B08832.137;08051 B08832.147;08205 B08832.138;11010 B08\
    832.148;11355 B08832.139;11436 B08832.149;11695 B08832.140;11010 B08832.150;11355 B08832.141;1\
    1436 B08832.151;11695 B08832.142;11794 B08832.152;11865 B08832.143;11889 B08832.153;11929 B088\
    32.144"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01792 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-971529) 67108864, degreeTerms% "01792 1;01795 -\
    1;07504 -1;07924 -1;08029 -1;08169 -1;11010 -1;11355 -1;11436 -1;11695 -1;11003 -1;11348 -1;11\
    429 -1;11688 -1;11794 -1;11865 -1;11889 -1;11929 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01795 B08832.154;07504 B08832.155;07924 B08832.131;08029 B08832.156;08169 B08832.132;11003 B08\
    832.157;11348 B08832.135;11429 B08832.158;11688 B08832.136;11010 B08832.148;11355 B08832.139;1\
    1436 B08832.149;11695 B08832.140;11794 B08832.152;11865 B08832.143;11889 B08832.153;11929 B088\
    32.144"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-971529) 67108864, degreeTerms% "01792 1;01795 -\
    1;07504 -1;07924 -1;08029 -1;08169 -1;11010 -1;11355 -1;11436 -1;11695 -1;11003 -1;11348 -1;11\
    429 -1;11688 -1;11794 -1;11865 -1;11889 -1;11929 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07535 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-237913) 67108864, degreeTerms% "07535 1;07540 -\
    1;17094 -1;17537 -1;19497 -1;20406 -1;20258 -1;20684 -1;23753 -1;23947 -1;24822 -2;25349 -2;26\
    699 -2;28986 -2;29785 -2;29971 -2;33261 -2;33909 -2;34885 -1;35184 -1;35655 -1;35876 -1;35948 \
    -1;35993 -1;36082 -1;36135 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07540 B08832.192;17094 B08832.160;17537 B08832.161;19497 B08832.162;20406 B08832.163;20258 B08\
    832.164;20684 B08832.165;23753 B08832.166;23947 B08832.167;24822 B08832.168;25349 B08832.169;2\
    6699 B08832.170;28986 B08832.171;29785 B08832.172;29971 B08832.173;33261 B08832.174;33909 B088\
    32.175;24822 B08832.176;25349 B08832.177;26699 B08832.178;28986 B08832.179;29785 B08832.180;29\
    971 B08832.181;33261 B08832.182;33909 B08832.183;34885 B08832.184;35184 B08832.185;35655 B0883\
    2.186;35876 B08832.187;35948 B08832.188;35993 B08832.189;36082 B08832.190;36135 B08832.191"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07535 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1366433) 67108864, degreeTerms% "07535 1;07539 \
    -1;17108 -1;17537 -1;19504 -1;20406 -1;20269 -1;20684 -1;23766 -1;23947 -1;24847 -2;25349 -2;2\
    6713 -2;28986 -2;29806 -2;29971 -2;33285 -2;33909 -2;34897 -1;35184 -1;35666 -1;35876 -1;3595\
    7 -1;35993 -1;36091 -1;36135 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07539 B08832.192;17108 B08832.228;17537 B08832.161;19504 B08832.194;20406 B08832.163;20269 B08\
    832.210;20684 B08832.165;23766 B08832.196;23947 B08832.167;24847 B08832.219;25349 B08832.169;2\
    6713 B08832.198;28986 B08832.171;29806 B08832.212;29971 B08832.173;33285 B08832.200;33909 B088\
    32.175;24847 B08832.229;25349 B08832.177;26713 B08832.202;28986 B08832.179;29806 B08832.214;29\
    971 B08832.181;33285 B08832.204;33909 B08832.183;34897 B08832.221;35184 B08832.185;35666 B0883\
    2.206;35876 B08832.187;35957 B08832.216;35993 B08832.189;36091 B08832.208;36135 B08832.191"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07535 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-938911) 67108864, degreeTerms% "07535 1;07538 -\
    1;17764 -1;19497 -1;19504 -1;20406 -1;23639 -1;23753 -1;23766 -1;23947 -1;22834 -2;26699 -2;26\
    713 -2;28986 -2;33138 -2;33261 -2;33285 -2;33909 -2;30651 -1;35655 -1;35666 -1;35876 -1;36028 \
    -1;36082 -1;36091 -1;36135 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07538 B08832.192;17764 B08832.193;19497 B08832.162;19504 B08832.194;20406 B08832.163;23639 B08\
    832.195;23753 B08832.166;23766 B08832.196;23947 B08832.167;22834 B08832.197;26699 B08832.170;2\
    6713 B08832.198;28986 B08832.171;33138 B08832.199;33261 B08832.174;33285 B08832.200;33909 B088\
    32.175;22834 B08832.201;26699 B08832.178;26713 B08832.202;28986 B08832.179;33138 B08832.203;33\
    261 B08832.182;33285 B08832.204;33909 B08832.183;30651 B08832.205;35655 B08832.186;35666 B0883\
    2.206;35876 B08832.187;36028 B08832.207;36082 B08832.190;36091 B08832.208;36135 B08832.191"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07535 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-175085) 4194304, degreeTerms% "07535 1;0753\
    7 -1;20025 -1;20258 -1;20269 -1;20684 -1;23639 -1;23753 -1;23766 -1;23947 -1;29684 -2;2978\
    5 -2;29806 -2;29971 -2;33138 -2;33261 -2;33285 -2;33909 -2;35904 -1;35948 -1;35957 -1;3599\
    3 -1;36028 -1;36082 -1;36091 -1;36135 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07537 B08832.192;20025 B08832.209;20258 B08832.164;20269 B08832.210;20684 B08832.165;23639 B08\
    832.195;23753 B08832.166;23766 B08832.196;23947 B08832.167;29684 B08832.211;29785 B08832.172;2\
    9806 B08832.212;29971 B08832.173;33138 B08832.199;33261 B08832.174;33285 B08832.200;33909 B088\
    32.175;29684 B08832.213;29785 B08832.180;29806 B08832.214;29971 B08832.181;33138 B08832.203;33\
    261 B08832.182;33285 B08832.204;33909 B08832.183;35904 B08832.215;35948 B08832.188;35957 B0883\
    2.216;35993 B08832.189;36028 B08832.207;36082 B08832.190;36091 B08832.208;36135 B08832.191"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07535 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-154023) 67108864, degreeTerms% "07535 1;07536 -\
    1;22490 -1;24822 -1;24847 -1;25349 -1;22834 -1;26699 -1;26713 -1;28986 -1;29684 -1;29785 -1;29\
    806 -1;29971 -1;33138 -1;33261 -1;33285 -1;33909 -1;30316 -1;34885 -1;34897 -1;35184 -1;30651 \
    -1;35655 -1;35666 -1;35876 -1;35904 -1;35948 -1;35957 -1;35993 -1;36028 -1;36082 -1;36091 -1;3\
    6135 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07536 B08832.217;22490 B08832.232;24822 B08832.168;24847 B08832.219;25349 B08832.169;22834 B08\
    832.197;26699 B08832.170;26713 B08832.198;28986 B08832.171;29684 B08832.211;29785 B08832.172;2\
    9806 B08832.212;29971 B08832.173;33138 B08832.199;33261 B08832.174;33285 B08832.200;33909 B088\
    32.175;30316 B08832.220;34885 B08832.184;34897 B08832.221;35184 B08832.185;30651 B08832.205;35\
    655 B08832.186;35666 B08832.206;35876 B08832.187;35904 B08832.215;35948 B08832.188;35957 B0883\
    2.216;35993 B08832.189;36028 B08832.207;36082 B08832.190;36091 B08832.208;36135 B08832.191"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-154023) 67108864, degreeTerms% "07535 1;07\
    536 -1;22490 -1;24822 -1;24847 -1;25349 -1;22834 -1;26699 -1;26713 -1;28986 -1;29684 -1;29\
    785 -1;29806 -1;29971 -1;33138 -1;33261 -1;33285 -1;33909 -1;30316 -1;34885 -1;34897 -1;35\
    184 -1;30651 -1;35655 -1;35666 -1;35876 -1;35904 -1;35948 -1;35957 -1;35993 -1;36028 -1;36\
    082 -1;36091 -1;36135 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01808 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-432457) 67108864, degreeTerms% "01808 1;01815 \
    -1;04414 -1;04485 -1;08005 -1;08211 -1;07931 -1;08176 -1;11362 -1;11702 -1;08002 -1;08209 -1;1\
    1410 -1;11740 -1;11361 -1;11701 -1;11870 -1;11934 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01815 B08832.128;04414 B08832.129;04485 B08832.130;07931 B08832.131;08176 B08832.132;08002 B08\
    832.133;08209 B08832.134;11361 B08832.135;11701 B08832.136;08005 B08832.137;08211 B08832.138;1\
    1362 B08832.139;11702 B08832.140;11410 B08832.141;11740 B08832.142;11870 B08832.143;11934 B088\
    32.144"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-432457) 67108864, degreeTerms% "01808 1;01815 \
    -1;04414 -1;04485 -1;08005 -1;08211 -1;07931 -1;08176 -1;11362 -1;11702 -1;08002 -1;08209 -1;1\
    1410 -1;11740 -1;11361 -1;11701 -1;11870 -1;11934 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01808 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1695971) 67108864, degreeTerms% "01808 1;0\
    1809 -1;07545 -1;08005 -2;08211 -1;11017 -1;11362 -2;11702 -1;11055 -1;11410 -2;11740 -1;1\
    1800 -1;11870 -2;11934 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01809 B08832.145;07545 B08832.146;08005 B08832.137;08005 B08832.147;08211 B08832.138;11017 B08\
    832.148;11362 B08832.139;11362 B08832.149;11702 B08832.140;11055 B08832.150;11410 B08832.141;1\
    1410 B08832.151;11740 B08832.142;11800 B08832.152;11870 B08832.143;11870 B08832.153;11934 B088\
    32.144"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01808 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1707785) 67108864, degreeTerms% "01808 1;0\
    1812 -1;07511 -1;07931 -2;08176 -1;11017 -1;11362 -2;11702 -1;11016 -1;11361 -2;11701 -1;1\
    1800 -1;11870 -2;11934 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01812 B08832.145;07511 B08832.155;07931 B08832.131;07931 B08832.156;08176 B08832.132;11016 B08\
    832.157;11361 B08832.135;11361 B08832.158;11701 B08832.136;11017 B08832.148;11362 B08832.139;1\
    1362 B08832.149;11702 B08832.140;11800 B08832.152;11870 B08832.143;11870 B08832.153;11934 B088\
    32.144"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01808 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-291391) 67108864, degreeTerms% "01808 1;01810 \
    -1;07542 -1;08002 -2;08209 -1;11055 -1;11410 -2;11740 -1;11016 -1;11361 -2;11701 -1;11800 -1;1\
    1870 -2;11934 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01810 B08832.145;07542 B08832.227;08002 B08832.133;08002 B08832.225;08209 B08832.134;11016 B08\
    832.157;11361 B08832.135;11361 B08832.158;11701 B08832.136;11055 B08832.150;11410 B08832.141;1\
    1410 B08832.151;11740 B08832.142;11800 B08832.152;11870 B08832.143;11870 B08832.153;11934 B088\
    32.144"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08976
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08992


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07541 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-3635963) 67108864, degreeTerms% "07541 1;07\
    546 -1;17097 -1;17538 -1;19499 -1;20407 -1;20260 -1;20685 -1;23755 -1;23948 -1;24824 -1;25\
    350 -1;26700 -1;28987 -1;29787 -1;29972 -1;33263 -1;33910 -1;24838 -1;25356 -1;26710 -1;28\
    993 -1;29795 -1;29978 -1;33272 -1;33917 -1;34887 -1;35185 -1;35657 -1;35877 -1;35950 -1;35\
    994 -1;36084 -1;36136 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07546 B08832.159;17097 B08832.160;17538 B08832.161;19499 B08832.162;20407 B08832.163;20260 B08\
    832.164;20685 B08832.165;23755 B08832.166;23948 B08832.167;24824 B08832.168;25350 B08832.169;2\
    6700 B08832.170;28987 B08832.171;29787 B08832.172;29972 B08832.173;33263 B08832.174;33910 B088\
    32.175;24838 B08832.176;25356 B08832.177;26710 B08832.178;28993 B08832.179;29795 B08832.180;29\
    978 B08832.181;33272 B08832.182;33917 B08832.183;34887 B08832.184;35185 B08832.185;35657 B0883\
    2.186;35877 B08832.187;35950 B08832.188;35994 B08832.189;36084 B08832.190;36136 B08832.191"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-3635963) 67108864, degreeTerms% "07541 1;07\
    546 -1;17097 -1;17538 -1;19499 -1;20407 -1;20260 -1;20685 -1;23755 -1;23948 -1;24824 -1;25\
    350 -1;26700 -1;28987 -1;29787 -1;29972 -1;33263 -1;33910 -1;24838 -1;25356 -1;26710 -1;28\
    993 -1;29795 -1;29978 -1;33272 -1;33917 -1;34887 -1;35185 -1;35657 -1;35877 -1;35950 -1;35\
    994 -1;36084 -1;36136 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07541 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1582905) 67108864, degreeTerms% "07541 1;07545 \
    -1;17765 -1;19499 -2;20407 -1;23640 -1;23755 -2;23948 -1;22831 -1;26700 -2;28987 -1;33139 -1;3\
    3263 -2;33910 -1;22842 -1;26710 -2;28993 -1;33146 -1;33272 -2;33917 -1;30649 -1;35657 -2;3587\
    7 -1;36029 -1;36084 -2;36136 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07545 B08832.192;17765 B08832.193;19499 B08832.162;19499 B08832.194;20407 B08832.163;23640 B08\
    832.195;23755 B08832.166;23755 B08832.196;23948 B08832.167;22831 B08832.197;26700 B08832.170;2\
    6700 B08832.198;28987 B08832.171;33139 B08832.199;33263 B08832.174;33263 B08832.200;33910 B088\
    32.175;22842 B08832.201;26710 B08832.178;26710 B08832.202;28993 B08832.179;33146 B08832.203;33\
    272 B08832.182;33272 B08832.204;33917 B08832.183;30649 B08832.205;35657 B08832.186;35657 B0883\
    2.206;35877 B08832.187;36029 B08832.207;36084 B08832.190;36084 B08832.208;36136 B08832.191"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07541 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1677133) 33554432, degreeTerms% "07541 1;07544 \
    -1;20026 -1;20260 -2;20685 -1;23640 -1;23755 -2;23948 -1;29685 -1;29787 -2;29972 -1;33139 -1;3\
    3263 -2;33910 -1;29692 -1;29795 -2;29978 -1;33146 -1;33272 -2;33917 -1;35905 -1;35950 -2;3599\
    4 -1;36029 -1;36084 -2;36136 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07544 B08832.192;20026 B08832.209;20260 B08832.164;20260 B08832.210;20685 B08832.165;23640 B08\
    832.195;23755 B08832.166;23755 B08832.196;23948 B08832.167;29685 B08832.211;29787 B08832.172;2\
    9787 B08832.212;29972 B08832.173;33139 B08832.199;33263 B08832.174;33263 B08832.200;33910 B088\
    32.175;29692 B08832.213;29795 B08832.180;29795 B08832.214;29978 B08832.181;33146 B08832.203;33\
    272 B08832.182;33272 B08832.204;33917 B08832.183;35905 B08832.215;35950 B08832.188;35950 B0883\
    2.216;35994 B08832.189;36029 B08832.207;36084 B08832.190;36084 B08832.208;36136 B08832.191"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07541 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (1920111) 33554432, degreeTerms% "07541 1;07543 -\
    1;22484 -1;24824 -2;25350 -1;22831 -1;26700 -2;28987 -1;29685 -1;29787 -2;29972 -1;33139 -1;33\
    263 -2;33910 -1;30314 -1;34887 -2;35185 -1;30649 -1;35657 -2;35877 -1;35905 -1;35950 -2;35994 \
    -1;36029 -1;36084 -2;36136 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07543 B08832.192;22484 B08832.232;24824 B08832.168;24824 B08832.219;25350 B08832.169;22831 B08\
    832.197;26700 B08832.170;26700 B08832.198;28987 B08832.171;29685 B08832.211;29787 B08832.172;2\
    9787 B08832.212;29972 B08832.173;33139 B08832.199;33263 B08832.174;33263 B08832.200;33910 B088\
    32.175;30314 B08832.220;34887 B08832.184;34887 B08832.221;35185 B08832.185;30649 B08832.205;35\
    657 B08832.186;35657 B08832.206;35877 B08832.187;35905 B08832.215;35950 B08832.188;35950 B0883\
    2.216;35994 B08832.189;36029 B08832.207;36084 B08832.190;36084 B08832.208;36136 B08832.191"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07541 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (2153271) 67108864, degreeTerms% "07541 1;07542 -\
    1;22499 -1;24838 -2;25356 -1;22842 -1;26710 -2;28993 -1;29692 -1;29795 -2;29978 -1;33146 -1;33\
    272 -2;33917 -1;30314 -1;34887 -2;35185 -1;30649 -1;35657 -2;35877 -1;35905 -1;35950 -2;35994 \
    -1;36029 -1;36084 -2;36136 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07542 B08832.192;22499 B08832.233;24838 B08832.176;24838 B08832.229;25356 B08832.177;22842 B08\
    832.201;26710 B08832.178;26710 B08832.202;28993 B08832.179;29692 B08832.213;29795 B08832.180;2\
    9795 B08832.214;29978 B08832.181;33146 B08832.203;33272 B08832.182;33272 B08832.204;33917 B088\
    32.183;30314 B08832.220;34887 B08832.184;34887 B08832.221;35185 B08832.185;30649 B08832.205;35\
    657 B08832.186;35657 B08832.206;35877 B08832.187;35905 B08832.215;35950 B08832.188;35950 B0883\
    2.216;35994 B08832.189;36029 B08832.207;36084 B08832.190;36084 B08832.208;36136 B08832.191"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01820 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-989463) 67108864, degreeTerms% "01820 1;01827 -\
    1;04420 -1;04489 -1;08012 -1;08215 -1;07937 -1;08185 -2;11376 -1;11713 -2;07995 -1;11403 -1;11\
    368 -1;11707 -1;11876 -1;11939 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01827 B08832.240;04420 B08832.129;04489 B08832.130;07937 B08832.131;08185 B08832.132;07995 B08\
    832.133;08185 B08832.235;11368 B08832.135;11707 B08832.136;08012 B08832.137;08215 B08832.138;1\
    1376 B08832.139;11713 B08832.140;11403 B08832.141;11713 B08832.238;11876 B08832.143;11939 B088\
    32.144"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01820 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-989463) 67108864, degreeTerms% "01820 1;01827 -\
    1;04420 -1;04489 -1;08012 -1;08215 -1;07995 -1;08185 -2;11403 -1;11713 -2;07937 -1;11376 -1;11\
    368 -1;11707 -1;11876 -1;11939 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01827 B08832.240;04420 B08832.129;04489 B08832.130;07937 B08832.131;08185 B08832.132;07995 B08\
    832.133;08185 B08832.235;11368 B08832.135;11707 B08832.136;08012 B08832.137;08215 B08832.138;1\
    1376 B08832.139;11713 B08832.140;11403 B08832.141;11713 B08832.238;11876 B08832.143;11939 B088\
    32.144"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01820 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-3941237) 67108864, degreeTerms% "01820 1;01821 \
    -1;07550 -1;08012 -2;08215 -1;11028 -2;11376 -2;11403 -2;11713 -2;11805 -1;11876 -2;11939 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01821 B08832.145;07550 B08832.146;08012 B08832.137;08012 B08832.237;08215 B08832.138;11028 B08\
    832.148;11376 B08832.139;11403 B08832.149;11713 B08832.140;11028 B08832.242;11403 B08832.141;1\
    1376 B08832.151;11713 B08832.238;11805 B08832.152;11876 B08832.143;11876 B08832.239;11939 B088\
    32.144"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01820 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1036875) 67108864, degreeTerms% "01820 1;01823 \
    -1;07516 -1;07937 -1;07995 -1;08185 -1;11028 -1;11376 -1;11403 -1;11713 -1;11022 -1;11368 -2;1\
    1707 -1;11805 -1;11876 -2;11939 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01823 B08832.240;07516 B08832.155;07937 B08832.131;07995 B08832.156;08185 B08832.132;11022 B08\
    832.157;11368 B08832.135;11368 B08832.236;11707 B08832.136;11028 B08832.148;11376 B08832.139;1\
    1403 B08832.149;11713 B08832.140;11805 B08832.152;11876 B08832.143;11876 B08832.239;11939 B088\
    32.144"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01820 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1036875) 67108864, degreeTerms% "01820 1;0\
    1823 -1;07516 -1;07995 -1;07937 -1;08185 -1;11028 -1;11403 -1;11376 -1;11713 -1;11022 -1;1\
    1368 -2;11707 -1;11805 -1;11876 -2;11939 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01823 B08832.240;07516 B08832.155;07937 B08832.131;07995 B08832.156;08185 B08832.132;11022 B08\
    832.157;11368 B08832.135;11368 B08832.236;11707 B08832.136;11028 B08832.148;11376 B08832.139;1\
    1403 B08832.149;11713 B08832.140;11805 B08832.152;11876 B08832.143;11876 B08832.239;11939 B088\
    32.144"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07547 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-641949) 33554432, degreeTerms% "07547 1;07551 \
    -1;17098 -1;17539 -1;19500 -1;20408 -1;20261 -1;20686 -1;23756 -1;23949 -1;24825 -1;25352 -2;2\
    6701 -1;28988 -2;29788 -1;29973 -2;33264 -1;33911 -2;24837 -1;26709 -1;29794 -1;33271 -1;3488\
    8 -1;35186 -1;35658 -1;35878 -1;35951 -1;35995 -1;36085 -1;36137 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07551 B08832.243;17098 B08832.160;17539 B08832.161;19500 B08832.162;20408 B08832.163;20261 B08\
    832.164;20686 B08832.165;23756 B08832.166;23949 B08832.167;24825 B08832.168;25352 B08832.169;2\
    6701 B08832.170;28988 B08832.171;29788 B08832.172;29973 B08832.173;33264 B08832.174;33911 B088\
    32.175;24837 B08832.176;25352 B08832.244;26709 B08832.178;28988 B08832.245;29794 B08832.180;29\
    973 B08832.246;33271 B08832.182;33911 B08832.247;34888 B08832.184;35186 B08832.185;35658 B0883\
    2.186;35878 B08832.187;35951 B08832.188;35995 B08832.189;36085 B08832.190;36137 B08832.191"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07547 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-641949) 33554432, degreeTerms% "07547 1;07551 \
    -1;17098 -1;17539 -1;19500 -1;20408 -1;20261 -1;20686 -1;23756 -1;23949 -1;24837 -1;25352 -2;2\
    6709 -1;28988 -2;29794 -1;29973 -2;33271 -1;33911 -2;24825 -1;26701 -1;29788 -1;33264 -1;3488\
    8 -1;35186 -1;35658 -1;35878 -1;35951 -1;35995 -1;36085 -1;36137 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07551 B08832.243;17098 B08832.160;17539 B08832.161;19500 B08832.162;20408 B08832.163;20261 B08\
    832.164;20686 B08832.165;23756 B08832.166;23949 B08832.167;24825 B08832.168;25352 B08832.169;2\
    6701 B08832.170;28988 B08832.171;29788 B08832.172;29973 B08832.173;33264 B08832.174;33911 B088\
    32.175;24837 B08832.176;25352 B08832.244;26709 B08832.178;28988 B08832.245;29794 B08832.180;29\
    973 B08832.246;33271 B08832.182;33911 B08832.247;34888 B08832.184;35186 B08832.185;35658 B0883\
    2.186;35878 B08832.187;35951 B08832.188;35995 B08832.189;36085 B08832.190;36137 B08832.191"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07547 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1288831) 67108864, degreeTerms% "07547 1;0\
    7550 -1;17766 -1;19500 -2;20408 -1;23641 -1;23756 -2;23949 -1;22835 -2;26701 -2;26709 -2;2\
    8988 -2;33140 -2;33264 -2;33271 -2;33911 -2;30652 -1;35658 -2;35878 -1;36030 -1;36085 -2;3\
    6137 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07550 B08832.192;17766 B08832.193;19500 B08832.162;19500 B08832.248;20408 B08832.163;23641 B08\
    832.195;23756 B08832.166;23756 B08832.249;23949 B08832.167;22835 B08832.197;26701 B08832.170;2\
    6709 B08832.198;28988 B08832.171;33140 B08832.199;33264 B08832.174;33271 B08832.200;33911 B088\
    32.175;22835 B08832.250;26709 B08832.178;26701 B08832.202;28988 B08832.245;33140 B08832.251;33\
    271 B08832.182;33264 B08832.204;33911 B08832.247;30652 B08832.205;35658 B08832.186;35658 B0883\
    2.252;35878 B08832.187;36030 B08832.207;36085 B08832.190;36085 B08832.253;36137 B08832.191"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07547 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-13814747) 67108864, degreeTerms% "07547 1;\
    07549 -1;20027 -1;20261 -2;20686 -1;23641 -1;23756 -2;23949 -1;29687 -2;29788 -2;29794 -2;\
    29973 -2;33140 -2;33264 -2;33271 -2;33911 -2;35906 -1;35951 -2;35995 -1;36030 -1;36085 -2;\
    36137 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07549 B08832.192;20027 B08832.209;20261 B08832.164;20261 B08832.254;20686 B08832.165;23641 B08\
    832.195;23756 B08832.166;23756 B08832.249;23949 B08832.167;29687 B08832.211;29788 B08832.172;2\
    9794 B08832.212;29973 B08832.173;33140 B08832.199;33264 B08832.174;33271 B08832.200;33911 B088\
    32.175;29687 B08832.255;29794 B08832.180;29788 B08832.214;29973 B08832.246;33140 B08832.251;33\
    271 B08832.182;33264 B08832.204;33911 B08832.247;35906 B08832.215;35951 B08832.188;35951 B0883\
    2.256;35995 B08832.189;36030 B08832.207;36085 B08832.190;36085 B08832.253;36137 B08832.191"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07547 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1789585) 33554432, degreeTerms% "07547 1;0\
    7548 -1;22491 -1;24825 -1;24837 -1;25352 -1;22835 -1;26701 -1;26709 -1;28988 -1;29687 -1;2\
    9788 -1;29794 -1;29973 -1;33140 -1;33264 -1;33271 -1;33911 -1;30317 -1;34888 -2;35186 -1;3\
    0652 -1;35658 -2;35878 -1;35906 -1;35951 -2;35995 -1;36030 -1;36085 -2;36137 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07548 B08832.243;22491 B08832.232;24825 B08832.168;24837 B08832.219;25352 B08832.169;22835 B08\
    832.197;26701 B08832.170;26709 B08832.198;28988 B08832.171;29687 B08832.211;29788 B08832.172;2\
    9794 B08832.212;29973 B08832.173;33140 B08832.199;33264 B08832.174;33271 B08832.200;33911 B088\
    32.175;30317 B08832.220;34888 B08832.184;34888 B08832.257;35186 B08832.185;30652 B08832.205;35\
    658 B08832.186;35658 B08832.252;35878 B08832.187;35906 B08832.215;35951 B08832.188;35951 B0883\
    2.256;35995 B08832.189;36030 B08832.207;36085 B08832.190;36085 B08832.253;36137 B08832.191"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08992
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09008


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07547 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1789585) 33554432, degreeTerms% "07547 1;07548 \
    -1;22491 -1;24837 -1;24825 -1;25352 -1;22835 -1;26709 -1;26701 -1;28988 -1;29687 -1;29794 -1;2\
    9788 -1;29973 -1;33140 -1;33271 -1;33264 -1;33911 -1;30317 -1;34888 -2;35186 -1;30652 -1;3565\
    8 -2;35878 -1;35906 -1;35951 -2;35995 -1;36030 -1;36085 -2;36137 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07548 B08832.243;22491 B08832.232;24825 B08832.168;24837 B08832.219;25352 B08832.169;22835 B08\
    832.197;26701 B08832.170;26709 B08832.198;28988 B08832.171;29687 B08832.211;29788 B08832.172;2\
    9794 B08832.212;29973 B08832.173;33140 B08832.199;33264 B08832.174;33271 B08832.200;33911 B088\
    32.175;30317 B08832.220;34888 B08832.184;34888 B08832.257;35186 B08832.185;30652 B08832.205;35\
    658 B08832.186;35658 B08832.252;35878 B08832.187;35906 B08832.215;35951 B08832.188;35951 B0883\
    2.256;35995 B08832.189;36030 B08832.207;36085 B08832.190;36085 B08832.253;36137 B08832.191"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07552 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-737441) 67108864, degreeTerms% "07552 1;07558 -\
    1;17099 -1;17540 -1;19489 -1;20410 -1;20262 -1;20687 -1;23758 -1;23951 -1;24826 -1;25353 -1;26\
    684 -1;28990 -1;29791 -1;29976 -1;33268 -1;33915 -1;24839 -1;25357 -1;26686 -1;28995 -1;29798 \
    -1;29981 -1;33276 -1;33921 -1;34891 -1;35189 -1;35659 -1;35879 -1;35952 -1;35996 -1;36086 -1;3\
    6138 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07558 B08832.192;17099 B08832.160;17540 B08832.161;19489 B08832.162;20410 B08832.163;20262 B08\
    832.164;20687 B08832.165;23758 B08832.166;23951 B08832.167;24826 B08832.168;25353 B08832.169;2\
    6684 B08832.170;28990 B08832.171;29791 B08832.172;29976 B08832.173;33268 B08832.174;33915 B088\
    32.175;24839 B08832.176;25357 B08832.177;26686 B08832.178;28995 B08832.179;29798 B08832.180;29\
    981 B08832.181;33276 B08832.182;33921 B08832.183;34891 B08832.184;35189 B08832.185;35659 B0883\
    2.186;35879 B08832.187;35952 B08832.188;35996 B08832.189;36086 B08832.190;36138 B08832.191"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07552 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (645827) 16777216, degreeTerms% "07552 1;0755\
    7 -1;17109 -1;17540 -1;19491 -1;20410 -1;20270 -1;20687 -1;23768 -1;23951 -1;24848 -1;2535\
    3 -1;26687 -1;28990 -1;29809 -1;29976 -1;33289 -1;33915 -1;24851 -1;25357 -1;26688 -1;2899\
    5 -1;29813 -1;29981 -1;33294 -1;33921 -1;34900 -1;35189 -1;35669 -1;35879 -1;35958 -1;3599\
    6 -1;36092 -1;36138 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07557 B08832.192;17109 B08832.228;17540 B08832.161;19491 B08832.194;20410 B08832.163;20270 B08\
    832.210;20687 B08832.165;23768 B08832.196;23951 B08832.167;24848 B08832.219;25353 B08832.169;2\
    6687 B08832.198;28990 B08832.171;29809 B08832.212;29976 B08832.173;33289 B08832.200;33915 B088\
    32.175;24851 B08832.229;25357 B08832.177;26688 B08832.202;28995 B08832.179;29813 B08832.214;29\
    981 B08832.181;33294 B08832.204;33921 B08832.183;34900 B08832.221;35189 B08832.185;35669 B0883\
    2.206;35879 B08832.187;35958 B08832.216;35996 B08832.189;36092 B08832.208;36138 B08832.191"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07552 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (239589) 8388608, degreeTerms% "07552 1;0755\
    6 -1;17760 -1;19489 -1;19491 -1;20410 -1;23642 -1;23758 -1;23768 -1;23951 -1;22826 -1;2668\
    4 -1;26687 -1;28990 -1;33144 -1;33268 -1;33289 -1;33915 -1;22829 -1;26686 -1;26688 -1;2899\
    5 -1;33150 -1;33276 -1;33294 -1;33921 -1;30645 -1;35659 -1;35669 -1;35879 -1;36031 -1;3608\
    6 -1;36092 -1;36138 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07556 B08832.192;17760 B08832.193;19489 B08832.162;19491 B08832.194;20410 B08832.163;23642 B08\
    832.195;23758 B08832.166;23768 B08832.196;23951 B08832.167;22826 B08832.197;26684 B08832.170;2\
    6687 B08832.198;28990 B08832.171;33144 B08832.199;33268 B08832.174;33289 B08832.200;33915 B088\
    32.175;22829 B08832.201;26686 B08832.178;26688 B08832.202;28995 B08832.179;33150 B08832.203;33\
    276 B08832.182;33294 B08832.204;33921 B08832.183;30645 B08832.205;35659 B08832.186;35669 B0883\
    2.206;35879 B08832.187;36031 B08832.207;36086 B08832.190;36092 B08832.208;36138 B08832.191"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07552 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-3188485) 33554432, degreeTerms% "07552 1;07\
    555 -1;20028 -1;20262 -1;20270 -1;20687 -1;23642 -1;23758 -1;23768 -1;23951 -1;29689 -1;29\
    791 -1;29809 -1;29976 -1;33144 -1;33268 -1;33289 -1;33915 -1;29694 -1;29798 -1;29813 -1;29\
    981 -1;33150 -1;33276 -1;33294 -1;33921 -1;35907 -1;35952 -1;35958 -1;35996 -1;36031 -1;36\
    086 -1;36092 -1;36138 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07555 B08832.192;20028 B08832.209;20262 B08832.164;20270 B08832.210;20687 B08832.165;23642 B08\
    832.195;23758 B08832.166;23768 B08832.196;23951 B08832.167;29689 B08832.211;29791 B08832.172;2\
    9809 B08832.212;29976 B08832.173;33144 B08832.199;33268 B08832.174;33289 B08832.200;33915 B088\
    32.175;29694 B08832.213;29798 B08832.180;29813 B08832.214;29981 B08832.181;33150 B08832.203;33\
    276 B08832.182;33294 B08832.204;33921 B08832.183;35907 B08832.215;35952 B08832.188;35958 B0883\
    2.216;35996 B08832.189;36031 B08832.207;36086 B08832.190;36092 B08832.208;36138 B08832.191"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07552 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (2262649) 67108864, degreeTerms% "07552 1;07554 -\
    1;22488 -1;24826 -1;24848 -1;25353 -1;22826 -1;26684 -1;26687 -1;28990 -1;29689 -1;29791 -1;29\
    809 -1;29976 -1;33144 -1;33268 -1;33289 -1;33915 -1;30310 -1;34891 -1;34900 -1;35189 -1;30645 \
    -1;35659 -1;35669 -1;35879 -1;35907 -1;35952 -1;35958 -1;35996 -1;36031 -1;36086 -1;36092 -1;3\
    6138 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07554 B08832.192;22488 B08832.232;24826 B08832.168;24848 B08832.219;25353 B08832.169;22826 B08\
    832.197;26684 B08832.170;26687 B08832.198;28990 B08832.171;29689 B08832.211;29791 B08832.172;2\
    9809 B08832.212;29976 B08832.173;33144 B08832.199;33268 B08832.174;33289 B08832.200;33915 B088\
    32.175;30310 B08832.220;34891 B08832.184;34900 B08832.221;35189 B08832.185;30645 B08832.205;35\
    659 B08832.186;35669 B08832.206;35879 B08832.187;35907 B08832.215;35952 B08832.188;35958 B0883\
    2.216;35996 B08832.189;36031 B08832.207;36086 B08832.190;36092 B08832.208;36138 B08832.191"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07552 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (539733) 33554432, degreeTerms% "07552 1;0755\
    3 -1;22495 -1;24839 -1;24851 -1;25357 -1;22829 -1;26686 -1;26688 -1;28995 -1;29694 -1;2979\
    8 -1;29813 -1;29981 -1;33150 -1;33276 -1;33294 -1;33921 -1;30310 -1;34891 -1;34900 -1;3518\
    9 -1;30645 -1;35659 -1;35669 -1;35879 -1;35907 -1;35952 -1;35958 -1;35996 -1;36031 -1;3608\
    6 -1;36092 -1;36138 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07553 B08832.192;22495 B08832.233;24839 B08832.176;24851 B08832.229;25357 B08832.177;22829 B08\
    832.201;26686 B08832.178;26688 B08832.202;28995 B08832.179;29694 B08832.213;29798 B08832.180;2\
    9813 B08832.214;29981 B08832.181;33150 B08832.203;33276 B08832.182;33294 B08832.204;33921 B088\
    32.183;30310 B08832.220;34891 B08832.184;34900 B08832.221;35189 B08832.185;30645 B08832.205;35\
    659 B08832.186;35669 B08832.206;35879 B08832.187;35907 B08832.215;35952 B08832.188;35958 B0883\
    2.216;35996 B08832.189;36031 B08832.207;36086 B08832.190;36092 B08832.208;36138 B08832.191"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07559 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-649387) 16777216, degreeTerms% "07559 1;07563 -\
    1;17110 -1;17541 -1;19487 -1;20413 -1;20272 -1;20688 -1;23773 -1;23954 -1;24853 -2;25359 -2;26\
    682 -2;29000 -2;29819 -2;29987 -2;33304 -2;33931 -2;34904 -1;35193 -1;35670 -1;35880 -1;35959 \
    -1;35997 -1;36093 -1;36139 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07563 B08832.159;17110 B08832.160;17541 B08832.161;19487 B08832.162;20413 B08832.163;20272 B08\
    832.164;20688 B08832.165;23773 B08832.166;23954 B08832.167;24853 B08832.168;25359 B08832.169;2\
    6682 B08832.170;29000 B08832.171;29819 B08832.172;29987 B08832.173;33304 B08832.174;33931 B088\
    32.175;24853 B08832.176;25359 B08832.177;26682 B08832.178;29000 B08832.179;29819 B08832.180;29\
    987 B08832.181;33304 B08832.182;33931 B08832.183;34904 B08832.184;35193 B08832.185;35670 B0883\
    2.186;35880 B08832.187;35959 B08832.188;35997 B08832.189;36093 B08832.190;36139 B08832.191"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-649387) 16777216, degreeTerms% "07559 1;07563 -\
    1;17110 -1;17541 -1;19487 -1;20413 -1;20272 -1;20688 -1;23773 -1;23954 -1;24853 -2;25359 -2;26\
    682 -2;29000 -2;29819 -2;29987 -2;33304 -2;33931 -2;34904 -1;35193 -1;35670 -1;35880 -1;35959 \
    -1;35997 -1;36093 -1;36139 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07559 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-126753) 4194304, degreeTerms% "07559 1;0756\
    2 -1;17757 -1;19487 -2;20413 -1;23644 -1;23773 -2;23954 -1;22825 -2;26682 -4;29000 -2;3316\
    0 -2;33304 -4;33931 -2;30644 -1;35670 -2;35880 -1;36032 -1;36093 -2;36139 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07562 B08832.192;17757 B08832.193;19487 B08832.162;19487 B08832.194;20413 B08832.163;23644 B08\
    832.195;23773 B08832.166;23773 B08832.196;23954 B08832.167;22825 B08832.197;26682 B08832.170;2\
    6682 B08832.198;29000 B08832.171;33160 B08832.199;33304 B08832.174;33304 B08832.200;33931 B088\
    32.175;22825 B08832.201;26682 B08832.178;26682 B08832.202;29000 B08832.179;33160 B08832.203;33\
    304 B08832.182;33304 B08832.204;33931 B08832.183;30644 B08832.205;35670 B08832.186;35670 B0883\
    2.206;35880 B08832.187;36032 B08832.207;36093 B08832.190;36093 B08832.208;36139 B08832.191"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07559 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-532689) 8388608, degreeTerms% "07559 1;07561 -\
    1;20030 -1;20272 -2;20688 -1;23644 -1;23773 -2;23954 -1;29697 -2;29819 -4;29987 -2;33160 -2;33\
    304 -4;33931 -2;35908 -1;35959 -2;35997 -1;36032 -1;36093 -2;36139 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07561 B08832.192;20030 B08832.209;20272 B08832.164;20272 B08832.210;20688 B08832.165;23644 B08\
    832.195;23773 B08832.166;23773 B08832.196;23954 B08832.167;29697 B08832.211;29819 B08832.172;2\
    9819 B08832.212;29987 B08832.173;33160 B08832.199;33304 B08832.174;33304 B08832.200;33931 B088\
    32.175;29697 B08832.213;29819 B08832.180;29819 B08832.214;29987 B08832.181;33160 B08832.203;33\
    304 B08832.182;33304 B08832.204;33931 B08832.183;35908 B08832.215;35959 B08832.188;35959 B0883\
    2.216;35997 B08832.189;36032 B08832.207;36093 B08832.190;36093 B08832.208;36139 B08832.191"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07559 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-137771) 33554432, degreeTerms% "07559 1;07560 \
    -1;22492 -1;24853 -2;25359 -1;22825 -1;26682 -2;29000 -1;29697 -1;29819 -2;29987 -1;33160 -1;3\
    3304 -2;33931 -1;30309 -1;34904 -2;35193 -1;30644 -1;35670 -2;35880 -1;35908 -1;35959 -2;3599\
    7 -1;36032 -1;36093 -2;36139 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07560 B08832.217;22492 B08832.218;24853 B08832.168;24853 B08832.219;25359 B08832.169;22825 B08\
    832.197;26682 B08832.170;26682 B08832.198;29000 B08832.171;29697 B08832.211;29819 B08832.172;2\
    9819 B08832.212;29987 B08832.173;33160 B08832.199;33304 B08832.174;33304 B08832.200;33931 B088\
    32.175;30309 B08832.220;34904 B08832.184;34904 B08832.221;35193 B08832.185;30644 B08832.205;35\
    670 B08832.186;35670 B08832.206;35880 B08832.187;35908 B08832.215;35959 B08832.188;35959 B0883\
    2.216;35997 B08832.189;36032 B08832.207;36093 B08832.190;36093 B08832.208;36139 B08832.191"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-137771) 33554432, degreeTerms% "07559 1;07560 \
    -1;22492 -1;24853 -2;25359 -1;22825 -1;26682 -2;29000 -1;29697 -1;29819 -2;29987 -1;33160 -1;3\
    3304 -2;33931 -1;30309 -1;34904 -2;35193 -1;30644 -1;35670 -2;35880 -1;35908 -1;35959 -2;3599\
    7 -1;36032 -1;36093 -2;36139 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07564 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-914039) 33554432, degreeTerms% "07564 1;07569 \
    -1;17111 -1;17542 -1;19940 -1;20471 -1;20135 -1;20486 -1;23776 -1;23965 -1;24895 -2;25438 -2;2\
    7944 -2;29368 -2;29109 -2;29385 -2;33385 -2;33944 -2;34934 -1;35202 -1;35692 -1;35918 -1;3589\
    8 -1;35953 -1;36198 -1;36240 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07569 B08832.258;17111 B08832.259;17542 B08832.260;19940 B08832.261;20471 B08832.262;20135 B08\
    832.263;20486 B08832.264;23776 B08832.265;23965 B08832.266;24895 B08832.267;25438 B08832.268;2\
    7944 B08832.269;29368 B08832.270;29109 B08832.271;29385 B08832.272;33385 B08832.273;33944 B088\
    32.274;24895 B08832.275;25438 B08832.276;27944 B08832.277;29368 B08832.278;29109 B08832.279;29\
    385 B08832.280;33385 B08832.281;33944 B08832.282;34934 B08832.283;35202 B08832.284;35692 B0883\
    2.285;35918 B08832.286;35898 B08832.287;35953 B08832.288;36198 B08832.289;36240 B08832.290"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07564 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1970723991638398327212119527536608677)
    12144133315005644969679264602004652032, degreeTerms%
    "07564 1;07568 -1;17128 -1;17542 -1;20155 -1;20471 -1;19947 -1;20486 -1;23791 -1;23965 -1;\
      24921 -2;25438 -2;29092 -2;29368 -2;27952 -2;29385 -2;33412 -2;33944 -2;34948 -1;35202 -\
      1;35881 -1;35918 -1;35719 -1;35953 -1;36209 -1;36240 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07568 B08832.258;17128 B08832.291;17542 B08832.260;20155 B08832.292;20471 B08832.262;19947 B08\
    832.293;20486 B08832.264;23791 B08832.294;23965 B08832.266;24921 B08832.295;25438 B08832.268;2\
    9092 B08832.296;29368 B08832.270;27952 B08832.297;29385 B08832.272;33412 B08832.298;33944 B088\
    32.274;24921 B08832.299;25438 B08832.276;29092 B08832.300;29368 B08832.278;27952 B08832.301;29\
    385 B08832.280;33412 B08832.302;33944 B08832.282;34948 B08832.303;35202 B08832.284;35881 B0883\
    2.304;35918 B08832.286;35719 B08832.305;35953 B08832.288;36209 B08832.306;36240 B08832.290"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07564 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-3867249) 33554432, degreeTerms% "07564 1;0\
    7567 -1;18982 -1;19940 -1;20155 -1;20471 -1;23648 -1;23776 -1;23791 -1;23965 -1;27773 -2;2\
    7944 -2;29092 -2;29368 -2;33305 -2;33385 -2;33412 -2;33944 -2;35671 -1;35692 -1;35881 -1;3\
    5918 -1;36154 -1;36198 -1;36209 -1;36240 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07567 B08832.258;18982 B08832.307;19940 B08832.261;20155 B08832.292;20471 B08832.262;23648 B08\
    832.308;23776 B08832.265;23791 B08832.294;23965 B08832.266;27773 B08832.309;27944 B08832.269;2\
    9092 B08832.296;29368 B08832.270;33305 B08832.310;33385 B08832.273;33412 B08832.298;33944 B088\
    32.274;27773 B08832.311;27944 B08832.277;29092 B08832.300;29368 B08832.278;33305 B08832.312;33\
    385 B08832.281;33412 B08832.302;33944 B08832.282;35671 B08832.313;35692 B08832.285;35881 B0883\
    2.304;35918 B08832.286;36154 B08832.314;36198 B08832.289;36209 B08832.306;36240 B08832.290"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09008
end
end

/- ENReplay.Batches.Degree.B0141 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows09024


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07564 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (2230403) 67108864, degreeTerms% "07564 1;07566 -\
    1;18962 -1;20135 -1;19947 -1;20486 -1;23648 -1;23776 -1;23791 -1;23965 -1;27757 -2;29109 -2;27\
    952 -2;29385 -2;33305 -2;33385 -2;33412 -2;33944 -2;35676 -1;35898 -1;35719 -1;35953 -1;36154 \
    -1;36198 -1;36209 -1;36240 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07566 B09024.0;18962 B09024.1;20135 B09024.2;19947 B09024.3;20486 B09024.4;23648 B09024.5;2377\
    6 B09024.6;23791 B09024.7;23965 B09024.8;27757 B09024.9;29109 B09024.10;27952 B09024.11;29385 \
    B09024.12;33305 B09024.13;33385 B09024.14;33412 B09024.15;33944 B09024.16;27757 B09024.17;2910\
    9 B09024.18;27952 B09024.19;29385 B09024.20;33305 B09024.21;33385 B09024.22;33412 B09024.23;33\
    944 B09024.24;35676 B09024.25;35898 B09024.26;35719 B09024.27;35953 B09024.28;36154 B09024.29;\
    36198 B09024.30;36209 B09024.31;36240 B09024.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07564 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (1675279) 33554432, degreeTerms% "07564 1;07565 -\
    1;24635 -1;24895 -1;24921 -1;25438 -1;27773 -1;27944 -1;29092 -1;29368 -1;27757 -1;29109 -1;27\
    952 -1;29385 -1;33305 -1;33385 -1;33412 -1;33944 -1;29675 -1;34934 -1;34948 -1;35202 -1;35671 \
    -1;35692 -1;35881 -1;35918 -1;35676 -1;35898 -1;35719 -1;35953 -1;36154 -1;36198 -1;36209 -1;3\
    6240 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07565 B09024.33;24635 B09024.34;24895 B09024.35;24921 B09024.36;25438 B09024.37;27773 B09024.3\
    8;27944 B09024.39;29092 B09024.40;29368 B09024.41;27757 B09024.9;29109 B09024.10;27952 B09024.\
    11;29385 B09024.12;33305 B09024.13;33385 B09024.14;33412 B09024.15;33944 B09024.16;29675 B0902\
    4.42;34934 B09024.43;34948 B09024.44;35202 B09024.45;35671 B09024.46;35692 B09024.47;35881 B09\
    024.48;35918 B09024.49;35676 B09024.25;35898 B09024.26;35719 B09024.27;35953 B09024.28;36154 B\
    09024.29;36198 B09024.30;36209 B09024.31;36240 B09024.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (1675279) 33554432, degreeTerms% "07564 1;07565 -\
    1;24635 -1;24895 -1;24921 -1;25438 -1;27773 -1;27944 -1;29092 -1;29368 -1;27757 -1;29109 -1;27\
    952 -1;29385 -1;33305 -1;33385 -1;33412 -1;33944 -1;29675 -1;34934 -1;34948 -1;35202 -1;35671 \
    -1;35692 -1;35881 -1;35918 -1;35676 -1;35898 -1;35719 -1;35953 -1;36154 -1;36198 -1;36209 -1;3\
    6240 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07570 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (450991) 16777216, degreeTerms% "07570 1;0757\
    6 -1;17112 -1;17543 -1;19942 -1;20472 -1;20137 -1;20488 -1;23778 -1;23966 -1;24887 -1;2543\
    0 -1;27937 -1;29359 -1;29111 -1;29387 -1;33386 -1;33945 -1;24897 -1;25439 -1;27945 -1;2936\
    9 -1;29112 -1;29388 -1;33387 -1;33946 -1;34935 -1;35203 -1;35693 -1;35919 -1;35899 -1;3595\
    4 -1;36199 -1;36241 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07576 B09024.0;17112 B09024.50;17543 B09024.51;19942 B09024.52;20472 B09024.53;20137 B090\
      24.2;20488 B09024.4;23778 B09024.6;23966 B09024.8;24887 B09024.35;25430 B09024.37;27937 \
      B09024.54;29359 B09024.41;29111 B09024.10;29387 B09024.12;33386 B09024.14;33945 B09024.1\
      6;24897 B09024.55;25439 B09024.56;27945 B09024.57;29369 B09024.58;29112 B09024.18;29388 \
      B09024.20;33387 B09024.22;33946 B09024.24;34935 B09024.43;35203 B09024.45;35693 B09024.4\
      7;35919 B09024.49;35899 B09024.26;35954 B09024.28;36199 B09024.30;36241 B09024.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07570 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (5418349) 67108864, degreeTerms% "07570 1;07575 -\
    1;17129 -1;17543 -1;20156 -1;20472 -1;19948 -1;20488 -1;23792 -1;23966 -1;24917 -1;25430 -1;29\
    083 -1;29359 -1;27953 -1;29387 -1;33413 -1;33945 -1;24922 -1;25439 -1;29093 -1;29369 -1;27954 \
    -1;29388 -1;33414 -1;33946 -1;34949 -1;35203 -1;35882 -1;35919 -1;35720 -1;35954 -1;36210 -1;3\
    6241 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07575 B09024.0;17129 B09024.59;17543 B09024.51;20156 B09024.60;20472 B09024.53;19948 B090\
      24.3;20488 B09024.4;23792 B09024.7;23966 B09024.8;24917 B09024.36;25430 B09024.37;29083 \
      B09024.40;29359 B09024.41;27953 B09024.11;29387 B09024.12;33413 B09024.15;33945 B09024.1\
      6;24922 B09024.61;25439 B09024.56;29093 B09024.62;29369 B09024.58;27954 B09024.19;29388 \
      B09024.20;33414 B09024.23;33946 B09024.24;34949 B09024.44;35203 B09024.45;35882 B09024.4\
      8;35919 B09024.49;35720 B09024.27;35954 B09024.28;36210 B09024.31;36241 B09024.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07570 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (256496186141426145854776611142484567)
    1732046791718239873358611444446265344, degreeTerms%
    "07570 1;07574 -1;18979 -1;19942 -1;20156 -1;20472 -1;23649 -1;23778 -1;23792 -1;23966 -1;\
      27759 -1;27937 -1;29083 -1;29359 -1;33306 -1;33386 -1;33413 -1;33945 -1;27767 -1;27945 -\
      1;29093 -1;29369 -1;33307 -1;33387 -1;33414 -1;33946 -1;35672 -1;35693 -1;35882 -1;3591\
      9 -1;36155 -1;36199 -1;36210 -1;36241 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07574 B09024.0;18979 B09024.63;19942 B09024.52;20156 B09024.60;20472 B09024.53;23649 B090\
      24.5;23778 B09024.6;23792 B09024.7;23966 B09024.8;27759 B09024.38;27937 B09024.54;29083 \
      B09024.40;29359 B09024.41;33306 B09024.13;33386 B09024.14;33413 B09024.15;33945 B09024.1\
      6;27767 B09024.64;27945 B09024.57;29093 B09024.62;29369 B09024.58;33307 B09024.21;33387 \
      B09024.22;33414 B09024.23;33946 B09024.24;35672 B09024.46;35693 B09024.47;35882 B09024.4\
      8;35919 B09024.49;36155 B09024.29;36199 B09024.30;36210 B09024.31;36241 B09024.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07570 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (1521691) 33554432, degreeTerms% "07570 1;07573 -\
    1;18967 -1;20137 -1;19948 -1;20488 -1;23649 -1;23778 -1;23792 -1;23966 -1;27763 -1;29111 -1;27\
    953 -1;29387 -1;33306 -1;33386 -1;33413 -1;33945 -1;27765 -1;29112 -1;27954 -1;29388 -1;33307 \
    -1;33387 -1;33414 -1;33946 -1;35679 -1;35899 -1;35720 -1;35954 -1;36155 -1;36199 -1;36210 -1;3\
    6241 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07573 B09024.0;18967 B09024.1;20137 B09024.2;19948 B09024.3;20488 B09024.4;23649 B09024.5;2377\
    8 B09024.6;23792 B09024.7;23966 B09024.8;27763 B09024.9;29111 B09024.10;27953 B09024.11;29387 \
    B09024.12;33306 B09024.13;33386 B09024.14;33413 B09024.15;33945 B09024.16;27765 B09024.17;2911\
    2 B09024.18;27954 B09024.19;29388 B09024.20;33307 B09024.21;33387 B09024.22;33414 B09024.23;33\
    946 B09024.24;35679 B09024.25;35899 B09024.26;35720 B09024.27;35954 B09024.28;36155 B09024.29;\
    36199 B09024.30;36210 B09024.31;36241 B09024.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07570 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (1900995) 8388608, degreeTerms% "07570 1;0757\
    2 -1;24628 -1;24887 -1;24917 -1;25430 -1;27759 -1;27937 -1;29083 -1;29359 -1;27763 -1;2911\
    1 -1;27953 -1;29387 -1;33306 -1;33386 -1;33413 -1;33945 -1;29668 -1;34935 -1;34949 -1;3520\
    3 -1;35672 -1;35693 -1;35882 -1;35919 -1;35679 -1;35899 -1;35720 -1;35954 -1;36155 -1;3619\
    9 -1;36210 -1;36241 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07572 B09024.0;24628 B09024.34;24887 B09024.35;24917 B09024.36;25430 B09024.37;27759 B090\
      24.38;27937 B09024.54;29083 B09024.40;29359 B09024.41;27763 B09024.9;29111 B09024.10;279\
      53 B09024.11;29387 B09024.12;33306 B09024.13;33386 B09024.14;33413 B09024.15;33945 B0902\
      4.16;29668 B09024.65;34935 B09024.43;34949 B09024.44;35203 B09024.45;35672 B09024.46;356\
      93 B09024.47;35882 B09024.48;35919 B09024.49;35679 B09024.25;35899 B09024.26;35720 B0902\
      4.27;35954 B09024.28;36155 B09024.29;36199 B09024.30;36210 B09024.31;36241 B09024.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07570 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (13096085) 67108864, degreeTerms% "07570 1;07\
    571 -1;24636 -1;24897 -1;24922 -1;25439 -1;27767 -1;27945 -1;29093 -1;29369 -1;27765 -1;29\
    112 -1;27954 -1;29388 -1;33307 -1;33387 -1;33414 -1;33946 -1;29668 -1;34935 -1;34949 -1;35\
    203 -1;35672 -1;35693 -1;35882 -1;35919 -1;35679 -1;35899 -1;35720 -1;35954 -1;36155 -1;36\
    199 -1;36210 -1;36241 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07571 B09024.0;24636 B09024.66;24897 B09024.55;24922 B09024.61;25439 B09024.56;27767 B090\
      24.64;27945 B09024.57;29093 B09024.62;29369 B09024.58;27765 B09024.17;29112 B09024.18;27\
      954 B09024.19;29388 B09024.20;33307 B09024.21;33387 B09024.22;33414 B09024.23;33946 B090\
      24.24;29668 B09024.65;34935 B09024.43;34949 B09024.44;35203 B09024.45;35672 B09024.46;35\
      693 B09024.47;35882 B09024.48;35919 B09024.49;35679 B09024.25;35899 B09024.26;35720 B090\
      24.27;35954 B09024.28;36155 B09024.29;36199 B09024.30;36210 B09024.31;36241 B09024.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07577 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (592277316419517192267289449441)
    20282409603651670423947251286016, degreeTerms%
    "07577 1;07580 -1;17114 -1;17544 -1;19943 -1;20473 -2;20138 -1;23779 -1;23967 -1;24899 -2;\
      25440 -2;27946 -2;29370 -4;29094 -2;33388 -2;33947 -2;34936 -1;35204 -1;35696 -1;35923 -\
      2;35884 -1;36200 -1;36242 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07580 B09024.67;17114 B09024.50;17544 B09024.51;19943 B09024.52;20473 B09024.53;20138 B09\
      024.2;20473 B09024.4;23779 B09024.6;23967 B09024.8;24899 B09024.35;25440 B09024.37;2794\
      6 B09024.39;29370 B09024.41;29094 B09024.10;29370 B09024.12;33388 B09024.14;33947 B09024\
      .16;24899 B09024.55;25440 B09024.56;27946 B09024.57;29370 B09024.58;29094 B09024.18;2937\
      0 B09024.20;33388 B09024.22;33947 B09024.24;34936 B09024.43;35204 B09024.45;35696 B09024\
      .47;35923 B09024.49;35884 B09024.26;35923 B09024.28;36200 B09024.30;36242 B09024.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07577 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (1959681) 67108864, degreeTerms% "07577 1;07580 \
    -1;17114 -1;17544 -1;20138 -1;20473 -2;19943 -1;23779 -1;23967 -1;24899 -2;25440 -2;29094 -2;2\
    9370 -4;27946 -2;33388 -2;33947 -2;34936 -1;35204 -1;35884 -1;35923 -2;35696 -1;36200 -1;3624\
    2 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07580 B09024.67;17114 B09024.50;17544 B09024.51;19943 B09024.52;20473 B09024.53;20138 B09\
      024.2;20473 B09024.4;23779 B09024.6;23967 B09024.8;24899 B09024.35;25440 B09024.37;2794\
      6 B09024.39;29370 B09024.41;29094 B09024.10;29370 B09024.12;33388 B09024.14;33947 B09024\
      .16;24899 B09024.55;25440 B09024.56;27946 B09024.57;29370 B09024.58;29094 B09024.18;2937\
      0 B09024.20;33388 B09024.22;33947 B09024.24;34936 B09024.43;35204 B09024.45;35696 B09024\
      .47;35923 B09024.49;35884 B09024.26;35923 B09024.28;36200 B09024.30;36242 B09024.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07577 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (259497) 16777216, degreeTerms% "07577 1;07579 -\
    1;18966 -1;19943 -1;20138 -1;20473 -1;23650 -1;23779 -2;23967 -1;27762 -2;27946 -2;29094 -2;29\
    370 -2;33308 -2;33388 -4;33947 -2;35673 -1;35696 -1;35884 -1;35923 -1;36156 -1;36200 -2;36242 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07579 B09024.67;18966 B09024.63;19943 B09024.52;20138 B09024.60;20473 B09024.53;23650 B09\
      024.5;23779 B09024.6;23779 B09024.7;23967 B09024.8;27762 B09024.68;27946 B09024.39;2909\
      4 B09024.40;29370 B09024.41;33308 B09024.13;33388 B09024.14;33388 B09024.15;33947 B09024\
      .16;27762 B09024.69;27946 B09024.57;29094 B09024.62;29370 B09024.58;33308 B09024.21;3338\
      8 B09024.22;33388 B09024.23;33947 B09024.24;35673 B09024.46;35696 B09024.47;35884 B09024\
      .48;35923 B09024.49;36156 B09024.29;36200 B09024.30;36200 B09024.31;36242 B09024.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07577 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (259497) 16777216, degreeTerms% "07577 1;07579 -\
    1;18966 -1;20138 -1;19943 -1;20473 -1;23650 -1;23779 -2;23967 -1;27762 -2;29094 -2;27946 -2;29\
    370 -2;33308 -2;33388 -4;33947 -2;35673 -1;35884 -1;35696 -1;35923 -1;36156 -1;36200 -2;36242 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07579 B09024.67;18966 B09024.63;19943 B09024.52;20138 B09024.60;20473 B09024.53;23650 B09\
      024.5;23779 B09024.6;23779 B09024.7;23967 B09024.8;27762 B09024.68;27946 B09024.39;2909\
      4 B09024.40;29370 B09024.41;33308 B09024.13;33388 B09024.14;33388 B09024.15;33947 B09024\
      .16;27762 B09024.69;27946 B09024.57;29094 B09024.62;29370 B09024.58;33308 B09024.21;3338\
      8 B09024.22;33388 B09024.23;33947 B09024.24;35673 B09024.46;35696 B09024.47;35884 B09024\
      .48;35923 B09024.49;36156 B09024.29;36200 B09024.30;36200 B09024.31;36242 B09024.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07577 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-10397857722331222752332822351)
    10141204801825835211973625643008, degreeTerms%
    "07577 1;07578 -1;24637 -1;24899 -2;25440 -1;27762 -2;27946 -2;29094 -2;29370 -2;33308 -1;\
      33388 -2;33947 -1;29676 -1;34936 -2;35204 -1;35673 -2;35696 -2;35884 -2;35923 -2;36156 -\
      1;36200 -2;36242 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07578 B09024.33;24637 B09024.34;24899 B09024.35;24899 B09024.36;25440 B09024.37;27762 B09024.6\
    8;27946 B09024.39;29094 B09024.40;29370 B09024.41;27762 B09024.9;29094 B09024.10;27946 B09024.\
    11;29370 B09024.12;33308 B09024.13;33388 B09024.14;33388 B09024.15;33947 B09024.16;29676 B0902\
    4.65;34936 B09024.43;34936 B09024.44;35204 B09024.45;35673 B09024.46;35696 B09024.47;35884 B09\
    024.48;35923 B09024.49;35673 B09024.70;35884 B09024.26;35696 B09024.27;35923 B09024.28;36156 B\
    09024.29;36200 B09024.30;36200 B09024.31;36242 B09024.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-34403) 33554432, degreeTerms% "07577 1;07578 -\
    1;24637 -1;24899 -2;25440 -1;27762 -2;27946 -2;29094 -2;29370 -2;33308 -1;33388 -2;33947 -1;29\
    676 -1;34936 -2;35204 -1;35673 -2;35696 -2;35884 -2;35923 -2;36156 -1;36200 -2;36242 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07581 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (1889863603506561617872234858529327)
    15333501660360662840504121972228096, degreeTerms%
    "07581 1;07587 -1;17115 -1;17545 -1;19944 -1;20475 -1;20139 -1;20480 -1;23780 -1;23968 -1;\
      24898 -1;25432 -1;27947 -1;29372 -1;29085 -1;29361 -1;33389 -1;33948 -1;24900 -1;25441 -\
      1;27948 -1;29373 -1;29102 -1;29378 -1;33390 -1;33949 -1;34937 -1;35205 -1;35697 -1;3592\
      4 -1;35890 -1;35932 -1;36201 -1;36243 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07587 B09024.0;17115 B09024.50;17545 B09024.51;19944 B09024.52;20475 B09024.53;20139 B090\
      24.2;20480 B09024.4;23780 B09024.6;23968 B09024.8;24898 B09024.35;25432 B09024.71;27947 \
      B09024.39;29372 B09024.41;29085 B09024.10;29361 B09024.12;33389 B09024.14;33948 B09024.1\
      6;24900 B09024.55;25441 B09024.56;27948 B09024.57;29373 B09024.58;29102 B09024.18;29378 \
      B09024.20;33390 B09024.22;33949 B09024.24;34937 B09024.43;35205 B09024.45;35697 B09024.4\
      7;35924 B09024.49;35890 B09024.26;35932 B09024.28;36201 B09024.30;36243 B09024.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09024
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09040


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07581 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-637995703162121860826355070729403)
    5111167220120220946834707324076032, degreeTerms%
    "07581 1;07586 -1;17120 -1;17545 -1;20150 -1;20475 -1;19943 -1;20480 -1;23786 -1;23968 -1;\
      24891 -1;25432 -1;29096 -1;29372 -1;27938 -1;29361 -1;33397 -1;33948 -1;24912 -1;25441 -\
      1;29097 -1;29373 -1;27946 -1;29378 -1;33405 -1;33949 -1;34942 -1;35205 -1;35885 -1;3592\
      4 -1;35704 -1;35932 -1;36205 -1;36243 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07586 B09024.0;17120 B09024.59;17545 B09024.51;20150 B09024.60;20475 B09024.53;19943 B090\
      24.72;20480 B09024.4;23786 B09024.7;23968 B09024.8;24891 B09024.36;25432 B09024.71;2909\
      6 B09024.40;29372 B09024.41;27938 B09024.73;29361 B09024.12;33397 B09024.15;33948 B09024\
      .16;24912 B09024.61;25441 B09024.56;29097 B09024.62;29373 B09024.58;27946 B09024.74;2937\
      8 B09024.20;33405 B09024.23;33949 B09024.24;34942 B09024.44;35205 B09024.45;35885 B09024\
      .48;35924 B09024.49;35704 B09024.27;35932 B09024.28;36205 B09024.31;36243 B09024.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07581 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (273160701655411275471850725243017)
    7666750830180331420252060986114048, degreeTerms%
    "07581 1;07585 -1;18983 -1;19944 -1;20150 -1;20475 -1;23651 -1;23780 -1;23786 -1;23968 -1;\
      27775 -1;27947 -1;29096 -1;29372 -1;33309 -1;33389 -1;33397 -1;33948 -1;27776 -1;27948 -\
      1;29097 -1;29373 -1;33310 -1;33390 -1;33405 -1;33949 -1;35674 -1;35697 -1;35885 -1;3592\
      4 -1;36157 -1;36201 -1;36205 -1;36243 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07585 B09024.0;18983 B09024.63;19944 B09024.52;20150 B09024.60;20475 B09024.53;23651 B090\
      24.5;23780 B09024.6;23786 B09024.7;23968 B09024.8;27775 B09024.38;27947 B09024.39;29096 \
      B09024.40;29372 B09024.41;33309 B09024.13;33389 B09024.14;33397 B09024.15;33948 B09024.1\
      6;27776 B09024.64;27948 B09024.57;29097 B09024.62;29373 B09024.58;33310 B09024.21;33390 \
      B09024.22;33405 B09024.23;33949 B09024.24;35674 B09024.46;35697 B09024.47;35885 B09024.4\
      8;35924 B09024.49;36157 B09024.29;36201 B09024.30;36205 B09024.31;36243 B09024.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07581 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-198996241024151988522222084576145)
    5111167220120220946834707324076032, degreeTerms%
    "07581 1;07584 -1;18965 -1;20139 -1;19943 -1;20480 -1;23651 -1;23780 -1;23786 -1;23968 -1;\
      27760 -1;29085 -1;27938 -1;29361 -1;33309 -1;33389 -1;33397 -1;33948 -1;27761 -1;29102 -\
      1;27946 -1;29378 -1;33310 -1;33390 -1;33405 -1;33949 -1;35678 -1;35890 -1;35704 -1;3593\
      2 -1;36157 -1;36201 -1;36205 -1;36243 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07584 B09024.0;18965 B09024.1;20139 B09024.2;19943 B09024.72;20480 B09024.4;23651 B09024.5;237\
    80 B09024.6;23786 B09024.7;23968 B09024.8;27760 B09024.75;29085 B09024.10;27938 B09024.73;2936\
    1 B09024.12;33309 B09024.13;33389 B09024.14;33397 B09024.15;33948 B09024.16;27761 B09024.17;29\
    102 B09024.18;27946 B09024.74;29378 B09024.20;33310 B09024.21;33390 B09024.22;33405 B09024.23;\
    33949 B09024.24;35678 B09024.25;35890 B09024.26;35704 B09024.27;35932 B09024.28;36157 B09024.2\
    9;36201 B09024.30;36205 B09024.31;36243 B09024.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07581 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (6202845) 33554432, degreeTerms% "07581 1;07583 -\
    1;24631 -1;24898 -1;24891 -1;25432 -1;27775 -1;27947 -1;29096 -1;29372 -1;27760 -1;29085 -1;27\
    938 -1;29361 -1;33309 -1;33389 -1;33397 -1;33948 -1;29667 -1;34937 -1;34942 -1;35205 -1;35674 \
    -1;35697 -1;35885 -1;35924 -1;35678 -1;35890 -1;35704 -1;35932 -1;36157 -1;36201 -1;36205 -1;3\
    6243 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07583 B09024.0;24631 B09024.76;24898 B09024.35;24891 B09024.36;25432 B09024.71;27775 B090\
      24.38;27947 B09024.39;29096 B09024.40;29372 B09024.41;27760 B09024.75;29085 B09024.10;27\
      938 B09024.73;29361 B09024.12;33309 B09024.13;33389 B09024.14;33397 B09024.15;33948 B090\
      24.16;29667 B09024.42;34937 B09024.43;34942 B09024.44;35205 B09024.45;35674 B09024.46;35\
      697 B09024.47;35885 B09024.48;35924 B09024.49;35678 B09024.25;35890 B09024.26;35704 B090\
      24.27;35932 B09024.28;36157 B09024.29;36201 B09024.30;36205 B09024.31;36243 B09024.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07581 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (1675371) 8388608, degreeTerms% "07581 1;0758\
    2 -1;24638 -1;24900 -1;24912 -1;25441 -1;27776 -1;27948 -1;29097 -1;29373 -1;27761 -1;2910\
    2 -1;27946 -1;29378 -1;33310 -1;33390 -1;33405 -1;33949 -1;29667 -1;34937 -1;34942 -1;3520\
    5 -1;35674 -1;35697 -1;35885 -1;35924 -1;35678 -1;35890 -1;35704 -1;35932 -1;36157 -1;3620\
    1 -1;36205 -1;36243 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07582 B09024.0;24638 B09024.66;24900 B09024.55;24912 B09024.61;25441 B09024.56;27776 B090\
      24.64;27948 B09024.57;29097 B09024.62;29373 B09024.58;27761 B09024.17;29102 B09024.18;27\
      946 B09024.74;29378 B09024.20;33310 B09024.21;33390 B09024.22;33405 B09024.23;33949 B090\
      24.24;29667 B09024.42;34937 B09024.43;34942 B09024.44;35205 B09024.45;35674 B09024.46;35\
      697 B09024.47;35885 B09024.48;35924 B09024.49;35678 B09024.25;35890 B09024.26;35704 B090\
      24.27;35932 B09024.28;36157 B09024.29;36201 B09024.30;36205 B09024.31;36243 B09024.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07588 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-834711) 67108864, degreeTerms% "07588 1;07593 -\
    1;17116 -1;17546 -1;19945 -1;20477 -1;20140 -1;20490 -1;23781 -1;23971 -1;24902 -2;25442 -2;27\
    950 -2;29375 -2;29114 -2;29390 -2;33394 -2;33953 -2;34939 -1;35207 -1;35698 -1;35925 -1;35902 \
    -1;35955 -1;36202 -1;36244 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07593 B09024.0;17116 B09024.50;17546 B09024.51;19945 B09024.52;20477 B09024.53;20140 B090\
      24.2;20490 B09024.4;23781 B09024.6;23971 B09024.8;24902 B09024.35;25442 B09024.37;27950 \
      B09024.39;29375 B09024.41;29114 B09024.10;29390 B09024.12;33394 B09024.14;33953 B09024.1\
      6;24902 B09024.55;25442 B09024.56;27950 B09024.57;29375 B09024.58;29114 B09024.18;29390 \
      B09024.20;33394 B09024.22;33953 B09024.24;34939 B09024.43;35207 B09024.45;35698 B09024.4\
      7;35925 B09024.49;35902 B09024.26;35955 B09024.28;36202 B09024.30;36244 B09024.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07588 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-94133870736973747708858269292906801)
    6928187166872959493434445777785061376, degreeTerms%
    "07588 1;07592 -1;17130 -1;17546 -1;20157 -1;20477 -1;19948 -1;20490 -1;23793 -1;23971 -1;\
      24924 -2;25442 -2;29099 -2;29375 -2;27954 -2;29390 -2;33418 -2;33953 -2;34951 -1;35207 -\
      1;35886 -1;35925 -1;35721 -1;35955 -1;36211 -1;36244 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07592 B09024.0;17130 B09024.59;17546 B09024.51;20157 B09024.60;20477 B09024.53;19948 B090\
      24.72;20490 B09024.4;23793 B09024.7;23971 B09024.8;24924 B09024.36;25442 B09024.37;2909\
      9 B09024.40;29375 B09024.41;27954 B09024.73;29390 B09024.12;33418 B09024.15;33953 B09024\
      .16;24924 B09024.61;25442 B09024.56;29099 B09024.62;29375 B09024.58;27954 B09024.74;2939\
      0 B09024.20;33418 B09024.23;33953 B09024.24;34951 B09024.44;35207 B09024.45;35886 B09024\
      .48;35925 B09024.49;35721 B09024.27;35955 B09024.28;36211 B09024.31;36244 B09024.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07588 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-4473917) 16777216, degreeTerms% "07588 1;07591 \
    -1;18971 -1;19945 -1;20157 -1;20477 -1;23652 -1;23781 -1;23793 -1;23971 -1;27774 -2;27950 -2;2\
    9099 -2;29375 -2;33314 -2;33394 -2;33418 -2;33953 -2;35675 -1;35698 -1;35886 -1;35925 -1;3615\
    8 -1;36202 -1;36211 -1;36244 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07591 B09024.0;18971 B09024.63;19945 B09024.52;20157 B09024.60;20477 B09024.53;23652 B090\
      24.5;23781 B09024.6;23793 B09024.7;23971 B09024.8;27774 B09024.38;27950 B09024.39;29099 \
      B09024.40;29375 B09024.41;33314 B09024.13;33394 B09024.14;33418 B09024.15;33953 B09024.1\
      6;27774 B09024.64;27950 B09024.57;29099 B09024.62;29375 B09024.58;33314 B09024.21;33394 \
      B09024.22;33418 B09024.23;33953 B09024.24;35675 B09024.77;35698 B09024.47;35886 B09024.4\
      8;35925 B09024.49;36158 B09024.29;36202 B09024.30;36211 B09024.31;36244 B09024.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07588 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (868378218149546327647336603616175739)
    13856374333745918986868891555570122752, degreeTerms%
    "07588 1;07590 -1;18963 -1;20140 -1;19948 -1;20490 -1;23652 -1;23781 -1;23793 -1;23971 -1;\
      27759 -2;29114 -2;27954 -2;29390 -2;33314 -2;33394 -2;33418 -2;33953 -2;35672 -1;35902 -\
      1;35721 -1;35955 -1;36158 -1;36202 -1;36211 -1;36244 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07590 B09024.0;18963 B09024.1;20140 B09024.2;19948 B09024.72;20490 B09024.4;23652 B09024.5;237\
    81 B09024.6;23793 B09024.7;23971 B09024.8;27759 B09024.9;29114 B09024.10;27954 B09024.73;2939\
    0 B09024.12;33314 B09024.13;33394 B09024.14;33418 B09024.15;33953 B09024.16;27759 B09024.17;29\
    114 B09024.18;27954 B09024.74;29390 B09024.20;33314 B09024.21;33394 B09024.22;33418 B09024.23;\
    33953 B09024.24;35672 B09024.25;35902 B09024.26;35721 B09024.27;35955 B09024.28;36158 B09024.2\
    9;36202 B09024.30;36211 B09024.31;36244 B09024.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07588 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (823028875952282051862598487275)
    10141204801825835211973625643008, degreeTerms%
    "07588 1;07589 -1;24640 -1;24902 -1;24924 -1;25442 -1;27774 -1;27950 -1;29099 -1;29375 -1;\
      27759 -1;29114 -1;27954 -1;29390 -1;33314 -1;33394 -1;33418 -1;33953 -1;29674 -1;34939 -\
      1;34951 -1;35207 -1;35675 -1;35698 -1;35886 -1;35925 -1;35672 -1;35902 -1;35721 -1;3595\
      5 -1;36158 -1;36202 -1;36211 -1;36244 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07589 B09024.33;24640 B09024.34;24902 B09024.35;24924 B09024.36;25442 B09024.37;27774 B09024.3\
    8;27950 B09024.39;29099 B09024.40;29375 B09024.41;27759 B09024.9;29114 B09024.10;27954 B09024.\
    73;29390 B09024.12;33314 B09024.13;33394 B09024.14;33418 B09024.15;33953 B09024.16;29674 B0902\
    4.42;34939 B09024.43;34951 B09024.44;35207 B09024.45;35675 B09024.77;35698 B09024.47;35886 B09\
    024.48;35925 B09024.49;35672 B09024.25;35902 B09024.26;35721 B09024.27;35955 B09024.28;36158 B\
    09024.29;36202 B09024.30;36211 B09024.31;36244 B09024.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (1361587) 16777216, degreeTerms% "07588 1;07\
    589 -1;24640 -1;24902 -1;24924 -1;25442 -1;27774 -1;27950 -1;29099 -1;29375 -1;27759 -1;29\
    114 -1;27954 -1;29390 -1;33314 -1;33394 -1;33418 -1;33953 -1;29674 -1;34939 -1;34951 -1;35\
    207 -1;35675 -1;35698 -1;35886 -1;35925 -1;35672 -1;35902 -1;35721 -1;35955 -1;36158 -1;36\
    202 -1;36211 -1;36244 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07594 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1486251) 16777216, degreeTerms% "07594 1;0\
    7600 -1;17117 -1;17547 -1;19940 -1;20478 -1;20148 -1;20495 -1;23784 -1;23972 -1;24886 -1;2\
    5428 -1;27934 -1;29358 -1;29122 -1;29398 -1;33395 -1;33954 -1;24910 -1;25444 -1;27944 -1;2\
    9377 -1;29127 -1;29403 -1;33404 -1;33962 -1;34940 -1;35208 -1;35699 -1;35926 -1;35903 -1;3\
    5956 -1;36203 -1;36245 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07600 B09024.0;17117 B09024.50;17547 B09024.51;19940 B09024.78;20478 B09024.53;20148 B090\
      24.2;20495 B09024.4;23784 B09024.6;23972 B09024.8;24886 B09024.35;25428 B09024.37;27934 \
      B09024.54;29358 B09024.41;29122 B09024.10;29398 B09024.12;33395 B09024.14;33954 B09024.1\
      6;24910 B09024.55;25444 B09024.56;27944 B09024.79;29377 B09024.58;29127 B09024.18;29403 \
      B09024.20;33404 B09024.22;33962 B09024.24;34940 B09024.43;35208 B09024.45;35699 B09024.4\
      7;35926 B09024.49;35903 B09024.26;35956 B09024.28;36203 B09024.30;36245 B09024.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07594 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (71673) 2097152, degreeTerms% "07594 1;0759\
    9 -1;17131 -1;17547 -1;20159 -1;20478 -1;19949 -1;20495 -1;23795 -1;23972 -1;24916 -1;2542\
    8 -1;29082 -1;29358 -1;27956 -1;29398 -1;33419 -1;33954 -1;24925 -1;25444 -1;29101 -1;2937\
    7 -1;27961 -1;29403 -1;33425 -1;33962 -1;34952 -1;35208 -1;35887 -1;35926 -1;35722 -1;3595\
    6 -1;36212 -1;36245 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07599 B09024.0;17131 B09024.59;17547 B09024.51;20159 B09024.60;20478 B09024.53;19949 B090\
      24.3;20495 B09024.4;23795 B09024.7;23972 B09024.8;24916 B09024.36;25428 B09024.37;29082 \
      B09024.40;29358 B09024.41;27956 B09024.11;29398 B09024.12;33419 B09024.15;33954 B09024.1\
      6;24925 B09024.61;25444 B09024.56;29101 B09024.62;29377 B09024.58;27961 B09024.19;29403 \
      B09024.20;33425 B09024.23;33962 B09024.24;34952 B09024.44;35208 B09024.45;35887 B09024.4\
      8;35926 B09024.49;35722 B09024.27;35956 B09024.28;36212 B09024.31;36245 B09024.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07594 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-707700467832989917938314391187771217)
    24288266630011289939358529204009304064, degreeTerms%
    "07594 1;07598 -1;18977 -1;19940 -1;20159 -1;20478 -1;23655 -1;23784 -1;23795 -1;23972 -1;\
      27757 -1;27934 -1;29082 -1;29358 -1;33315 -1;33395 -1;33419 -1;33954 -1;27766 -1;27944 -\
      1;29101 -1;29377 -1;33323 -1;33404 -1;33425 -1;33962 -1;35676 -1;35699 -1;35887 -1;3592\
      6 -1;36159 -1;36203 -1;36212 -1;36245 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07598 B09024.0;18977 B09024.63;19940 B09024.78;20159 B09024.60;20478 B09024.53;23655 B090\
      24.5;23784 B09024.6;23795 B09024.7;23972 B09024.8;27757 B09024.38;27934 B09024.54;29082 \
      B09024.40;29358 B09024.41;33315 B09024.13;33395 B09024.14;33419 B09024.15;33954 B09024.1\
      6;27766 B09024.64;27944 B09024.79;29101 B09024.62;29377 B09024.58;33323 B09024.21;33404 \
      B09024.22;33425 B09024.23;33962 B09024.24;35676 B09024.46;35699 B09024.47;35887 B09024.4\
      8;35926 B09024.49;36159 B09024.29;36203 B09024.30;36212 B09024.31;36245 B09024.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07594 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (851464298904665829877415990747289445)
    12144133315005644969679264602004652032, degreeTerms%
    "07594 1;07597 -1;18984 -1;20148 -1;19949 -1;20495 -1;23655 -1;23784 -1;23795 -1;23972 -1;\
      27778 -1;29122 -1;27956 -1;29398 -1;33315 -1;33395 -1;33419 -1;33954 -1;27780 -1;29127 -\
      1;27961 -1;29403 -1;33323 -1;33404 -1;33425 -1;33962 -1;35681 -1;35903 -1;35722 -1;3595\
      6 -1;36159 -1;36203 -1;36212 -1;36245 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07597 B09024.0;18984 B09024.1;20148 B09024.2;19949 B09024.3;20495 B09024.4;23655 B09024.5;2378\
    4 B09024.6;23795 B09024.7;23972 B09024.8;27778 B09024.75;29122 B09024.10;27956 B09024.11;2939\
    8 B09024.12;33315 B09024.13;33395 B09024.14;33419 B09024.15;33954 B09024.16;27780 B09024.80;29\
    127 B09024.18;27961 B09024.19;29403 B09024.20;33323 B09024.21;33404 B09024.22;33425 B09024.23;\
    33962 B09024.24;35681 B09024.25;35903 B09024.26;35722 B09024.27;35956 B09024.28;36159 B09024.2\
    9;36203 B09024.30;36212 B09024.31;36245 B09024.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07594 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (3047427) 16777216, degreeTerms% "07594 1;07\
    596 -1;24627 -1;24886 -1;24916 -1;25428 -1;27757 -1;27934 -1;29082 -1;29358 -1;27778 -1;29\
    122 -1;27956 -1;29398 -1;33315 -1;33395 -1;33419 -1;33954 -1;29660 -1;34940 -1;34952 -1;35\
    208 -1;35676 -1;35699 -1;35887 -1;35926 -1;35681 -1;35903 -1;35722 -1;35956 -1;36159 -1;36\
    203 -1;36212 -1;36245 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07596 B09024.0;24627 B09024.34;24886 B09024.35;24916 B09024.36;25428 B09024.37;27757 B090\
      24.38;27934 B09024.54;29082 B09024.40;29358 B09024.41;27778 B09024.75;29122 B09024.10;27\
      956 B09024.11;29398 B09024.12;33315 B09024.13;33395 B09024.14;33419 B09024.15;33954 B090\
      24.16;29660 B09024.65;34940 B09024.43;34952 B09024.44;35208 B09024.45;35676 B09024.46;35\
      699 B09024.47;35887 B09024.48;35926 B09024.49;35681 B09024.25;35903 B09024.26;35722 B090\
      24.27;35956 B09024.28;36159 B09024.29;36203 B09024.30;36212 B09024.31;36245 B09024.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09040
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09056


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07594 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-165569) 16777216, degreeTerms% "07594 1;07595 -\
    1;24641 -1;24910 -1;24925 -1;25444 -1;27766 -1;27944 -1;29101 -1;29377 -1;27780 -1;29127 -1;27\
    961 -1;29403 -1;33323 -1;33404 -1;33425 -1;33962 -1;29660 -1;34940 -1;34952 -1;35208 -1;35676 \
    -1;35699 -1;35887 -1;35926 -1;35681 -1;35903 -1;35722 -1;35956 -1;36159 -1;36203 -1;36212 -1;3\
    6245 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07595 B09024.0;24641 B09024.66;24910 B09024.55;24925 B09024.61;25444 B09024.56;27766 B090\
      24.64;27944 B09024.79;29101 B09024.62;29377 B09024.58;27780 B09024.80;29127 B09024.18;27\
      961 B09024.19;29403 B09024.20;33323 B09024.21;33404 B09024.22;33425 B09024.23;33962 B090\
      24.24;29660 B09024.65;34940 B09024.43;34952 B09024.44;35208 B09024.45;35676 B09024.46;35\
      699 B09024.47;35887 B09024.48;35926 B09024.49;35681 B09024.25;35903 B09024.26;35722 B090\
      24.27;35956 B09024.28;36159 B09024.29;36203 B09024.30;36212 B09024.31;36245 B09024.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07601 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (210157934166656453979726418193691659)
    4618791444581972995622963851856707584, degreeTerms%
    "07601 1;07606 -1;17118 -1;17548 -1;19941 -1;20479 -1;20149 -1;20496 -1;23785 -1;23973 -1;\
      24889 -2;25431 -2;27936 -2;29360 -2;29123 -2;29399 -2;33396 -2;33955 -2;34941 -1;35209 -\
      1;35700 -1;35927 -1;35904 -1;35957 -1;36204 -1;36246 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07606 B09024.0;17118 B09024.50;17548 B09024.51;19941 B09024.78;20479 B09024.53;20149 B090\
      24.2;20496 B09024.4;23785 B09024.6;23973 B09024.8;24889 B09024.35;25431 B09024.37;27936 \
      B09024.54;29360 B09024.41;29123 B09024.10;29399 B09024.12;33396 B09024.14;33955 B09024.1\
      6;24889 B09024.55;25431 B09024.56;27936 B09024.79;29360 B09024.58;29123 B09024.18;29399 \
      B09024.20;33396 B09024.22;33955 B09024.24;34941 B09024.43;35209 B09024.45;35700 B09024.4\
      7;35927 B09024.49;35904 B09024.26;35957 B09024.28;36204 B09024.30;36246 B09024.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07601 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-69495) 1048576, degreeTerms% "07601 1;0760\
    5 -1;17132 -1;17548 -1;20160 -1;20479 -1;19950 -1;20496 -1;23796 -1;23973 -1;24918 -2;2543\
    1 -2;29084 -2;29360 -2;27957 -2;29399 -2;33420 -2;33955 -2;34953 -1;35209 -1;35888 -1;3592\
    7 -1;35723 -1;35957 -1;36213 -1;36246 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07605 B09024.0;17132 B09024.59;17548 B09024.51;20160 B09024.60;20479 B09024.53;19950 B090\
      24.3;20496 B09024.4;23796 B09024.7;23973 B09024.8;24918 B09024.36;25431 B09024.37;29084 \
      B09024.40;29360 B09024.41;27957 B09024.11;29399 B09024.12;33420 B09024.15;33955 B09024.1\
      6;24918 B09024.61;25431 B09024.56;29084 B09024.62;29360 B09024.58;27957 B09024.19;29399 \
      B09024.20;33420 B09024.23;33955 B09024.24;34953 B09024.44;35209 B09024.45;35888 B09024.4\
      8;35927 B09024.49;35723 B09024.27;35957 B09024.28;36213 B09024.31;36246 B09024.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07601 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-8850777) 67108864, degreeTerms% "07601 1;07604 \
    -1;18978 -1;19941 -1;20160 -1;20479 -1;23656 -1;23785 -1;23796 -1;23973 -1;27758 -2;27936 -2;2\
    9084 -2;29360 -2;33316 -2;33396 -2;33420 -2;33955 -2;35677 -1;35700 -1;35888 -1;35927 -1;3616\
    0 -1;36204 -1;36213 -1;36246 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07604 B09024.0;18978 B09024.63;19941 B09024.78;20160 B09024.60;20479 B09024.53;23656 B090\
      24.5;23785 B09024.6;23796 B09024.7;23973 B09024.8;27758 B09024.38;27936 B09024.54;29084 \
      B09024.40;29360 B09024.41;33316 B09024.13;33396 B09024.14;33420 B09024.15;33955 B09024.1\
      6;27758 B09024.64;27936 B09024.79;29084 B09024.62;29360 B09024.58;33316 B09024.21;33396 \
      B09024.22;33420 B09024.23;33955 B09024.24;35677 B09024.46;35700 B09024.47;35888 B09024.4\
      8;35927 B09024.49;36160 B09024.29;36204 B09024.30;36213 B09024.31;36246 B09024.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07601 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (195329593696166553389429572742836753)
    6928187166872959493434445777785061376, degreeTerms%
    "07601 1;07603 -1;18985 -1;20149 -1;19950 -1;20496 -1;23656 -1;23785 -1;23796 -1;23973 -1;\
      27779 -2;29123 -2;27957 -2;29399 -2;33316 -2;33396 -2;33420 -2;33955 -2;35682 -1;35904 -\
      1;35723 -1;35957 -1;36160 -1;36204 -1;36213 -1;36246 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07603 B09024.0;18985 B09024.1;20149 B09024.2;19950 B09024.3;20496 B09024.4;23656 B09024.5;2378\
    5 B09024.6;23796 B09024.7;23973 B09024.8;27779 B09024.75;29123 B09024.10;27957 B09024.11;2939\
    9 B09024.12;33316 B09024.13;33396 B09024.14;33420 B09024.15;33955 B09024.16;27779 B09024.80;29\
    123 B09024.18;27957 B09024.19;29399 B09024.20;33316 B09024.21;33396 B09024.22;33420 B09024.23;\
    33955 B09024.24;35682 B09024.70;35904 B09024.26;35723 B09024.27;35957 B09024.28;36160 B09024.2\
    9;36204 B09024.30;36213 B09024.31;36246 B09024.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07601 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (231811) 2097152, degreeTerms% "07601 1;0760\
    2 -1;24629 -1;24889 -1;24918 -1;25431 -1;27758 -1;27936 -1;29084 -1;29360 -1;27779 -1;2912\
    3 -1;27957 -1;29399 -1;33316 -1;33396 -1;33420 -1;33955 -1;29663 -1;34941 -1;34953 -1;3520\
    9 -1;35677 -1;35700 -1;35888 -1;35927 -1;35682 -1;35904 -1;35723 -1;35957 -1;36160 -1;3620\
    4 -1;36213 -1;36246 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07602 B09024.33;24629 B09024.34;24889 B09024.35;24918 B09024.36;25431 B09024.37;27758 B09024.3\
    8;27936 B09024.54;29084 B09024.40;29360 B09024.41;27779 B09024.75;29123 B09024.10;27957 B09024\
    .11;29399 B09024.12;33316 B09024.13;33396 B09024.14;33420 B09024.15;33955 B09024.16;29663 B090\
    24.65;34941 B09024.43;34953 B09024.44;35209 B09024.45;35677 B09024.46;35700 B09024.47;35888 B0\
    9024.48;35927 B09024.49;35682 B09024.70;35904 B09024.26;35723 B09024.27;35957 B09024.28;36160 \
    B09024.29;36204 B09024.30;36213 B09024.31;36246 B09024.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (231811) 2097152, degreeTerms% "07601 1;0760\
    2 -1;24629 -1;24889 -1;24918 -1;25431 -1;27758 -1;27936 -1;29084 -1;29360 -1;27779 -1;2912\
    3 -1;27957 -1;29399 -1;33316 -1;33396 -1;33420 -1;33955 -1;29663 -1;34941 -1;34953 -1;3520\
    9 -1;35677 -1;35700 -1;35888 -1;35927 -1;35682 -1;35904 -1;35723 -1;35957 -1;36160 -1;3620\
    4 -1;36213 -1;36246 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07607 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-3724246355225737952964927704394499)
    1539597148193990998540987950618902528, degreeTerms%
    "07607 1;07611 -1;17121 -1;17549 -1;19945 -1;20482 -2;20151 -1;23787 -1;23974 -1;24890 -1;\
      25433 -1;27941 -1;29363 -2;29087 -1;33398 -1;33956 -1;24913 -1;25445 -1;27950 -1;29381 -\
      2;29105 -1;33407 -1;33963 -1;34943 -1;35210 -1;35705 -1;35933 -2;35891 -1;36206 -1;3624\
      7 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07611 B09024.67;17121 B09024.50;17549 B09024.51;19945 B09024.78;20482 B09024.53;20151 B09\
      024.2;20482 B09024.4;23787 B09024.6;23974 B09024.8;24890 B09024.35;25433 B09024.37;2794\
      1 B09024.54;29363 B09024.41;29087 B09024.10;29363 B09024.12;33398 B09024.14;33956 B09024\
      .16;24913 B09024.55;25445 B09024.56;27950 B09024.79;29381 B09024.58;29105 B09024.18;2938\
      1 B09024.20;33407 B09024.22;33963 B09024.24;34943 B09024.43;35210 B09024.45;35705 B09024\
      .47;35933 B09024.49;35891 B09024.26;35933 B09024.28;36206 B09024.30;36247 B09024.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07607 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-162335) 67108864, degreeTerms% "07607 1;07611 -\
    1;17121 -1;17549 -1;20151 -1;20482 -2;19945 -1;23787 -1;23974 -1;24890 -1;25433 -1;29087 -1;29\
    363 -2;27941 -1;33398 -1;33956 -1;24913 -1;25445 -1;29105 -1;29381 -2;27950 -1;33407 -1;33963 \
    -1;34943 -1;35210 -1;35891 -1;35933 -2;35705 -1;36206 -1;36247 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07611 B09024.67;17121 B09024.50;17549 B09024.51;19945 B09024.78;20482 B09024.53;20151 B09\
      024.2;20482 B09024.4;23787 B09024.6;23974 B09024.8;24890 B09024.35;25433 B09024.37;2794\
      1 B09024.54;29363 B09024.41;29087 B09024.10;29363 B09024.12;33398 B09024.14;33956 B09024\
      .16;24913 B09024.55;25445 B09024.56;27950 B09024.79;29381 B09024.58;29105 B09024.18;2938\
      1 B09024.20;33407 B09024.22;33963 B09024.24;34943 B09024.43;35210 B09024.45;35705 B09024\
      .47;35933 B09024.49;35891 B09024.26;35933 B09024.28;36206 B09024.30;36247 B09024.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07607 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (2509001) 33554432, degreeTerms% "07607 1;07610 -\
    1;18980 -1;19945 -1;20151 -1;20482 -1;23657 -1;23787 -2;23974 -1;27763 -1;27941 -1;29087 -1;29\
    363 -1;33317 -1;33398 -2;33956 -1;27771 -1;27950 -1;29105 -1;29381 -1;33324 -1;33407 -2;33963 \
    -1;35679 -1;35705 -1;35891 -1;35933 -1;36161 -1;36206 -2;36247 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07610 B09024.67;18980 B09024.63;19945 B09024.78;20151 B09024.60;20482 B09024.53;23657 B09\
      024.5;23787 B09024.6;23787 B09024.7;23974 B09024.8;27763 B09024.38;27941 B09024.54;2908\
      7 B09024.40;29363 B09024.41;33317 B09024.13;33398 B09024.14;33398 B09024.15;33956 B09024\
      .16;27771 B09024.64;27950 B09024.79;29105 B09024.62;29381 B09024.58;33324 B09024.21;3340\
      7 B09024.22;33407 B09024.23;33963 B09024.24;35679 B09024.46;35705 B09024.47;35891 B09024\
      .48;35933 B09024.49;36161 B09024.29;36206 B09024.30;36206 B09024.31;36247 B09024.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07607 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (2509001) 33554432, degreeTerms% "07607 1;07610 \
    -1;18980 -1;20151 -1;19945 -1;20482 -1;23657 -1;23787 -2;23974 -1;27763 -1;29087 -1;27941 -1;2\
    9363 -1;33317 -1;33398 -2;33956 -1;27771 -1;29105 -1;27950 -1;29381 -1;33324 -1;33407 -2;3396\
    3 -1;35679 -1;35891 -1;35705 -1;35933 -1;36161 -1;36206 -2;36247 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07610 B09024.67;18980 B09024.63;19945 B09024.78;20151 B09024.60;20482 B09024.53;23657 B09\
      024.5;23787 B09024.6;23787 B09024.7;23974 B09024.8;27763 B09024.38;27941 B09024.54;2908\
      7 B09024.40;29363 B09024.41;33317 B09024.13;33398 B09024.14;33398 B09024.15;33956 B09024\
      .16;27771 B09024.64;27950 B09024.79;29105 B09024.62;29381 B09024.58;33324 B09024.21;3340\
      7 B09024.22;33407 B09024.23;33963 B09024.24;35679 B09024.46;35705 B09024.47;35891 B09024\
      .48;35933 B09024.49;36161 B09024.29;36206 B09024.30;36206 B09024.31;36247 B09024.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07607 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (4633067699878139073243320020568868733)
    27712748667491837973737783111140245504, degreeTerms%
    "07607 1;07609 -1;24630 -1;24890 -2;25433 -1;27763 -2;27941 -2;29087 -2;29363 -2;33317 -1;\
      33398 -2;33956 -1;29661 -1;34943 -2;35210 -1;35679 -2;35705 -2;35891 -2;35933 -2;36161 -\
      1;36206 -2;36247 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07609 B09024.0;24630 B09024.34;24890 B09024.35;24890 B09024.36;25433 B09024.37;27763 B090\
      24.38;27941 B09024.54;29087 B09024.40;29363 B09024.41;27763 B09024.75;29087 B09024.10;27\
      941 B09024.73;29363 B09024.12;33317 B09024.13;33398 B09024.14;33398 B09024.15;33956 B090\
      24.16;29661 B09024.65;34943 B09024.43;34943 B09024.44;35210 B09024.45;35679 B09024.46;35\
      705 B09024.47;35891 B09024.48;35933 B09024.49;35679 B09024.70;35891 B09024.26;35705 B090\
      24.27;35933 B09024.28;36161 B09024.29;36206 B09024.30;36206 B09024.31;36247 B09024.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07607 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (940925) 33554432, degreeTerms% "07607 1;07608 -\
    1;24642 -1;24913 -2;25445 -1;27771 -2;27950 -2;29105 -2;29381 -2;33324 -1;33407 -2;33963 -1;29\
    661 -1;34943 -2;35210 -1;35679 -2;35705 -2;35891 -2;35933 -2;36161 -1;36206 -2;36247 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07608 B09024.0;24642 B09024.66;24913 B09024.55;24913 B09024.61;25445 B09024.56;27771 B090\
      24.64;27950 B09024.79;29105 B09024.62;29381 B09024.58;27771 B09024.80;29105 B09024.18;27\
      950 B09024.74;29381 B09024.20;33324 B09024.21;33407 B09024.22;33407 B09024.23;33963 B090\
      24.24;29661 B09024.65;34943 B09024.43;34943 B09024.44;35210 B09024.45;35679 B09024.46;35\
      705 B09024.47;35891 B09024.48;35933 B09024.49;35679 B09024.70;35891 B09024.26;35705 B090\
      24.27;35933 B09024.28;36161 B09024.29;36206 B09024.30;36206 B09024.31;36247 B09024.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07612 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-594900542882556153892905910571)
    20282409603651670423947251286016, degreeTerms%
    "07612 1;07615 -1;17122 -1;17550 -1;19946 -1;20483 -2;20152 -1;23788 -1;23975 -1;24892 -1;\
      25435 -2;27942 -1;29364 -2;29104 -1;29380 -2;33399 -1;33957 -2;24911 -1;27949 -1;29088 -\
      1;33406 -1;34944 -1;35211 -1;35706 -1;35934 -2;35892 -1;36207 -1;36248 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07615 B09024.81;17122 B09024.50;17550 B09024.51;19946 B09024.78;20483 B09024.53;20152 B09\
      024.2;20483 B09024.82;23788 B09024.6;23975 B09024.8;24892 B09024.35;25435 B09024.37;2794\
      2 B09024.54;29364 B09024.41;29104 B09024.10;29380 B09024.12;33399 B09024.14;33957 B09024\
      .16;24911 B09024.55;25435 B09024.83;27949 B09024.79;29380 B09024.58;29088 B09024.18;2936\
      4 B09024.20;33406 B09024.22;33957 B09024.84;34944 B09024.43;35211 B09024.45;35706 B09024\
      .47;35934 B09024.49;35892 B09024.85;35934 B09024.86;36207 B09024.30;36248 B09024.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07612 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1968357) 67108864, degreeTerms% "07612 1;0\
    7615 -1;17122 -1;17550 -1;20152 -1;20483 -2;19946 -1;23788 -1;23975 -1;24911 -1;25435 -2;2\
    9088 -1;29364 -2;27949 -1;29380 -2;33406 -1;33957 -2;24892 -1;29104 -1;27942 -1;33399 -1;3\
    4944 -1;35211 -1;35892 -1;35934 -2;35706 -1;36207 -1;36248 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07615 B09024.81;17122 B09024.50;17550 B09024.51;19946 B09024.78;20483 B09024.53;20152 B09\
      024.2;20483 B09024.82;23788 B09024.6;23975 B09024.8;24892 B09024.35;25435 B09024.37;2794\
      2 B09024.54;29364 B09024.41;29104 B09024.10;29380 B09024.12;33399 B09024.14;33957 B09024\
      .16;24911 B09024.55;25435 B09024.83;27949 B09024.79;29380 B09024.58;29088 B09024.18;2936\
      4 B09024.20;33406 B09024.22;33957 B09024.84;34944 B09024.43;35211 B09024.45;35706 B09024\
      .47;35934 B09024.49;35892 B09024.85;35934 B09024.86;36207 B09024.30;36248 B09024.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07612 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (989760714086051070390450280239)
    20282409603651670423947251286016, degreeTerms%
    "07612 1;07614 -1;18981 -1;19946 -1;20152 -1;20483 -1;23658 -1;23788 -2;23975 -1;27764 -1;\
      27942 -1;29088 -1;29364 -1;33318 -2;33399 -2;33406 -2;33957 -2;27770 -1;27949 -1;29104 -\
      1;29380 -1;35680 -1;35706 -1;35892 -1;35934 -1;36162 -1;36207 -2;36248 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07614 B09024.81;18981 B09024.63;19946 B09024.78;20152 B09024.87;20483 B09024.53;23658 B09\
      024.5;23788 B09024.6;23788 B09024.88;23975 B09024.8;27764 B09024.38;27942 B09024.54;2908\
      8 B09024.40;29364 B09024.41;33318 B09024.13;33399 B09024.14;33406 B09024.15;33957 B09024\
      .16;27770 B09024.64;27949 B09024.79;29104 B09024.62;29380 B09024.58;33318 B09024.89;3340\
      6 B09024.22;33399 B09024.23;33957 B09024.84;35680 B09024.46;35706 B09024.47;35892 B09024\
      .48;35934 B09024.49;36162 B09024.29;36207 B09024.30;36207 B09024.90;36248 B09024.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09056
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09072


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07612 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (1637421) 33554432, degreeTerms% "07612 1;07614 -\
    1;18981 -1;20152 -1;19946 -1;20483 -1;23658 -1;23788 -2;23975 -1;27770 -1;29104 -1;27949 -1;29\
    380 -1;33318 -2;33399 -2;33406 -2;33957 -2;27764 -1;29088 -1;27942 -1;29364 -1;35680 -1;35892 \
    -1;35706 -1;35934 -1;36162 -1;36207 -2;36248 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07614 B09024.81;18981 B09024.63;19946 B09024.78;20152 B09024.87;20483 B09024.53;23658 B09\
      024.5;23788 B09024.6;23788 B09024.88;23975 B09024.8;27764 B09024.38;27942 B09024.54;2908\
      8 B09024.40;29364 B09024.41;33318 B09024.13;33399 B09024.14;33406 B09024.15;33957 B09024\
      .16;27770 B09024.64;27949 B09024.79;29104 B09024.62;29380 B09024.58;33318 B09024.89;3340\
      6 B09024.22;33399 B09024.23;33957 B09024.84;35680 B09024.46;35706 B09024.47;35892 B09024\
      .48;35934 B09024.49;36162 B09024.29;36207 B09024.30;36207 B09024.90;36248 B09024.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07612 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (4457267814809115222845591623489)
    40564819207303340847894502572032, degreeTerms%
    "07612 1;07613 -1;24632 -1;24892 -1;24911 -1;25435 -1;27764 -1;27942 -1;29088 -1;29364 -1;\
      27770 -1;29104 -1;27949 -1;29380 -1;33318 -1;33399 -1;33406 -1;33957 -1;29664 -1;34944 -\
      2;35211 -1;35680 -2;35706 -2;35892 -2;35934 -2;36162 -1;36207 -2;36248 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07613 B09024.81;24632 B09024.34;24892 B09024.35;24911 B09024.36;25435 B09024.37;27764 B09024.3\
    8;27942 B09024.54;29088 B09024.40;29364 B09024.41;27770 B09024.75;29104 B09024.10;27949 B09024\
    .73;29380 B09024.12;33318 B09024.13;33399 B09024.14;33406 B09024.15;33957 B09024.16;29664 B090\
    24.65;34944 B09024.43;34944 B09024.91;35211 B09024.45;35680 B09024.46;35706 B09024.47;35892 B0\
    9024.48;35934 B09024.49;35680 B09024.92;35892 B09024.85;35706 B09024.93;35934 B09024.86;36162 \
    B09024.29;36207 B09024.30;36207 B09024.90;36248 B09024.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07612 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (1843483) 16777216, degreeTerms% "07612 1;07613 -\
    1;24632 -1;24911 -1;24892 -1;25435 -1;27770 -1;27949 -1;29104 -1;29380 -1;27764 -1;29088 -1;27\
    942 -1;29364 -1;33318 -1;33406 -1;33399 -1;33957 -1;29664 -1;34944 -2;35211 -1;35680 -2;35706 \
    -2;35892 -2;35934 -2;36162 -1;36207 -2;36248 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07613 B09024.81;24632 B09024.34;24892 B09024.35;24911 B09024.36;25435 B09024.37;27764 B09024.3\
    8;27942 B09024.54;29088 B09024.40;29364 B09024.41;27770 B09024.75;29104 B09024.10;27949 B09024\
    .73;29380 B09024.12;33318 B09024.13;33399 B09024.14;33406 B09024.15;33957 B09024.16;29664 B090\
    24.65;34944 B09024.43;34944 B09024.91;35211 B09024.45;35680 B09024.46;35706 B09024.47;35892 B0\
    9024.48;35934 B09024.49;35680 B09024.92;35892 B09024.85;35706 B09024.93;35934 B09024.86;36162 \
    B09024.29;36207 B09024.30;36207 B09024.90;36248 B09024.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07616 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-50903) 8388608, degreeTerms% "07616 1;0762\
    2 -1;17123 -1;17551 -1;19944 -1;20485 -1;20153 -1;20498 -1;23789 -1;23978 -1;24894 -1;2543\
    6 -1;27940 -1;29366 -1;29125 -1;29401 -1;33403 -1;33961 -1;24915 -1;25446 -1;27948 -1;2938\
    3 -1;29129 -1;29405 -1;33411 -1;33967 -1;34947 -1;35214 -1;35707 -1;35935 -1;35907 -1;3595\
    8 -1;36208 -1;36249 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07622 B09024.0;17123 B09024.50;17551 B09024.51;19944 B09024.78;20485 B09024.53;20153 B090\
      24.2;20498 B09024.4;23789 B09024.6;23978 B09024.8;24894 B09024.35;25436 B09024.37;27940 \
      B09024.54;29366 B09024.41;29125 B09024.10;29401 B09024.12;33403 B09024.14;33961 B09024.1\
      6;24915 B09024.55;25446 B09024.56;27948 B09024.79;29383 B09024.58;29129 B09024.18;29405 \
      B09024.20;33411 B09024.22;33967 B09024.24;34947 B09024.43;35214 B09024.45;35707 B09024.4\
      7;35935 B09024.49;35907 B09024.26;35958 B09024.28;36208 B09024.30;36249 B09024.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07616 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-78548609489359630552799983072145)
    3833375415090165710126030493057024, degreeTerms%
    "07616 1;07621 -1;17133 -1;17551 -1;20161 -1;20485 -1;19951 -1;20498 -1;23797 -1;23978 -1;\
      24920 -1;25436 -1;29090 -1;29366 -1;27959 -1;29401 -1;33424 -1;33961 -1;24927 -1;25446 -\
      1;29107 -1;29383 -1;27962 -1;29405 -1;33429 -1;33967 -1;34956 -1;35214 -1;35893 -1;3593\
      5 -1;35724 -1;35958 -1;36214 -1;36249 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07621 B09024.0;17133 B09024.59;17551 B09024.51;20161 B09024.60;20485 B09024.53;19951 B090\
      24.3;20498 B09024.4;23797 B09024.7;23978 B09024.8;24920 B09024.36;25436 B09024.37;29090 \
      B09024.40;29366 B09024.41;27959 B09024.11;29401 B09024.12;33424 B09024.15;33961 B09024.1\
      6;24927 B09024.61;25446 B09024.56;29107 B09024.62;29383 B09024.58;27962 B09024.19;29405 \
      B09024.20;33429 B09024.23;33967 B09024.24;34956 B09024.44;35214 B09024.45;35893 B09024.4\
      8;35935 B09024.49;35724 B09024.27;35958 B09024.28;36214 B09024.31;36249 B09024.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07616 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-2196071) 16777216, degreeTerms% "07616 1;07\
    620 -1;18970 -1;19944 -1;20161 -1;20485 -1;23659 -1;23789 -1;23797 -1;23978 -1;27762 -1;27\
    940 -1;29090 -1;29366 -1;33322 -1;33403 -1;33424 -1;33961 -1;27769 -1;27948 -1;29107 -1;29\
    383 -1;33328 -1;33411 -1;33429 -1;33967 -1;35673 -1;35707 -1;35893 -1;35935 -1;36163 -1;36\
    208 -1;36214 -1;36249 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07620 B09024.0;18970 B09024.63;19944 B09024.78;20161 B09024.60;20485 B09024.53;23659 B090\
      24.5;23789 B09024.6;23797 B09024.7;23978 B09024.8;27762 B09024.38;27940 B09024.54;29090 \
      B09024.40;29366 B09024.41;33322 B09024.13;33403 B09024.14;33424 B09024.15;33961 B09024.1\
      6;27769 B09024.64;27948 B09024.79;29107 B09024.62;29383 B09024.58;33328 B09024.21;33411 \
      B09024.22;33429 B09024.23;33967 B09024.24;35673 B09024.77;35707 B09024.47;35893 B09024.4\
      8;35935 B09024.49;36163 B09024.29;36208 B09024.30;36214 B09024.31;36249 B09024.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07616 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-17954177) 67108864, degreeTerms% "07616 1;0\
    7619 -1;18972 -1;20153 -1;19951 -1;20498 -1;23659 -1;23789 -1;23797 -1;23978 -1;27775 -1;2\
    9125 -1;27959 -1;29401 -1;33322 -1;33403 -1;33424 -1;33961 -1;27777 -1;29129 -1;27962 -1;2\
    9405 -1;33328 -1;33411 -1;33429 -1;33967 -1;35674 -1;35907 -1;35724 -1;35958 -1;36163 -1;3\
    6208 -1;36214 -1;36249 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07619 B09024.0;18972 B09024.1;20153 B09024.2;19951 B09024.3;20498 B09024.4;23659 B09024.5;2378\
    9 B09024.6;23797 B09024.7;23978 B09024.8;27775 B09024.9;29125 B09024.10;27959 B09024.11;29401 \
    B09024.12;33322 B09024.13;33403 B09024.14;33424 B09024.15;33961 B09024.16;27777 B09024.17;2912\
    9 B09024.18;27962 B09024.19;29405 B09024.20;33328 B09024.21;33411 B09024.22;33429 B09024.23;33\
    967 B09024.24;35674 B09024.25;35907 B09024.26;35724 B09024.27;35958 B09024.28;36163 B09024.29;\
    36208 B09024.30;36214 B09024.31;36249 B09024.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07616 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (17335907) 67108864, degreeTerms% "07616 1;07\
    618 -1;24634 -1;24894 -1;24920 -1;25436 -1;27762 -1;27940 -1;29090 -1;29366 -1;27775 -1;29\
    125 -1;27959 -1;29401 -1;33322 -1;33403 -1;33424 -1;33961 -1;29666 -1;34947 -1;34956 -1;35\
    214 -1;35673 -1;35707 -1;35893 -1;35935 -1;35674 -1;35907 -1;35724 -1;35958 -1;36163 -1;36\
    208 -1;36214 -1;36249 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07618 B09024.0;24634 B09024.34;24894 B09024.35;24920 B09024.36;25436 B09024.37;27762 B090\
      24.38;27940 B09024.54;29090 B09024.40;29366 B09024.41;27775 B09024.9;29125 B09024.10;279\
      59 B09024.11;29401 B09024.12;33322 B09024.13;33403 B09024.14;33424 B09024.15;33961 B0902\
      4.16;29666 B09024.65;34947 B09024.43;34956 B09024.44;35214 B09024.45;35673 B09024.77;357\
      07 B09024.47;35893 B09024.48;35935 B09024.49;35674 B09024.25;35907 B09024.26;35724 B0902\
      4.27;35958 B09024.28;36163 B09024.29;36208 B09024.30;36214 B09024.31;36249 B09024.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07616 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (19508985) 67108864, degreeTerms% "07616 1;07\
    617 -1;24644 -1;24915 -1;24927 -1;25446 -1;27769 -1;27948 -1;29107 -1;29383 -1;27777 -1;29\
    129 -1;27962 -1;29405 -1;33328 -1;33411 -1;33429 -1;33967 -1;29666 -1;34947 -1;34956 -1;35\
    214 -1;35673 -1;35707 -1;35893 -1;35935 -1;35674 -1;35907 -1;35724 -1;35958 -1;36163 -1;36\
    208 -1;36214 -1;36249 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07617 B09024.0;24644 B09024.66;24915 B09024.55;24927 B09024.61;25446 B09024.56;27769 B090\
      24.64;27948 B09024.79;29107 B09024.62;29383 B09024.58;27777 B09024.17;29129 B09024.18;27\
      962 B09024.19;29405 B09024.20;33328 B09024.21;33411 B09024.22;33429 B09024.23;33967 B090\
      24.24;29666 B09024.65;34947 B09024.43;34956 B09024.44;35214 B09024.45;35673 B09024.77;35\
      707 B09024.47;35893 B09024.48;35935 B09024.49;35674 B09024.25;35907 B09024.26;35724 B090\
      24.27;35958 B09024.28;36163 B09024.29;36208 B09024.30;36214 B09024.31;36249 B09024.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07623 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1215463700419238637460550219063866009)
    24288266630011289939358529204009304064, degreeTerms%
    "07623 1;07626 -1;17134 -1;17552 -1;19949 -1;20501 -2;20163 -1;23799 -1;23982 -1;24930 -2;\
      25448 -2;27961 -2;29410 -4;29134 -2;33439 -2;33974 -2;34960 -1;35218 -1;35725 -1;35959 -\
      2;35908 -1;36215 -1;36250 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07626 B09024.67;17134 B09024.50;17552 B09024.51;19949 B09024.78;20501 B09024.53;20163 B09\
      024.2;20501 B09024.4;23799 B09024.6;23982 B09024.8;24930 B09024.35;25448 B09024.37;2796\
      1 B09024.54;29410 B09024.41;29134 B09024.10;29410 B09024.12;33439 B09024.14;33974 B09024\
      .16;24930 B09024.55;25448 B09024.56;27961 B09024.79;29410 B09024.58;29134 B09024.18;2941\
      0 B09024.20;33439 B09024.22;33974 B09024.24;34960 B09024.43;35218 B09024.45;35725 B09024\
      .47;35959 B09024.49;35908 B09024.26;35959 B09024.28;36215 B09024.30;36250 B09024.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07623 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1679175) 33554432, degreeTerms% "07623 1;0\
    7626 -1;17134 -1;17552 -1;20163 -1;20501 -2;19949 -1;23799 -1;23982 -1;24930 -2;25448 -2;2\
    9134 -2;29410 -4;27961 -2;33439 -2;33974 -2;34960 -1;35218 -1;35908 -1;35959 -2;35725 -1;3\
    6215 -1;36250 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07626 B09024.67;17134 B09024.50;17552 B09024.51;19949 B09024.78;20501 B09024.53;20163 B09\
      024.2;20501 B09024.4;23799 B09024.6;23982 B09024.8;24930 B09024.35;25448 B09024.37;2796\
      1 B09024.54;29410 B09024.41;29134 B09024.10;29410 B09024.12;33439 B09024.14;33974 B09024\
      .16;24930 B09024.55;25448 B09024.56;27961 B09024.79;29410 B09024.58;29134 B09024.18;2941\
      0 B09024.20;33439 B09024.22;33974 B09024.24;34960 B09024.43;35218 B09024.45;35725 B09024\
      .47;35959 B09024.49;35908 B09024.26;35959 B09024.28;36215 B09024.30;36250 B09024.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07623 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-4758405) 33554432, degreeTerms% "07623 1;0\
    7625 -1;18968 -1;19949 -1;20163 -1;20501 -1;23662 -1;23799 -2;23982 -1;27773 -2;27961 -2;2\
    9134 -2;29410 -2;33335 -2;33439 -4;33974 -2;35671 -1;35725 -1;35908 -1;35959 -1;36164 -1;3\
    6215 -2;36250 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07625 B09024.67;18968 B09024.63;19949 B09024.78;20163 B09024.60;20501 B09024.53;23662 B09\
      024.5;23799 B09024.6;23799 B09024.7;23982 B09024.8;27773 B09024.68;27961 B09024.54;2913\
      4 B09024.40;29410 B09024.41;33335 B09024.13;33439 B09024.14;33439 B09024.15;33974 B09024\
      .16;27773 B09024.69;27961 B09024.79;29134 B09024.62;29410 B09024.58;33335 B09024.21;3343\
      9 B09024.22;33439 B09024.23;33974 B09024.24;35671 B09024.77;35725 B09024.47;35908 B09024\
      .48;35959 B09024.49;36164 B09024.29;36215 B09024.30;36215 B09024.31;36250 B09024.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07623 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-4758405) 33554432, degreeTerms% "07623 1;0\
    7625 -1;18968 -1;20163 -1;19949 -1;20501 -1;23662 -1;23799 -2;23982 -1;27773 -2;29134 -2;2\
    7961 -2;29410 -2;33335 -2;33439 -4;33974 -2;35671 -1;35908 -1;35725 -1;35959 -1;36164 -1;3\
    6215 -2;36250 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07625 B09024.67;18968 B09024.63;19949 B09024.78;20163 B09024.60;20501 B09024.53;23662 B09\
      024.5;23799 B09024.6;23799 B09024.7;23982 B09024.8;27773 B09024.68;27961 B09024.54;2913\
      4 B09024.40;29410 B09024.41;33335 B09024.13;33439 B09024.14;33439 B09024.15;33974 B09024\
      .16;27773 B09024.69;27961 B09024.79;29134 B09024.62;29410 B09024.58;33335 B09024.21;3343\
      9 B09024.22;33439 B09024.23;33974 B09024.24;35671 B09024.77;35725 B09024.47;35908 B09024\
      .48;35959 B09024.49;36164 B09024.29;36215 B09024.30;36215 B09024.31;36250 B09024.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07623 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (1997106343119550961842535058661)
    40564819207303340847894502572032, degreeTerms%
    "07623 1;07624 -1;24647 -1;24930 -2;25448 -1;27773 -2;27961 -2;29134 -2;29410 -2;33335 -1;\
      33439 -2;33974 -1;29673 -1;34960 -2;35218 -1;35671 -2;35725 -2;35908 -2;35959 -2;36164 -\
      1;36215 -2;36250 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07624 B09024.33;24647 B09024.34;24930 B09024.35;24930 B09024.36;25448 B09024.37;27773 B09024.6\
    8;27961 B09024.54;29134 B09024.40;29410 B09024.41;27773 B09024.9;29134 B09024.10;27961 B09024.\
    73;29410 B09024.12;33335 B09024.13;33439 B09024.14;33439 B09024.15;33974 B09024.16;29673 B0902\
    4.65;34960 B09024.43;34960 B09024.44;35218 B09024.45;35671 B09024.77;35725 B09024.47;35908 B09\
    024.48;35959 B09024.49;35671 B09024.25;35908 B09024.26;35725 B09024.27;35959 B09024.28;36164 B\
    09024.29;36215 B09024.30;36215 B09024.31;36250 B09024.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (3303935) 67108864, degreeTerms% "07623 1;07624 \
    -1;24647 -1;24930 -2;25448 -1;27773 -2;27961 -2;29134 -2;29410 -2;33335 -1;33439 -2;33974 -1;2\
    9673 -1;34960 -2;35218 -1;35671 -2;35725 -2;35908 -2;35959 -2;36164 -1;36215 -2;36250 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07627 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-407651) 67108864, degreeTerms% "07627 1;07630 \
    -1;17135 -1;17553 -1;19952 -1;20502 -2;20166 -1;23803 -1;23983 -1;24931 -2;25451 -2;27965 -2;2\
    9413 -4;29137 -2;33440 -2;33975 -2;34961 -1;35219 -1;35726 -1;35960 -2;35909 -1;36319 -1;3637\
    0 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07630 B09024.94;17135 B09024.95;17553 B09024.96;19952 B09024.97;20502 B09024.98;20166 B09\
      024.99;20502 B09024.100;23803 B09024.101;23983 B09024.102;24931 B09024.103;25451 B09024.\
      104;27965 B09024.105;29413 B09024.106;29137 B09024.107;29413 B09024.108;33440 B09024.109\
      \x3b33975 B09024.110;24931 B09024.111;25451 B09024.112;27965 B09024.113;29413 B09024.114\
      \x3b29137 B09024.115;29413 B09024.116;33440 B09024.117;33975 B09024.118;34961 B09024.119\
      \x3b35219 B09024.120;35726 B09024.121;35960 B09024.122;35909 B09024.123;35960 B09024.124\
      \x3b36319 B09024.125;36370 B09024.126"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09072
end
end

/- ENReplay.Batches.Degree.B0142 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows09088


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07627 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-407651) 67108864, degreeTerms% "07627 1;07630 -\
    1;17135 -1;17553 -1;20166 -1;20502 -2;19952 -1;23803 -1;23983 -1;24931 -2;25451 -2;29137 -2;29\
    413 -4;27965 -2;33440 -2;33975 -2;34961 -1;35219 -1;35909 -1;35960 -2;35726 -1;36319 -1;36370 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07630 B09024.94;17135 B09024.95;17553 B09024.96;19952 B09024.97;20502 B09024.98;20166 B09\
      024.99;20502 B09024.100;23803 B09024.101;23983 B09024.102;24931 B09024.103;25451 B09024.\
      104;27965 B09024.105;29413 B09024.106;29137 B09024.107;29413 B09024.108;33440 B09024.109\
      \x3b33975 B09024.110;24931 B09024.111;25451 B09024.112;27965 B09024.113;29413 B09024.114\
      \x3b29137 B09024.115;29413 B09024.116;33440 B09024.117;33975 B09024.118;34961 B09024.119\
      \x3b35219 B09024.120;35726 B09024.121;35960 B09024.122;35909 B09024.123;35960 B09024.124\
      \x3b36319 B09024.125;36370 B09024.126"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07627 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-959019) 67108864, degreeTerms% "07627 1;07629 -\
    1;19453 -1;19952 -1;20166 -1;20502 -1;23666 -1;23803 -2;23983 -1;27813 -2;27965 -2;29137 -2;29\
    413 -2;33336 -2;33440 -4;33975 -2;35684 -1;35726 -1;35909 -1;35960 -1;36267 -1;36319 -2;36370 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07629 B09024.94;19453 B09024.127;19952 B09024.97;20166 B09024.128;20502 B09024.98;23666 B09024\
    .129;23803 B09024.101;23803 B09024.130;23983 B09024.102;27813 B09024.131;27965 B09024.105;2913\
    7 B09024.132;29413 B09024.106;33336 B09024.133;33440 B09024.109;33440 B09024.134;33975 B09024.\
    110;27813 B09024.135;27965 B09024.113;29137 B09024.136;29413 B09024.114;33336 B09024.137;3344\
    0 B09024.117;33440 B09024.138;33975 B09024.118;35684 B09024.139;35726 B09024.121;35909 B09024.\
    140;35960 B09024.122;36267 B09024.141;36319 B09024.125;36319 B09024.142;36370 B09024.126"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07627 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-959019) 67108864, degreeTerms% "07627 1;07629 -\
    1;19453 -1;20166 -1;19952 -1;20502 -1;23666 -1;23803 -2;23983 -1;27813 -2;29137 -2;27965 -2;29\
    413 -2;33336 -2;33440 -4;33975 -2;35684 -1;35909 -1;35726 -1;35960 -1;36267 -1;36319 -2;36370 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07629 B09024.94;19453 B09024.127;19952 B09024.97;20166 B09024.128;20502 B09024.98;23666 B09024\
    .129;23803 B09024.101;23803 B09024.130;23983 B09024.102;27813 B09024.131;27965 B09024.105;2913\
    7 B09024.132;29413 B09024.106;33336 B09024.133;33440 B09024.109;33440 B09024.134;33975 B09024.\
    110;27813 B09024.135;27965 B09024.113;29137 B09024.136;29413 B09024.114;33336 B09024.137;3344\
    0 B09024.117;33440 B09024.138;33975 B09024.118;35684 B09024.139;35726 B09024.121;35909 B09024.\
    140;35960 B09024.122;36267 B09024.141;36319 B09024.125;36319 B09024.142;36370 B09024.126"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07627 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (286987) 67108864, degreeTerms% "07627 1;0762\
    8 -1;24648 -1;24931 -2;25451 -1;27813 -2;27965 -2;29137 -2;29413 -2;33336 -1;33440 -2;3397\
    5 -1;34905 -1;34961 -2;35219 -1;35684 -2;35726 -2;35909 -2;35960 -2;36267 -1;36319 -2;3637\
    0 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07628 B09024.143;24648 B09024.144;24931 B09024.103;24931 B09024.145;25451 B09024.104;27813 B09\
    024.131;27965 B09024.105;29137 B09024.132;29413 B09024.106;27813 B09024.146;29137 B09024.107;2\
    7965 B09024.147;29413 B09024.108;33336 B09024.133;33440 B09024.109;33440 B09024.134;33975 B090\
    24.110;34905 B09024.148;34961 B09024.119;34961 B09024.149;35219 B09024.120;35684 B09024.139;35\
    726 B09024.121;35909 B09024.140;35960 B09024.122;35684 B09024.150;35909 B09024.123;35726 B0902\
    4.151;35960 B09024.124;36267 B09024.141;36319 B09024.125;36319 B09024.142;36370 B09024.126"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (286987) 67108864, degreeTerms% "07627 1;0762\
    8 -1;24648 -1;24931 -2;25451 -1;27813 -2;27965 -2;29137 -2;29413 -2;33336 -1;33440 -2;3397\
    5 -1;34905 -1;34961 -2;35219 -1;35684 -2;35726 -2;35909 -2;35960 -2;36267 -1;36319 -2;3637\
    0 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07631 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (648415) 33554432, degreeTerms% "07631 1;0763\
    6 -1;17136 -1;17554 -1;19953 -1;20504 -1;20167 -1;20506 -1;23804 -1;23985 -1;24933 -2;2545\
    3 -2;27968 -2;29416 -2;29141 -2;29418 -2;33442 -2;33977 -2;34963 -1;35221 -1;35728 -1;3596\
    2 -1;35913 -1;35965 -1;36320 -1;36371 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07636 B09024.152;17136 B09024.95;17554 B09024.96;19953 B09024.97;20504 B09024.98;20167 B0\
      9024.99;20506 B09024.100;23804 B09024.101;23985 B09024.102;24933 B09024.103;25453 B09024\
      .104;27968 B09024.105;29416 B09024.106;29141 B09024.107;29418 B09024.108;33442 B09024.10\
      9;33977 B09024.110;24933 B09024.111;25453 B09024.112;27968 B09024.113;29416 B09024.114;2\
      9141 B09024.115;29418 B09024.116;33442 B09024.117;33977 B09024.118;34963 B09024.119;3522\
      1 B09024.120;35728 B09024.121;35962 B09024.122;35913 B09024.123;35965 B09024.124;36320 B\
      09024.125;36371 B09024.126"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07631 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-401071) 33554432, degreeTerms% "07631 1;07635 -\
    1;17139 -1;17554 -1;20170 -1;20504 -1;19955 -1;20506 -1;23806 -1;23985 -1;24937 -2;25453 -2;29\
    139 -2;29416 -2;27970 -2;29418 -2;33445 -2;33977 -2;34965 -1;35221 -1;35910 -1;35962 -1;35730 \
    -1;35965 -1;36322 -1;36371 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07635 B09024.152;17139 B09024.153;17554 B09024.96;20170 B09024.128;20504 B09024.98;19955 B0902\
    4.154;20506 B09024.100;23806 B09024.130;23985 B09024.102;24937 B09024.145;25453 B09024.104;291\
    39 B09024.132;29416 B09024.106;27970 B09024.147;29418 B09024.108;33445 B09024.134;33977 B09024\
    .110;24937 B09024.155;25453 B09024.112;29139 B09024.136;29416 B09024.114;27970 B09024.156;2941\
    8 B09024.116;33445 B09024.138;33977 B09024.118;34965 B09024.149;35221 B09024.120;35910 B09024.\
    140;35962 B09024.122;35730 B09024.151;35965 B09024.124;36322 B09024.142;36371 B09024.126"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07631 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (57547) 33554432, degreeTerms% "07631 1;0763\
    4 -1;19455 -1;19953 -1;20170 -1;20504 -1;23667 -1;23804 -1;23806 -1;23985 -1;27816 -2;2796\
    8 -2;29139 -2;29416 -2;33337 -2;33442 -2;33445 -2;33977 -2;35685 -1;35728 -1;35910 -1;3596\
    2 -1;36268 -1;36320 -1;36322 -1;36371 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07634 B09024.152;19455 B09024.127;19953 B09024.97;20170 B09024.128;20504 B09024.98;23667 B0902\
    4.129;23804 B09024.101;23806 B09024.130;23985 B09024.102;27816 B09024.131;27968 B09024.105;291\
    39 B09024.132;29416 B09024.106;33337 B09024.133;33442 B09024.109;33445 B09024.134;33977 B09024\
    .110;27816 B09024.135;27968 B09024.113;29139 B09024.136;29416 B09024.114;33337 B09024.137;3344\
    2 B09024.117;33445 B09024.138;33977 B09024.118;35685 B09024.139;35728 B09024.121;35910 B09024.\
    140;35962 B09024.122;36268 B09024.141;36320 B09024.125;36322 B09024.142;36371 B09024.126"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07631 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-181699) 16777216, degreeTerms% "07631 1;07633 -\
    1;19438 -1;20167 -1;19955 -1;20506 -1;23667 -1;23804 -1;23806 -1;23985 -1;27817 -2;29141 -2;27\
    970 -2;29418 -2;33337 -2;33442 -2;33445 -2;33977 -2;35687 -1;35913 -1;35730 -1;35965 -1;36268 \
    -1;36320 -1;36322 -1;36371 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07633 B09024.152;19438 B09024.157;20167 B09024.99;19955 B09024.154;20506 B09024.100;23667 B090\
    24.129;23804 B09024.101;23806 B09024.130;23985 B09024.102;27817 B09024.146;29141 B09024.107;27\
    970 B09024.147;29418 B09024.108;33337 B09024.133;33442 B09024.109;33445 B09024.134;33977 B0902\
    4.110;27817 B09024.158;29141 B09024.115;27970 B09024.156;29418 B09024.116;33337 B09024.137;334\
    42 B09024.117;33445 B09024.138;33977 B09024.118;35687 B09024.150;35913 B09024.123;35730 B09024\
    .151;35965 B09024.124;36268 B09024.141;36320 B09024.125;36322 B09024.142;36371 B09024.126"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07631 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-220513) 16777216, degreeTerms% "07631 1;07632 -\
    1;24650 -1;24933 -1;24937 -1;25453 -1;27816 -1;27968 -1;29139 -1;29416 -1;27817 -1;29141 -1;27\
    970 -1;29418 -1;33337 -1;33442 -1;33445 -1;33977 -1;34906 -1;34963 -1;34965 -1;35221 -1;35685 \
    -1;35728 -1;35910 -1;35962 -1;35687 -1;35913 -1;35730 -1;35965 -1;36268 -1;36320 -1;36322 -1;3\
    6371 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07632 B09024.143;24650 B09024.144;24933 B09024.103;24937 B09024.145;25453 B09024.104;27816 B09\
    024.131;27968 B09024.105;29139 B09024.132;29416 B09024.106;27817 B09024.146;29141 B09024.107;2\
    7970 B09024.147;29418 B09024.108;33337 B09024.133;33442 B09024.109;33445 B09024.134;33977 B090\
    24.110;34906 B09024.148;34963 B09024.119;34965 B09024.149;35221 B09024.120;35685 B09024.139;35\
    728 B09024.121;35910 B09024.140;35962 B09024.122;35687 B09024.150;35913 B09024.123;35730 B0902\
    4.151;35965 B09024.124;36268 B09024.141;36320 B09024.125;36322 B09024.142;36371 B09024.126"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-220513) 16777216, degreeTerms% "07631 1;07\
    632 -1;24650 -1;24933 -1;24937 -1;25453 -1;27816 -1;27968 -1;29139 -1;29416 -1;27817 -1;29\
    141 -1;27970 -1;29418 -1;33337 -1;33442 -1;33445 -1;33977 -1;34906 -1;34963 -1;34965 -1;35\
    221 -1;35685 -1;35728 -1;35910 -1;35962 -1;35687 -1;35913 -1;35730 -1;35965 -1;36268 -1;36\
    320 -1;36322 -1;36371 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07637 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-91747) 16777216, degreeTerms% "07637 1;07643 -\
    1;17137 -1;17555 -1;19954 -1;20505 -1;20169 -1;20508 -1;23805 -1;23986 -1;24932 -1;25452 -1;27\
    967 -1;29415 -1;29143 -1;29420 -1;33443 -1;33978 -1;24935 -1;25454 -1;27969 -1;29417 -1;29144 \
    -1;29421 -1;33444 -1;33979 -1;34964 -1;35222 -1;35729 -1;35963 -1;35914 -1;35966 -1;36321 -1;3\
    6372 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07643 B09024.152;17137 B09024.95;17555 B09024.96;19954 B09024.97;20505 B09024.98;20169 B0\
      9024.99;20508 B09024.100;23805 B09024.101;23986 B09024.102;24932 B09024.103;25452 B09024\
      .104;27967 B09024.105;29415 B09024.106;29143 B09024.107;29420 B09024.108;33443 B09024.10\
      9;33978 B09024.110;24935 B09024.111;25454 B09024.112;27969 B09024.113;29417 B09024.114;2\
      9144 B09024.115;29421 B09024.116;33444 B09024.117;33979 B09024.118;34964 B09024.119;3522\
      2 B09024.120;35729 B09024.121;35963 B09024.122;35914 B09024.123;35966 B09024.124;36321 B\
      09024.125;36372 B09024.126"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07637 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-21731) 8388608, degreeTerms% "07637 1;0764\
    2 -1;17140 -1;17555 -1;20171 -1;20505 -1;19956 -1;20508 -1;23807 -1;23986 -1;24936 -1;2545\
    2 -1;29138 -1;29415 -1;27971 -1;29420 -1;33446 -1;33978 -1;24938 -1;25454 -1;29140 -1;2941\
    7 -1;27972 -1;29421 -1;33447 -1;33979 -1;34966 -1;35222 -1;35911 -1;35963 -1;35731 -1;3596\
    6 -1;36323 -1;36372 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07642 B09024.152;17140 B09024.153;17555 B09024.96;20171 B09024.128;20505 B09024.98;19956 B0902\
    4.154;20508 B09024.100;23807 B09024.130;23986 B09024.102;24936 B09024.145;25452 B09024.104;291\
    38 B09024.132;29415 B09024.106;27971 B09024.147;29420 B09024.108;33446 B09024.134;33978 B09024\
    .110;24938 B09024.155;25454 B09024.112;29140 B09024.136;29417 B09024.114;27972 B09024.156;2942\
    1 B09024.116;33447 B09024.138;33979 B09024.118;34966 B09024.149;35222 B09024.120;35911 B09024.\
    140;35963 B09024.122;35731 B09024.151;35966 B09024.124;36323 B09024.142;36372 B09024.126"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07637 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-258185) 67108864, degreeTerms% "07637 1;07\
    641 -1;19454 -1;19954 -1;20171 -1;20505 -1;23668 -1;23805 -1;23807 -1;23986 -1;27814 -1;27\
    967 -1;29138 -1;29415 -1;33338 -1;33443 -1;33446 -1;33978 -1;27815 -1;27969 -1;29140 -1;29\
    417 -1;33339 -1;33444 -1;33447 -1;33979 -1;35686 -1;35729 -1;35911 -1;35963 -1;36269 -1;36\
    321 -1;36323 -1;36372 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07641 B09024.152;19454 B09024.127;19954 B09024.97;20171 B09024.128;20505 B09024.98;23668 B0902\
    4.129;23805 B09024.101;23807 B09024.130;23986 B09024.102;27814 B09024.131;27967 B09024.105;291\
    38 B09024.132;29415 B09024.106;33338 B09024.133;33443 B09024.109;33446 B09024.134;33978 B09024\
    .110;27815 B09024.135;27969 B09024.113;29140 B09024.136;29417 B09024.114;33339 B09024.137;3344\
    4 B09024.117;33447 B09024.138;33979 B09024.118;35686 B09024.139;35729 B09024.121;35911 B09024.\
    140;35963 B09024.122;36269 B09024.141;36321 B09024.125;36323 B09024.142;36372 B09024.126"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07637 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (556689) 67108864, degreeTerms% "07637 1;07640 -\
    1;19456 -1;20169 -1;19956 -1;20508 -1;23668 -1;23805 -1;23807 -1;23986 -1;27820 -1;29143 -1;27\
    971 -1;29420 -1;33338 -1;33443 -1;33446 -1;33978 -1;27821 -1;29144 -1;27972 -1;29421 -1;33339 \
    -1;33444 -1;33447 -1;33979 -1;35688 -1;35914 -1;35731 -1;35966 -1;36269 -1;36321 -1;36323 -1;3\
    6372 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07640 B09024.152;19456 B09024.157;20169 B09024.99;19956 B09024.154;20508 B09024.100;23668 B090\
    24.129;23805 B09024.101;23807 B09024.130;23986 B09024.102;27820 B09024.146;29143 B09024.107;27\
    971 B09024.147;29420 B09024.108;33338 B09024.133;33443 B09024.109;33446 B09024.134;33978 B0902\
    4.110;27821 B09024.158;29144 B09024.115;27972 B09024.156;29421 B09024.116;33339 B09024.137;334\
    44 B09024.117;33447 B09024.138;33979 B09024.118;35688 B09024.150;35914 B09024.123;35731 B09024\
    .151;35966 B09024.124;36269 B09024.141;36321 B09024.125;36323 B09024.142;36372 B09024.126"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07637 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (685933) 67108864, degreeTerms% "07637 1;07639 -\
    1;24649 -1;24932 -1;24936 -1;25452 -1;27814 -1;27967 -1;29138 -1;29415 -1;27820 -1;29143 -1;27\
    971 -1;29420 -1;33338 -1;33443 -1;33446 -1;33978 -1;34907 -1;34964 -1;34966 -1;35222 -1;35686 \
    -1;35729 -1;35911 -1;35963 -1;35688 -1;35914 -1;35731 -1;35966 -1;36269 -1;36321 -1;36323 -1;3\
    6372 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07639 B09024.152;24649 B09024.144;24932 B09024.103;24936 B09024.145;25452 B09024.104;27814 B09\
    024.131;27967 B09024.105;29138 B09024.132;29415 B09024.106;27820 B09024.146;29143 B09024.107;2\
    7971 B09024.147;29420 B09024.108;33338 B09024.133;33443 B09024.109;33446 B09024.134;33978 B090\
    24.110;34907 B09024.148;34964 B09024.119;34966 B09024.149;35222 B09024.120;35686 B09024.139;35\
    729 B09024.121;35911 B09024.140;35963 B09024.122;35688 B09024.150;35914 B09024.123;35731 B0902\
    4.151;35966 B09024.124;36269 B09024.141;36321 B09024.125;36323 B09024.142;36372 B09024.126"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09088
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09104


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07637 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (20905) 67108864, degreeTerms% "07637 1;0763\
    8 -1;24651 -1;24935 -1;24938 -1;25454 -1;27815 -1;27969 -1;29140 -1;29417 -1;27821 -1;2914\
    4 -1;27972 -1;29421 -1;33339 -1;33444 -1;33447 -1;33979 -1;34907 -1;34964 -1;34966 -1;3522\
    2 -1;35686 -1;35729 -1;35911 -1;35963 -1;35688 -1;35914 -1;35731 -1;35966 -1;36269 -1;3632\
    1 -1;36323 -1;36372 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07638 B09024.152;24651 B09024.159;24935 B09024.111;24938 B09024.155;25454 B09024.112;27815 B09\
    024.135;27969 B09024.113;29140 B09024.136;29417 B09024.114;27821 B09024.158;29144 B09024.115;2\
    7972 B09024.156;29421 B09024.116;33339 B09024.137;33444 B09024.117;33447 B09024.138;33979 B090\
    24.118;34907 B09024.148;34964 B09024.119;34966 B09024.149;35222 B09024.120;35686 B09024.139;35\
    729 B09024.121;35911 B09024.140;35963 B09024.122;35688 B09024.150;35914 B09024.123;35731 B0902\
    4.151;35966 B09024.124;36269 B09024.141;36321 B09024.125;36323 B09024.142;36372 B09024.126"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07644 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-591569) 67108864, degreeTerms% "07644 1;07647 -\
    1;17141 -1;17556 -1;19957 -1;20510 -2;20172 -1;23808 -1;23988 -1;24940 -2;25455 -2;27974 -2;29\
    423 -4;29146 -2;33451 -2;33982 -2;34968 -1;35224 -1;35734 -1;35969 -2;35917 -1;36324 -1;36373 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07647 B09024.94;17141 B09024.95;17556 B09024.96;19957 B09024.97;20510 B09024.98;20172 B09\
      024.99;20510 B09024.100;23808 B09024.101;23988 B09024.102;24940 B09024.103;25455 B09024.\
      104;27974 B09024.105;29423 B09024.106;29146 B09024.107;29423 B09024.108;33451 B09024.109\
      \x3b33982 B09024.110;24940 B09024.111;25455 B09024.112;27974 B09024.113;29423 B09024.114\
      \x3b29146 B09024.115;29423 B09024.116;33451 B09024.117;33982 B09024.118;34968 B09024.119\
      \x3b35224 B09024.120;35734 B09024.121;35969 B09024.122;35917 B09024.123;35969 B09024.124\
      \x3b36324 B09024.125;36373 B09024.126"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07644 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-591569) 67108864, degreeTerms% "07644 1;07647 -\
    1;17141 -1;17556 -1;20172 -1;20510 -2;19957 -1;23808 -1;23988 -1;24940 -2;25455 -2;29146 -2;29\
    423 -4;27974 -2;33451 -2;33982 -2;34968 -1;35224 -1;35917 -1;35969 -2;35734 -1;36324 -1;36373 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07647 B09024.94;17141 B09024.95;17556 B09024.96;19957 B09024.97;20510 B09024.98;20172 B09\
      024.99;20510 B09024.100;23808 B09024.101;23988 B09024.102;24940 B09024.103;25455 B09024.\
      104;27974 B09024.105;29423 B09024.106;29146 B09024.107;29423 B09024.108;33451 B09024.109\
      \x3b33982 B09024.110;24940 B09024.111;25455 B09024.112;27974 B09024.113;29423 B09024.114\
      \x3b29146 B09024.115;29423 B09024.116;33451 B09024.117;33982 B09024.118;34968 B09024.119\
      \x3b35224 B09024.120;35734 B09024.121;35969 B09024.122;35917 B09024.123;35969 B09024.124\
      \x3b36324 B09024.125;36373 B09024.126"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07644 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-358281) 67108864, degreeTerms% "07644 1;07646 -\
    1;19444 -1;19957 -1;20172 -1;20510 -1;23669 -1;23808 -2;23988 -1;27819 -2;27974 -2;29146 -2;29\
    423 -2;33342 -2;33451 -4;33982 -2;35691 -1;35734 -1;35917 -1;35969 -1;36270 -1;36324 -2;36373 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07646 B09024.94;19444 B09024.127;19957 B09024.97;20172 B09024.128;20510 B09024.98;23669 B09024\
    .129;23808 B09024.101;23808 B09024.130;23988 B09024.102;27819 B09024.131;27974 B09024.105;2914\
    6 B09024.132;29423 B09024.106;33342 B09024.133;33451 B09024.109;33451 B09024.134;33982 B09024.\
    110;27819 B09024.135;27974 B09024.113;29146 B09024.136;29423 B09024.114;33342 B09024.137;3345\
    1 B09024.117;33451 B09024.138;33982 B09024.118;35691 B09024.139;35734 B09024.121;35917 B09024.\
    140;35969 B09024.122;36270 B09024.141;36324 B09024.125;36324 B09024.142;36373 B09024.126"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07644 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-358281) 67108864, degreeTerms% "07644 1;07646 -\
    1;19444 -1;20172 -1;19957 -1;20510 -1;23669 -1;23808 -2;23988 -1;27819 -2;29146 -2;27974 -2;29\
    423 -2;33342 -2;33451 -4;33982 -2;35691 -1;35917 -1;35734 -1;35969 -1;36270 -1;36324 -2;36373 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07646 B09024.94;19444 B09024.127;19957 B09024.97;20172 B09024.128;20510 B09024.98;23669 B09024\
    .129;23808 B09024.101;23808 B09024.130;23988 B09024.102;27819 B09024.131;27974 B09024.105;2914\
    6 B09024.132;29423 B09024.106;33342 B09024.133;33451 B09024.109;33451 B09024.134;33982 B09024.\
    110;27819 B09024.135;27974 B09024.113;29146 B09024.136;29423 B09024.114;33342 B09024.137;3345\
    1 B09024.117;33451 B09024.138;33982 B09024.118;35691 B09024.139;35734 B09024.121;35917 B09024.\
    140;35969 B09024.122;36270 B09024.141;36324 B09024.125;36324 B09024.142;36373 B09024.126"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07644 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (350841) 67108864, degreeTerms% "07644 1;0764\
    5 -1;24653 -1;24940 -2;25455 -1;27819 -2;27974 -2;29146 -2;29423 -2;33342 -1;33451 -2;3398\
    2 -1;34909 -1;34968 -2;35224 -1;35691 -2;35734 -2;35917 -2;35969 -2;36270 -1;36324 -2;3637\
    3 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07645 B09024.143;24653 B09024.144;24940 B09024.103;24940 B09024.145;25455 B09024.104;27819 B09\
    024.131;27974 B09024.105;29146 B09024.132;29423 B09024.106;27819 B09024.146;29146 B09024.107;2\
    7974 B09024.147;29423 B09024.108;33342 B09024.133;33451 B09024.109;33451 B09024.134;33982 B090\
    24.110;34909 B09024.148;34968 B09024.119;34968 B09024.149;35224 B09024.120;35691 B09024.139;35\
    734 B09024.121;35917 B09024.140;35969 B09024.122;35691 B09024.150;35917 B09024.123;35734 B0902\
    4.151;35969 B09024.124;36270 B09024.141;36324 B09024.125;36324 B09024.142;36373 B09024.126"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (350841) 67108864, degreeTerms% "07644 1;0764\
    5 -1;24653 -1;24940 -2;25455 -1;27819 -2;27974 -2;29146 -2;29423 -2;33342 -1;33451 -2;3398\
    2 -1;34909 -1;34968 -2;35224 -1;35691 -2;35734 -2;35917 -2;35969 -2;36270 -1;36324 -2;3637\
    3 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07648 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (84619) 8388608, degreeTerms% "07648 1;07653 \
    -1;17142 -1;17557 -1;19958 -1;20519 -1;20174 -1;20534 -1;23810 -1;23998 -1;24950 -2;25467 \
    -2;27995 -2;29446 -2;29175 -2;29463 -2;33463 -2;33995 -2;34976 -1;35233 -1;35735 -1;35970 \
    -1;35942 -1;35987 -1;36325 -1;36374 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07653 B09024.152;17142 B09024.95;17557 B09024.96;19958 B09024.97;20519 B09024.98;20174 B0\
      9024.99;20534 B09024.100;23810 B09024.101;23998 B09024.102;24950 B09024.103;25467 B09024\
      .104;27995 B09024.105;29446 B09024.106;29175 B09024.107;29463 B09024.108;33463 B09024.10\
      9;33995 B09024.110;24950 B09024.111;25467 B09024.112;27995 B09024.113;29446 B09024.114;2\
      9175 B09024.115;29463 B09024.116;33463 B09024.117;33995 B09024.118;34976 B09024.119;3523\
      3 B09024.120;35735 B09024.121;35970 B09024.122;35942 B09024.123;35987 B09024.124;36325 B\
      09024.125;36374 B09024.126"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07648 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-713001) 67108864, degreeTerms% "07648 1;07652 -\
    1;17159 -1;17557 -1;20194 -1;20519 -1;19971 -1;20534 -1;23825 -1;23998 -1;24976 -2;25467 -2;29\
    158 -2;29446 -2;28010 -2;29463 -2;33490 -2;33995 -2;34990 -1;35233 -1;35918 -1;35970 -1;35746 \
    -1;35987 -1;36336 -1;36374 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07652 B09024.152;17159 B09024.153;17557 B09024.96;20194 B09024.128;20519 B09024.98;19971 B0902\
    4.154;20534 B09024.100;23825 B09024.130;23998 B09024.102;24976 B09024.145;25467 B09024.104;291\
    58 B09024.132;29446 B09024.106;28010 B09024.147;29463 B09024.108;33490 B09024.134;33995 B09024\
    .110;24976 B09024.155;25467 B09024.112;29158 B09024.136;29446 B09024.114;28010 B09024.156;2946\
    3 B09024.116;33490 B09024.138;33995 B09024.118;34990 B09024.149;35233 B09024.120;35918 B09024.\
    140;35970 B09024.122;35746 B09024.151;35987 B09024.124;36336 B09024.142;36374 B09024.126"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07648 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-3519271) 67108864, degreeTerms% "07648 1;07651 \
    -1;19462 -1;19958 -1;20194 -1;20519 -1;23671 -1;23810 -1;23825 -1;23998 -1;27840 -2;27995 -2;2\
    9158 -2;29446 -2;33343 -2;33463 -2;33490 -2;33995 -2;35692 -1;35735 -1;35918 -1;35970 -1;3627\
    1 -1;36325 -1;36336 -1;36374 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07651 B09024.152;19462 B09024.127;19958 B09024.97;20194 B09024.128;20519 B09024.98;23671 B0902\
    4.129;23810 B09024.101;23825 B09024.130;23998 B09024.102;27840 B09024.131;27995 B09024.105;291\
    58 B09024.132;29446 B09024.106;33343 B09024.133;33463 B09024.109;33490 B09024.134;33995 B09024\
    .110;27840 B09024.135;27995 B09024.113;29158 B09024.136;29446 B09024.114;33343 B09024.137;3346\
    3 B09024.117;33490 B09024.138;33995 B09024.118;35692 B09024.139;35735 B09024.121;35918 B09024.\
    140;35970 B09024.122;36271 B09024.141;36325 B09024.125;36336 B09024.142;36374 B09024.126"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07648 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-558041) 33554432, degreeTerms% "07648 1;07650 \
    -1;19435 -1;20174 -1;19971 -1;20534 -1;23671 -1;23810 -1;23825 -1;23998 -1;27847 -2;29175 -2;2\
    8010 -2;29463 -2;33343 -2;33463 -2;33490 -2;33995 -2;35708 -1;35942 -1;35746 -1;35987 -1;3627\
    1 -1;36325 -1;36336 -1;36374 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07650 B09024.152;19435 B09024.157;20174 B09024.99;19971 B09024.154;20534 B09024.100;23671 B090\
    24.129;23810 B09024.101;23825 B09024.130;23998 B09024.102;27847 B09024.146;29175 B09024.107;28\
    010 B09024.147;29463 B09024.108;33343 B09024.133;33463 B09024.109;33490 B09024.134;33995 B0902\
    4.110;27847 B09024.158;29175 B09024.115;28010 B09024.156;29463 B09024.116;33343 B09024.137;334\
    63 B09024.117;33490 B09024.138;33995 B09024.118;35708 B09024.150;35942 B09024.123;35746 B09024\
    .151;35987 B09024.124;36271 B09024.141;36325 B09024.125;36336 B09024.142;36374 B09024.126"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07648 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (115959) 16777216, degreeTerms% "07648 1;07649 -\
    1;24662 -1;24950 -1;24976 -1;25467 -1;27840 -1;27995 -1;29158 -1;29446 -1;27847 -1;29175 -1;28\
    010 -1;29463 -1;33343 -1;33463 -1;33490 -1;33995 -1;34910 -1;34976 -1;34990 -1;35233 -1;35692 \
    -1;35735 -1;35918 -1;35970 -1;35708 -1;35942 -1;35746 -1;35987 -1;36271 -1;36325 -1;36336 -1;3\
    6374 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07649 B09024.143;24662 B09024.144;24950 B09024.103;24976 B09024.145;25467 B09024.104;27840 B09\
    024.131;27995 B09024.105;29158 B09024.132;29446 B09024.106;27847 B09024.146;29175 B09024.107;2\
    8010 B09024.147;29463 B09024.108;33343 B09024.133;33463 B09024.109;33490 B09024.134;33995 B090\
    24.110;34910 B09024.148;34976 B09024.119;34990 B09024.149;35233 B09024.120;35692 B09024.139;35\
    735 B09024.121;35918 B09024.140;35970 B09024.122;35708 B09024.150;35942 B09024.123;35746 B0902\
    4.151;35987 B09024.124;36271 B09024.141;36325 B09024.125;36336 B09024.142;36374 B09024.126"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (115959) 16777216, degreeTerms% "07648 1;07649 -\
    1;24662 -1;24950 -1;24976 -1;25467 -1;27840 -1;27995 -1;29158 -1;29446 -1;27847 -1;29175 -1;28\
    010 -1;29463 -1;33343 -1;33463 -1;33490 -1;33995 -1;34910 -1;34976 -1;34990 -1;35233 -1;35692 \
    -1;35735 -1;35918 -1;35970 -1;35708 -1;35942 -1;35746 -1;35987 -1;36271 -1;36325 -1;36336 -1;3\
    6374 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07654 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (1862535) 67108864, degreeTerms% "07654 1;07\
    660 -1;17143 -1;17558 -1;19960 -1;20520 -1;20176 -1;20536 -1;23812 -1;23999 -1;24942 -1;25\
    459 -1;27987 -1;29437 -1;29177 -1;29465 -1;33464 -1;33996 -1;24952 -1;25468 -1;27996 -1;29\
    447 -1;29178 -1;29466 -1;33465 -1;33997 -1;34977 -1;35234 -1;35736 -1;35971 -1;35943 -1;35\
    988 -1;36326 -1;36375 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07660 B09024.152;17143 B09024.95;17558 B09024.96;19960 B09024.97;20520 B09024.98;20176 B0\
      9024.99;20536 B09024.100;23812 B09024.101;23999 B09024.102;24942 B09024.103;25459 B09024\
      .104;27987 B09024.105;29437 B09024.106;29177 B09024.107;29465 B09024.108;33464 B09024.10\
      9;33996 B09024.110;24952 B09024.111;25468 B09024.112;27996 B09024.113;29447 B09024.114;2\
      9178 B09024.115;29466 B09024.116;33465 B09024.117;33997 B09024.118;34977 B09024.119;3523\
      4 B09024.120;35736 B09024.121;35971 B09024.122;35943 B09024.123;35988 B09024.124;36326 B\
      09024.125;36375 B09024.126"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07654 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-2718447) 67108864, degreeTerms% "07654 1;0\
    7659 -1;17160 -1;17558 -1;20195 -1;20520 -1;19972 -1;20536 -1;23826 -1;23999 -1;24972 -1;2\
    5459 -1;29149 -1;29437 -1;28011 -1;29465 -1;33491 -1;33996 -1;24977 -1;25468 -1;29159 -1;2\
    9447 -1;28012 -1;29466 -1;33492 -1;33997 -1;34991 -1;35234 -1;35919 -1;35971 -1;35747 -1;3\
    5988 -1;36337 -1;36375 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07659 B09024.152;17160 B09024.153;17558 B09024.96;20195 B09024.128;20520 B09024.98;19972 B0902\
    4.154;20536 B09024.100;23826 B09024.130;23999 B09024.102;24972 B09024.145;25459 B09024.104;291\
    49 B09024.132;29437 B09024.106;28011 B09024.147;29465 B09024.108;33491 B09024.134;33996 B09024\
    .110;24977 B09024.155;25468 B09024.112;29159 B09024.136;29447 B09024.114;28012 B09024.156;2946\
    6 B09024.116;33492 B09024.138;33997 B09024.118;34991 B09024.149;35234 B09024.120;35919 B09024.\
    140;35971 B09024.122;35747 B09024.151;35988 B09024.124;36337 B09024.142;36375 B09024.126"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07654 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-682351) 33554432, degreeTerms% "07654 1;07\
    658 -1;19459 -1;19960 -1;20195 -1;20520 -1;23672 -1;23812 -1;23826 -1;23999 -1;27825 -1;27\
    987 -1;29149 -1;29437 -1;33344 -1;33464 -1;33491 -1;33996 -1;27833 -1;27996 -1;29159 -1;29\
    447 -1;33345 -1;33465 -1;33492 -1;33997 -1;35693 -1;35736 -1;35919 -1;35971 -1;36272 -1;36\
    326 -1;36337 -1;36375 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07658 B09024.152;19459 B09024.127;19960 B09024.97;20195 B09024.128;20520 B09024.98;23672 B0902\
    4.129;23812 B09024.101;23826 B09024.130;23999 B09024.102;27825 B09024.131;27987 B09024.105;291\
    49 B09024.132;29437 B09024.106;33344 B09024.133;33464 B09024.109;33491 B09024.134;33996 B09024\
    .110;27833 B09024.135;27996 B09024.113;29159 B09024.136;29447 B09024.114;33345 B09024.137;3346\
    5 B09024.117;33492 B09024.138;33997 B09024.118;35693 B09024.139;35736 B09024.121;35919 B09024.\
    140;35971 B09024.122;36272 B09024.141;36326 B09024.125;36337 B09024.142;36375 B09024.126"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09104
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09120


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07654 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (38455) 67108864, degreeTerms% "07654 1;0765\
    7 -1;19441 -1;20176 -1;19972 -1;20536 -1;23672 -1;23812 -1;23826 -1;23999 -1;27850 -1;2917\
    7 -1;28011 -1;29465 -1;33344 -1;33464 -1;33491 -1;33996 -1;27851 -1;29178 -1;28012 -1;2946\
    6 -1;33345 -1;33465 -1;33492 -1;33997 -1;35709 -1;35943 -1;35747 -1;35988 -1;36272 -1;3632\
    6 -1;36337 -1;36375 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07657 B09024.152;19441 B09024.157;20176 B09024.99;19972 B09024.154;20536 B09024.100;23672 B090\
    24.129;23812 B09024.101;23826 B09024.130;23999 B09024.102;27850 B09024.146;29177 B09024.107;28\
    011 B09024.147;29465 B09024.108;33344 B09024.133;33464 B09024.109;33491 B09024.134;33996 B0902\
    4.110;27851 B09024.158;29178 B09024.115;28012 B09024.156;29466 B09024.116;33345 B09024.137;334\
    65 B09024.117;33492 B09024.138;33997 B09024.118;35709 B09024.150;35943 B09024.123;35747 B09024\
    .151;35988 B09024.124;36272 B09024.141;36326 B09024.125;36337 B09024.142;36375 B09024.126"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07654 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-3128189) 67108864, degreeTerms% "07654 1;07\
    656 -1;24655 -1;24942 -1;24972 -1;25459 -1;27825 -1;27987 -1;29149 -1;29437 -1;27850 -1;29\
    177 -1;28011 -1;29465 -1;33344 -1;33464 -1;33491 -1;33996 -1;34911 -1;34977 -1;34991 -1;35\
    234 -1;35693 -1;35736 -1;35919 -1;35971 -1;35709 -1;35943 -1;35747 -1;35988 -1;36272 -1;36\
    326 -1;36337 -1;36375 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07656 B09024.152;24655 B09024.144;24942 B09024.103;24972 B09024.145;25459 B09024.104;27825 B09\
    024.131;27987 B09024.105;29149 B09024.132;29437 B09024.106;27850 B09024.146;29177 B09024.107;2\
    8011 B09024.147;29465 B09024.108;33344 B09024.133;33464 B09024.109;33491 B09024.134;33996 B090\
    24.110;34911 B09024.148;34977 B09024.119;34991 B09024.149;35234 B09024.120;35693 B09024.139;35\
    736 B09024.121;35919 B09024.140;35971 B09024.122;35709 B09024.150;35943 B09024.123;35747 B0902\
    4.151;35988 B09024.124;36272 B09024.141;36326 B09024.125;36337 B09024.142;36375 B09024.126"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07654 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-204615) 4194304, degreeTerms% "07654 1;0765\
    5 -1;24663 -1;24952 -1;24977 -1;25468 -1;27833 -1;27996 -1;29159 -1;29447 -1;27851 -1;2917\
    8 -1;28012 -1;29466 -1;33345 -1;33465 -1;33492 -1;33997 -1;34911 -1;34977 -1;34991 -1;3523\
    4 -1;35693 -1;35736 -1;35919 -1;35971 -1;35709 -1;35943 -1;35747 -1;35988 -1;36272 -1;3632\
    6 -1;36337 -1;36375 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07655 B09024.152;24663 B09024.159;24952 B09024.111;24977 B09024.155;25468 B09024.112;27833 B09\
    024.135;27996 B09024.113;29159 B09024.136;29447 B09024.114;27851 B09024.158;29178 B09024.115;2\
    8012 B09024.156;29466 B09024.116;33345 B09024.137;33465 B09024.117;33492 B09024.138;33997 B090\
    24.118;34911 B09024.148;34977 B09024.119;34991 B09024.149;35234 B09024.120;35693 B09024.139;35\
    736 B09024.121;35919 B09024.140;35971 B09024.122;35709 B09024.150;35943 B09024.123;35747 B0902\
    4.151;35988 B09024.124;36272 B09024.141;36326 B09024.125;36337 B09024.142;36375 B09024.126"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07661 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-486383) 67108864, degreeTerms% "07661 1;07664 -\
    1;17145 -1;17559 -1;19961 -1;20521 -2;20177 -1;23813 -1;24000 -1;24954 -2;25469 -2;27997 -2;29\
    448 -4;29160 -2;33466 -2;33998 -2;34978 -1;35235 -1;35737 -1;35973 -2;35921 -1;36327 -1;36376 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07664 B09024.94;17145 B09024.95;17559 B09024.96;19961 B09024.97;20521 B09024.98;20177 B09\
      024.99;20521 B09024.100;23813 B09024.101;24000 B09024.102;24954 B09024.103;25469 B09024.\
      104;27997 B09024.105;29448 B09024.106;29160 B09024.107;29448 B09024.108;33466 B09024.109\
      \x3b33998 B09024.110;24954 B09024.111;25469 B09024.112;27997 B09024.113;29448 B09024.114\
      \x3b29160 B09024.115;29448 B09024.116;33466 B09024.117;33998 B09024.118;34978 B09024.119\
      \x3b35235 B09024.120;35737 B09024.121;35973 B09024.122;35921 B09024.123;35973 B09024.124\
      \x3b36327 B09024.125;36376 B09024.126"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07661 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-486383) 67108864, degreeTerms% "07661 1;07664 -\
    1;17145 -1;17559 -1;20177 -1;20521 -2;19961 -1;23813 -1;24000 -1;24954 -2;25469 -2;29160 -2;29\
    448 -4;27997 -2;33466 -2;33998 -2;34978 -1;35235 -1;35921 -1;35973 -2;35737 -1;36327 -1;36376 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07664 B09024.94;17145 B09024.95;17559 B09024.96;19961 B09024.97;20521 B09024.98;20177 B09\
      024.99;20521 B09024.100;23813 B09024.101;24000 B09024.102;24954 B09024.103;25469 B09024.\
      104;27997 B09024.105;29448 B09024.106;29160 B09024.107;29448 B09024.108;33466 B09024.109\
      \x3b33998 B09024.110;24954 B09024.111;25469 B09024.112;27997 B09024.113;29448 B09024.114\
      \x3b29160 B09024.115;29448 B09024.116;33466 B09024.117;33998 B09024.118;34978 B09024.119\
      \x3b35235 B09024.120;35737 B09024.121;35973 B09024.122;35921 B09024.123;35973 B09024.124\
      \x3b36327 B09024.125;36376 B09024.126"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07661 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1701313) 67108864, degreeTerms% "07661 1;07663 \
    -1;19440 -1;19961 -1;20177 -1;20521 -1;23673 -1;23813 -2;24000 -1;27841 -2;27997 -2;29160 -2;2\
    9448 -2;33346 -2;33466 -4;33998 -2;35694 -1;35737 -1;35921 -1;35973 -1;36273 -1;36327 -2;3637\
    6 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07663 B09024.94;19440 B09024.127;19961 B09024.97;20177 B09024.128;20521 B09024.98;23673 B09024\
    .129;23813 B09024.101;23813 B09024.130;24000 B09024.102;27841 B09024.131;27997 B09024.105;2916\
    0 B09024.132;29448 B09024.106;33346 B09024.133;33466 B09024.109;33466 B09024.134;33998 B09024.\
    110;27841 B09024.135;27997 B09024.113;29160 B09024.136;29448 B09024.114;33346 B09024.137;3346\
    6 B09024.117;33466 B09024.138;33998 B09024.118;35694 B09024.139;35737 B09024.121;35921 B09024.\
    140;35973 B09024.122;36273 B09024.141;36327 B09024.125;36327 B09024.142;36376 B09024.126"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07661 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1701313) 67108864, degreeTerms% "07661 1;07663 \
    -1;19440 -1;20177 -1;19961 -1;20521 -1;23673 -1;23813 -2;24000 -1;27841 -2;29160 -2;27997 -2;2\
    9448 -2;33346 -2;33466 -4;33998 -2;35694 -1;35921 -1;35737 -1;35973 -1;36273 -1;36327 -2;3637\
    6 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07663 B09024.94;19440 B09024.127;19961 B09024.97;20177 B09024.128;20521 B09024.98;23673 B09024\
    .129;23813 B09024.101;23813 B09024.130;24000 B09024.102;27841 B09024.131;27997 B09024.105;2916\
    0 B09024.132;29448 B09024.106;33346 B09024.133;33466 B09024.109;33466 B09024.134;33998 B09024.\
    110;27841 B09024.135;27997 B09024.113;29160 B09024.136;29448 B09024.114;33346 B09024.137;3346\
    6 B09024.117;33466 B09024.138;33998 B09024.118;35694 B09024.139;35737 B09024.121;35921 B09024.\
    140;35973 B09024.122;36273 B09024.141;36327 B09024.125;36327 B09024.142;36376 B09024.126"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07661 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-405569) 8388608, degreeTerms% "07661 1;0766\
    2 -1;24664 -1;24954 -2;25469 -1;27841 -2;27997 -2;29160 -2;29448 -2;33346 -1;33466 -2;3399\
    8 -1;34912 -1;34978 -2;35235 -1;35694 -2;35737 -2;35921 -2;35973 -2;36273 -1;36327 -2;3637\
    6 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07662 B09024.143;24664 B09024.144;24954 B09024.103;24954 B09024.145;25469 B09024.104;27841 B09\
    024.131;27997 B09024.105;29160 B09024.132;29448 B09024.106;27841 B09024.146;29160 B09024.107;2\
    7997 B09024.147;29448 B09024.108;33346 B09024.133;33466 B09024.109;33466 B09024.134;33998 B090\
    24.110;34912 B09024.148;34978 B09024.119;34978 B09024.149;35235 B09024.120;35694 B09024.139;35\
    737 B09024.121;35921 B09024.140;35973 B09024.122;35694 B09024.150;35921 B09024.123;35737 B0902\
    4.151;35973 B09024.124;36273 B09024.141;36327 B09024.125;36327 B09024.142;36376 B09024.126"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-405569) 8388608, degreeTerms% "07661 1;0766\
    2 -1;24664 -1;24954 -2;25469 -1;27841 -2;27997 -2;29160 -2;29448 -2;33346 -1;33466 -2;3399\
    8 -1;34912 -1;34978 -2;35235 -1;35694 -2;35737 -2;35921 -2;35973 -2;36273 -1;36327 -2;3637\
    6 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07665 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-615037) 67108864, degreeTerms% "07665 1;07671 -\
    1;17146 -1;17560 -1;19962 -1;20523 -1;20178 -1;20528 -1;23814 -1;24001 -1;24953 -1;25461 -1;27\
    998 -1;29450 -1;29151 -1;29439 -1;33467 -1;33999 -1;24955 -1;25470 -1;27999 -1;29451 -1;29168 \
    -1;29456 -1;33468 -1;34000 -1;34979 -1;35236 -1;35738 -1;35974 -1;35929 -1;35979 -1;36328 -1;3\
    6377 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07671 B09024.152;17146 B09024.95;17560 B09024.96;19962 B09024.97;20523 B09024.98;20178 B0\
      9024.99;20528 B09024.100;23814 B09024.101;24001 B09024.102;24953 B09024.103;25461 B09024\
      .160;27998 B09024.105;29450 B09024.106;29151 B09024.107;29439 B09024.108;33467 B09024.10\
      9;33999 B09024.110;24955 B09024.111;25470 B09024.112;27999 B09024.113;29451 B09024.114;2\
      9168 B09024.115;29456 B09024.116;33468 B09024.117;34000 B09024.118;34979 B09024.119;3523\
      6 B09024.120;35738 B09024.121;35974 B09024.122;35929 B09024.123;35979 B09024.124;36328 B\
      09024.125;36377 B09024.126"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07665 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-831599) 67108864, degreeTerms% "07665 1;07\
    670 -1;17151 -1;17560 -1;20189 -1;20523 -1;19967 -1;20528 -1;23820 -1;24001 -1;24946 -1;25\
    461 -1;29162 -1;29450 -1;27989 -1;29439 -1;33475 -1;33999 -1;24967 -1;25470 -1;29163 -1;29\
    451 -1;28004 -1;29456 -1;33483 -1;34000 -1;34984 -1;35236 -1;35922 -1;35974 -1;35742 -1;35\
    979 -1;36332 -1;36377 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07670 B09024.152;17151 B09024.153;17560 B09024.96;20189 B09024.128;20523 B09024.98;19967 B0902\
    4.154;20528 B09024.100;23820 B09024.130;24001 B09024.102;24946 B09024.145;25461 B09024.160;291\
    62 B09024.132;29450 B09024.106;27989 B09024.147;29439 B09024.108;33475 B09024.134;33999 B09024\
    .110;24967 B09024.155;25470 B09024.112;29163 B09024.136;29451 B09024.114;28004 B09024.156;2945\
    6 B09024.116;33483 B09024.138;34000 B09024.118;34984 B09024.149;35236 B09024.120;35922 B09024.\
    140;35974 B09024.122;35742 B09024.151;35979 B09024.124;36332 B09024.142;36377 B09024.126"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07665 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-7308917) 67108864, degreeTerms% "07665 1;0\
    7669 -1;19463 -1;19962 -1;20189 -1;20523 -1;23674 -1;23814 -1;23820 -1;24001 -1;27844 -1;2\
    7998 -1;29162 -1;29450 -1;33347 -1;33467 -1;33475 -1;33999 -1;27845 -1;27999 -1;29163 -1;2\
    9451 -1;33348 -1;33468 -1;33483 -1;34000 -1;35695 -1;35738 -1;35922 -1;35974 -1;36274 -1;3\
    6328 -1;36332 -1;36377 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07669 B09024.152;19463 B09024.127;19962 B09024.97;20189 B09024.128;20523 B09024.98;23674 B0902\
    4.129;23814 B09024.101;23820 B09024.130;24001 B09024.102;27844 B09024.131;27998 B09024.105;291\
    62 B09024.132;29450 B09024.106;33347 B09024.133;33467 B09024.109;33475 B09024.134;33999 B09024\
    .110;27845 B09024.135;27999 B09024.113;29163 B09024.136;29451 B09024.114;33348 B09024.137;3346\
    8 B09024.117;33483 B09024.138;34000 B09024.118;35695 B09024.139;35738 B09024.121;35922 B09024.\
    140;35974 B09024.122;36274 B09024.141;36328 B09024.125;36332 B09024.142;36377 B09024.126"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07665 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-135191) 8388608, degreeTerms% "07665 1;07668 -\
    1;19439 -1;20178 -1;19967 -1;20528 -1;23674 -1;23814 -1;23820 -1;24001 -1;27826 -1;29151 -1;27\
    989 -1;29439 -1;33347 -1;33467 -1;33475 -1;33999 -1;27834 -1;29168 -1;28004 -1;29456 -1;33348 \
    -1;33468 -1;33483 -1;34000 -1;35701 -1;35929 -1;35742 -1;35979 -1;36274 -1;36328 -1;36332 -1;3\
    6377 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07668 B09024.152;19439 B09024.157;20178 B09024.99;19967 B09024.154;20528 B09024.100;23674 B090\
    24.129;23814 B09024.101;23820 B09024.130;24001 B09024.102;27826 B09024.146;29151 B09024.107;27\
    989 B09024.147;29439 B09024.108;33347 B09024.133;33467 B09024.109;33475 B09024.134;33999 B0902\
    4.110;27834 B09024.158;29168 B09024.115;28004 B09024.156;29456 B09024.116;33348 B09024.137;334\
    68 B09024.117;33483 B09024.138;34000 B09024.118;35701 B09024.150;35929 B09024.123;35742 B09024\
    .151;35979 B09024.124;36274 B09024.141;36328 B09024.125;36332 B09024.142;36377 B09024.126"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07665 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1436003) 33554432, degreeTerms% "07665 1;0\
    7667 -1;24658 -1;24953 -1;24946 -1;25461 -1;27844 -1;27998 -1;29162 -1;29450 -1;27826 -1;2\
    9151 -1;27989 -1;29439 -1;33347 -1;33467 -1;33475 -1;33999 -1;34913 -1;34979 -1;34984 -1;3\
    5236 -1;35695 -1;35738 -1;35922 -1;35974 -1;35701 -1;35929 -1;35742 -1;35979 -1;36274 -1;3\
    6328 -1;36332 -1;36377 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07667 B09024.152;24658 B09024.161;24953 B09024.103;24946 B09024.145;25461 B09024.160;27844 B09\
    024.131;27998 B09024.105;29162 B09024.132;29450 B09024.106;27826 B09024.146;29151 B09024.107;2\
    7989 B09024.147;29439 B09024.108;33347 B09024.133;33467 B09024.109;33475 B09024.134;33999 B090\
    24.110;34913 B09024.148;34979 B09024.119;34984 B09024.149;35236 B09024.120;35695 B09024.139;35\
    738 B09024.121;35922 B09024.140;35974 B09024.122;35701 B09024.150;35929 B09024.123;35742 B0902\
    4.151;35979 B09024.124;36274 B09024.141;36328 B09024.125;36332 B09024.142;36377 B09024.126"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07665 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-3491351) 33554432, degreeTerms% "07665 1;0\
    7666 -1;24665 -1;24955 -1;24967 -1;25470 -1;27845 -1;27999 -1;29163 -1;29451 -1;27834 -1;2\
    9168 -1;28004 -1;29456 -1;33348 -1;33468 -1;33483 -1;34000 -1;34913 -1;34979 -1;34984 -1;3\
    5236 -1;35695 -1;35738 -1;35922 -1;35974 -1;35701 -1;35929 -1;35742 -1;35979 -1;36274 -1;3\
    6328 -1;36332 -1;36377 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07666 B09024.152;24665 B09024.159;24955 B09024.111;24967 B09024.155;25470 B09024.112;27845 B09\
    024.135;27999 B09024.113;29163 B09024.136;29451 B09024.114;27834 B09024.158;29168 B09024.115;2\
    8004 B09024.156;29456 B09024.116;33348 B09024.137;33468 B09024.117;33483 B09024.138;34000 B090\
    24.118;34913 B09024.148;34979 B09024.119;34984 B09024.149;35236 B09024.120;35695 B09024.139;35\
    738 B09024.121;35922 B09024.140;35974 B09024.122;35701 B09024.150;35929 B09024.123;35742 B0902\
    4.151;35979 B09024.124;36274 B09024.141;36328 B09024.125;36332 B09024.142;36377 B09024.126"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07672 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-14779) 8388608, degreeTerms% "07672 1;0767\
    7 -1;17147 -1;17561 -1;19963 -1;20525 -1;20179 -1;20538 -1;23815 -1;24004 -1;24957 -2;2547\
    1 -2;28001 -2;29453 -2;29180 -2;29468 -2;33472 -2;34004 -2;34981 -1;35238 -1;35739 -1;3597\
    5 -1;35946 -1;35991 -1;36329 -1;36378 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07677 B09024.152;17147 B09024.95;17561 B09024.96;19963 B09024.97;20525 B09024.98;20179 B0\
      9024.99;20538 B09024.100;23815 B09024.101;24004 B09024.102;24957 B09024.103;25471 B09024\
      .104;28001 B09024.105;29453 B09024.106;29180 B09024.107;29468 B09024.108;33472 B09024.10\
      9;34004 B09024.110;24957 B09024.111;25471 B09024.112;28001 B09024.113;29453 B09024.114;2\
      9180 B09024.115;29468 B09024.116;33472 B09024.117;34004 B09024.118;34981 B09024.119;3523\
      8 B09024.120;35739 B09024.121;35975 B09024.122;35946 B09024.123;35991 B09024.124;36329 B\
      09024.125;36378 B09024.126"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09120
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09136


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07672 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (207677) 16777216, degreeTerms% "07672 1;0767\
    6 -1;17161 -1;17561 -1;20196 -1;20525 -1;19973 -1;20538 -1;23827 -1;24004 -1;24979 -2;2547\
    1 -2;29165 -2;29453 -2;28014 -2;29468 -2;33496 -2;34004 -2;34993 -1;35238 -1;35925 -1;3597\
    5 -1;35750 -1;35991 -1;36338 -1;36378 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07676 B09024.152;17161 B09024.153;17561 B09024.96;20196 B09024.128;20525 B09024.98;19973 B0902\
    4.154;20538 B09024.100;23827 B09024.130;24004 B09024.102;24979 B09024.145;25471 B09024.104;291\
    65 B09024.132;29453 B09024.106;28014 B09024.147;29468 B09024.108;33496 B09024.134;34004 B09024\
    .110;24979 B09024.155;25471 B09024.112;29165 B09024.136;29453 B09024.114;28014 B09024.156;2946\
    8 B09024.116;33496 B09024.138;34004 B09024.118;34993 B09024.149;35238 B09024.120;35925 B09024.\
    140;35975 B09024.122;35750 B09024.151;35991 B09024.124;36338 B09024.142;36378 B09024.126"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07672 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (168501) 8388608, degreeTerms% "07672 1;0767\
    5 -1;19446 -1;19963 -1;20196 -1;20525 -1;23675 -1;23815 -1;23827 -1;24004 -1;27843 -2;2800\
    1 -2;29165 -2;29453 -2;33352 -2;33472 -2;33496 -2;34004 -2;35698 -1;35739 -1;35925 -1;3597\
    5 -1;36275 -1;36329 -1;36338 -1;36378 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07675 B09024.152;19446 B09024.127;19963 B09024.97;20196 B09024.128;20525 B09024.98;23675 B0902\
    4.129;23815 B09024.101;23827 B09024.130;24004 B09024.102;27843 B09024.131;28001 B09024.105;291\
    65 B09024.132;29453 B09024.106;33352 B09024.133;33472 B09024.109;33496 B09024.134;34004 B09024\
    .110;27843 B09024.135;28001 B09024.113;29165 B09024.136;29453 B09024.114;33352 B09024.137;3347\
    2 B09024.117;33496 B09024.138;34004 B09024.118;35698 B09024.139;35739 B09024.121;35925 B09024.\
    140;35975 B09024.122;36275 B09024.141;36329 B09024.125;36338 B09024.142;36378 B09024.126"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07672 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-4347079) 67108864, degreeTerms% "07672 1;07674 \
    -1;19436 -1;20179 -1;19973 -1;20538 -1;23675 -1;23815 -1;23827 -1;24004 -1;27849 -2;29180 -2;2\
    8014 -2;29468 -2;33352 -2;33472 -2;33496 -2;34004 -2;35712 -1;35946 -1;35750 -1;35991 -1;3627\
    5 -1;36329 -1;36338 -1;36378 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07674 B09024.152;19436 B09024.157;20179 B09024.99;19973 B09024.154;20538 B09024.100;23675 B090\
    24.129;23815 B09024.101;23827 B09024.130;24004 B09024.102;27849 B09024.146;29180 B09024.107;28\
    014 B09024.147;29468 B09024.108;33352 B09024.133;33472 B09024.109;33496 B09024.134;34004 B0902\
    4.110;27849 B09024.158;29180 B09024.115;28014 B09024.156;29468 B09024.116;33352 B09024.137;334\
    72 B09024.117;33496 B09024.138;34004 B09024.118;35712 B09024.150;35946 B09024.123;35750 B09024\
    .151;35991 B09024.124;36275 B09024.141;36329 B09024.125;36338 B09024.142;36378 B09024.126"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07672 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1419717) 33554432, degreeTerms% "07672 1;07\
    673 -1;24667 -1;24957 -1;24979 -1;25471 -1;27843 -1;28001 -1;29165 -1;29453 -1;27849 -1;29\
    180 -1;28014 -1;29468 -1;33352 -1;33472 -1;33496 -1;34004 -1;34915 -1;34981 -1;34993 -1;35\
    238 -1;35698 -1;35739 -1;35925 -1;35975 -1;35712 -1;35946 -1;35750 -1;35991 -1;36275 -1;36\
    329 -1;36338 -1;36378 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07673 B09024.143;24667 B09024.144;24957 B09024.103;24979 B09024.145;25471 B09024.104;27843 B09\
    024.131;28001 B09024.105;29165 B09024.132;29453 B09024.106;27849 B09024.146;29180 B09024.107;2\
    8014 B09024.147;29468 B09024.108;33352 B09024.133;33472 B09024.109;33496 B09024.134;34004 B090\
    24.110;34915 B09024.148;34981 B09024.119;34993 B09024.149;35238 B09024.120;35698 B09024.139;35\
    739 B09024.121;35925 B09024.140;35975 B09024.122;35712 B09024.150;35946 B09024.123;35750 B0902\
    4.151;35991 B09024.124;36275 B09024.141;36329 B09024.125;36338 B09024.142;36378 B09024.126"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1419717) 33554432, degreeTerms% "07672 1;07\
    673 -1;24667 -1;24957 -1;24979 -1;25471 -1;27843 -1;28001 -1;29165 -1;29453 -1;27849 -1;29\
    180 -1;28014 -1;29468 -1;33352 -1;33472 -1;33496 -1;34004 -1;34915 -1;34981 -1;34993 -1;35\
    238 -1;35698 -1;35739 -1;35925 -1;35975 -1;35712 -1;35946 -1;35750 -1;35991 -1;36275 -1;36\
    329 -1;36338 -1;36378 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07678 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (840547) 33554432, degreeTerms% "07678 1;0768\
    4 -1;17148 -1;17562 -1;19965 -1;20526 -1;20187 -1;20543 -1;23818 -1;24005 -1;24941 -1;2545\
    7 -1;27986 -1;29436 -1;29188 -1;29476 -1;33473 -1;34005 -1;24965 -1;25473 -1;28003 -1;2945\
    5 -1;29193 -1;29481 -1;33482 -1;34013 -1;34982 -1;35239 -1;35740 -1;35976 -1;35947 -1;3599\
    2 -1;36330 -1;36379 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07684 B09024.152;17148 B09024.95;17562 B09024.96;19965 B09024.97;20526 B09024.98;20187 B0\
      9024.99;20543 B09024.100;23818 B09024.101;24005 B09024.102;24941 B09024.103;25457 B09024\
      .104;27986 B09024.105;29436 B09024.106;29188 B09024.107;29476 B09024.108;33473 B09024.10\
      9;34005 B09024.110;24965 B09024.111;25473 B09024.112;28003 B09024.113;29455 B09024.114;2\
      9193 B09024.115;29481 B09024.116;33482 B09024.117;34013 B09024.118;34982 B09024.119;3523\
      9 B09024.120;35740 B09024.121;35976 B09024.122;35947 B09024.123;35992 B09024.124;36330 B\
      09024.125;36379 B09024.126"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07678 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (615273) 33554432, degreeTerms% "07678 1;0768\
    3 -1;17162 -1;17562 -1;20198 -1;20526 -1;19974 -1;20543 -1;23829 -1;24005 -1;24971 -1;2545\
    7 -1;29148 -1;29436 -1;28016 -1;29476 -1;33497 -1;34005 -1;24980 -1;25473 -1;29167 -1;2945\
    5 -1;28021 -1;29481 -1;33503 -1;34013 -1;34994 -1;35239 -1;35926 -1;35976 -1;35751 -1;3599\
    2 -1;36339 -1;36379 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07683 B09024.152;17162 B09024.153;17562 B09024.96;20198 B09024.128;20526 B09024.98;19974 B0902\
    4.154;20543 B09024.100;23829 B09024.130;24005 B09024.102;24971 B09024.145;25457 B09024.104;291\
    48 B09024.132;29436 B09024.106;28016 B09024.147;29476 B09024.108;33497 B09024.134;34005 B09024\
    .110;24980 B09024.155;25473 B09024.112;29167 B09024.136;29455 B09024.114;28021 B09024.156;2948\
    1 B09024.116;33503 B09024.138;34013 B09024.118;34994 B09024.149;35239 B09024.120;35926 B09024.\
    140;35976 B09024.122;35751 B09024.151;35992 B09024.124;36339 B09024.142;36379 B09024.126"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07678 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-21189) 8388608, degreeTerms% "07678 1;0768\
    2 -1;19457 -1;19965 -1;20198 -1;20526 -1;23678 -1;23818 -1;23829 -1;24005 -1;27823 -1;2798\
    6 -1;29148 -1;29436 -1;33353 -1;33473 -1;33497 -1;34005 -1;27832 -1;28003 -1;29167 -1;2945\
    5 -1;33361 -1;33482 -1;33503 -1;34013 -1;35699 -1;35740 -1;35926 -1;35976 -1;36276 -1;3633\
    0 -1;36339 -1;36379 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07682 B09024.152;19457 B09024.127;19965 B09024.97;20198 B09024.128;20526 B09024.98;23678 B0902\
    4.129;23818 B09024.101;23829 B09024.130;24005 B09024.102;27823 B09024.131;27986 B09024.105;291\
    48 B09024.132;29436 B09024.106;33353 B09024.133;33473 B09024.109;33497 B09024.134;34005 B09024\
    .110;27832 B09024.135;28003 B09024.113;29167 B09024.136;29455 B09024.114;33361 B09024.137;3348\
    2 B09024.117;33503 B09024.138;34013 B09024.118;35699 B09024.139;35740 B09024.121;35926 B09024.\
    140;35976 B09024.122;36276 B09024.141;36330 B09024.125;36339 B09024.142;36379 B09024.126"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07678 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (238695) 67108864, degreeTerms% "07678 1;0768\
    1 -1;19464 -1;20187 -1;19974 -1;20543 -1;23678 -1;23818 -1;23829 -1;24005 -1;27862 -1;2918\
    8 -1;28016 -1;29476 -1;33353 -1;33473 -1;33497 -1;34005 -1;27865 -1;29193 -1;28021 -1;2948\
    1 -1;33361 -1;33482 -1;33503 -1;34013 -1;35713 -1;35947 -1;35751 -1;35992 -1;36276 -1;3633\
    0 -1;36339 -1;36379 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07681 B09024.152;19464 B09024.157;20187 B09024.99;19974 B09024.154;20543 B09024.100;23678 B090\
    24.129;23818 B09024.101;23829 B09024.130;24005 B09024.102;27862 B09024.146;29188 B09024.107;28\
    016 B09024.147;29476 B09024.108;33353 B09024.133;33473 B09024.109;33497 B09024.134;34005 B0902\
    4.110;27865 B09024.158;29193 B09024.115;28021 B09024.156;29481 B09024.116;33361 B09024.137;334\
    82 B09024.117;33503 B09024.138;34013 B09024.118;35713 B09024.150;35947 B09024.123;35751 B09024\
    .151;35992 B09024.124;36276 B09024.141;36330 B09024.125;36339 B09024.142;36379 B09024.126"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07678 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-445019) 67108864, degreeTerms% "07678 1;07680 -\
    1;24654 -1;24941 -1;24971 -1;25457 -1;27823 -1;27986 -1;29148 -1;29436 -1;27862 -1;29188 -1;28\
    016 -1;29476 -1;33353 -1;33473 -1;33497 -1;34005 -1;34916 -1;34982 -1;34994 -1;35239 -1;35699 \
    -1;35740 -1;35926 -1;35976 -1;35713 -1;35947 -1;35751 -1;35992 -1;36276 -1;36330 -1;36339 -1;3\
    6379 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07680 B09024.152;24654 B09024.144;24941 B09024.103;24971 B09024.145;25457 B09024.104;27823 B09\
    024.131;27986 B09024.105;29148 B09024.132;29436 B09024.106;27862 B09024.146;29188 B09024.107;2\
    8016 B09024.147;29476 B09024.108;33353 B09024.133;33473 B09024.109;33497 B09024.134;34005 B090\
    24.110;34916 B09024.148;34982 B09024.119;34994 B09024.149;35239 B09024.120;35699 B09024.139;35\
    740 B09024.121;35926 B09024.140;35976 B09024.122;35713 B09024.150;35947 B09024.123;35751 B0902\
    4.151;35992 B09024.124;36276 B09024.141;36330 B09024.125;36339 B09024.142;36379 B09024.126"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07678 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-56869) 8388608, degreeTerms% "07678 1;0767\
    9 -1;24668 -1;24965 -1;24980 -1;25473 -1;27832 -1;28003 -1;29167 -1;29455 -1;27865 -1;2919\
    3 -1;28021 -1;29481 -1;33361 -1;33482 -1;33503 -1;34013 -1;34916 -1;34982 -1;34994 -1;3523\
    9 -1;35699 -1;35740 -1;35926 -1;35976 -1;35713 -1;35947 -1;35751 -1;35992 -1;36276 -1;3633\
    0 -1;36339 -1;36379 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07679 B09024.152;24668 B09024.159;24965 B09024.111;24980 B09024.155;25473 B09024.112;27832 B09\
    024.135;28003 B09024.113;29167 B09024.136;29455 B09024.114;27865 B09024.158;29193 B09024.115;2\
    8021 B09024.156;29481 B09024.116;33361 B09024.137;33482 B09024.117;33503 B09024.138;34013 B090\
    24.118;34916 B09024.148;34982 B09024.119;34994 B09024.149;35239 B09024.120;35699 B09024.139;35\
    740 B09024.121;35926 B09024.140;35976 B09024.122;35713 B09024.150;35947 B09024.123;35751 B0902\
    4.151;35992 B09024.124;36276 B09024.141;36330 B09024.125;36339 B09024.142;36379 B09024.126"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07685 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-264291) 33554432, degreeTerms% "07685 1;07690 \
    -1;17149 -1;17563 -1;19966 -1;20527 -1;20188 -1;20544 -1;23819 -1;24006 -1;24944 -2;25460 -2;2\
    7988 -2;29438 -2;29189 -2;29477 -2;33474 -2;34006 -2;34983 -1;35240 -1;35741 -1;35977 -1;3594\
    8 -1;35993 -1;36331 -1;36380 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07690 B09024.152;17149 B09024.95;17563 B09024.96;19966 B09024.97;20527 B09024.98;20188 B0\
      9024.99;20544 B09024.100;23819 B09024.101;24006 B09024.102;24944 B09024.103;25460 B09024\
      .104;27988 B09024.105;29438 B09024.106;29189 B09024.107;29477 B09024.108;33474 B09024.10\
      9;34006 B09024.110;24944 B09024.111;25460 B09024.112;27988 B09024.113;29438 B09024.114;2\
      9189 B09024.115;29477 B09024.116;33474 B09024.117;34006 B09024.118;34983 B09024.119;3524\
      0 B09024.120;35741 B09024.121;35977 B09024.122;35948 B09024.123;35993 B09024.124;36331 B\
      09024.125;36380 B09024.126"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07685 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (55997) 33554432, degreeTerms% "07685 1;0768\
    9 -1;17163 -1;17563 -1;20199 -1;20527 -1;19975 -1;20544 -1;23830 -1;24006 -1;24973 -2;2546\
    0 -2;29150 -2;29438 -2;28017 -2;29477 -2;33498 -2;34006 -2;34995 -1;35240 -1;35927 -1;3597\
    7 -1;35752 -1;35993 -1;36340 -1;36380 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07689 B09024.152;17163 B09024.153;17563 B09024.96;20199 B09024.128;20527 B09024.98;19975 B0902\
    4.154;20544 B09024.100;23830 B09024.130;24006 B09024.102;24973 B09024.145;25460 B09024.104;291\
    50 B09024.132;29438 B09024.106;28017 B09024.147;29477 B09024.108;33498 B09024.134;34006 B09024\
    .110;24973 B09024.155;25460 B09024.112;29150 B09024.136;29438 B09024.114;28017 B09024.156;2947\
    7 B09024.116;33498 B09024.138;34006 B09024.118;34995 B09024.149;35240 B09024.120;35927 B09024.\
    140;35977 B09024.122;35752 B09024.151;35993 B09024.124;36340 B09024.142;36380 B09024.126"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07685 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-76683) 67108864, degreeTerms% "07685 1;07688 -\
    1;19458 -1;19966 -1;20199 -1;20527 -1;23679 -1;23819 -1;23830 -1;24006 -1;27824 -2;27988 -2;29\
    150 -2;29438 -2;33354 -2;33474 -2;33498 -2;34006 -2;35700 -1;35741 -1;35927 -1;35977 -1;36277 \
    -1;36331 -1;36340 -1;36380 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07688 B09024.152;19458 B09024.127;19966 B09024.97;20199 B09024.128;20527 B09024.98;23679 B0902\
    4.129;23819 B09024.101;23830 B09024.130;24006 B09024.102;27824 B09024.131;27988 B09024.105;291\
    50 B09024.132;29438 B09024.106;33354 B09024.133;33474 B09024.109;33498 B09024.134;34006 B09024\
    .110;27824 B09024.135;27988 B09024.113;29150 B09024.136;29438 B09024.114;33354 B09024.137;3347\
    4 B09024.117;33498 B09024.138;34006 B09024.118;35700 B09024.139;35741 B09024.121;35927 B09024.\
    140;35977 B09024.122;36277 B09024.141;36331 B09024.125;36340 B09024.142;36380 B09024.126"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07685 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (1402167) 67108864, degreeTerms% "07685 1;07687 \
    -1;19465 -1;20188 -1;19975 -1;20544 -1;23679 -1;23819 -1;23830 -1;24006 -1;27863 -2;29189 -2;2\
    8017 -2;29477 -2;33354 -2;33474 -2;33498 -2;34006 -2;35714 -1;35948 -1;35752 -1;35993 -1;3627\
    7 -1;36331 -1;36340 -1;36380 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07687 B09024.152;19465 B09024.157;20188 B09024.99;19975 B09024.154;20544 B09024.100;23679 B090\
    24.129;23819 B09024.101;23830 B09024.130;24006 B09024.102;27863 B09024.146;29189 B09024.107;28\
    017 B09024.147;29477 B09024.108;33354 B09024.133;33474 B09024.109;33498 B09024.134;34006 B0902\
    4.110;27863 B09024.158;29189 B09024.115;28017 B09024.156;29477 B09024.116;33354 B09024.137;334\
    74 B09024.117;33498 B09024.138;34006 B09024.118;35714 B09024.150;35948 B09024.123;35752 B09024\
    .151;35993 B09024.124;36277 B09024.141;36331 B09024.125;36340 B09024.142;36380 B09024.126"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07685 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-618661) 33554432, degreeTerms% "07685 1;07\
    686 -1;24656 -1;24944 -1;24973 -1;25460 -1;27824 -1;27988 -1;29150 -1;29438 -1;27863 -1;29\
    189 -1;28017 -1;29477 -1;33354 -1;33474 -1;33498 -1;34006 -1;34917 -1;34983 -1;34995 -1;35\
    240 -1;35700 -1;35741 -1;35927 -1;35977 -1;35714 -1;35948 -1;35752 -1;35993 -1;36277 -1;36\
    331 -1;36340 -1;36380 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07686 B09024.143;24656 B09024.144;24944 B09024.103;24973 B09024.145;25460 B09024.104;27824 B09\
    024.131;27988 B09024.105;29150 B09024.132;29438 B09024.106;27863 B09024.146;29189 B09024.107;2\
    8017 B09024.147;29477 B09024.108;33354 B09024.133;33474 B09024.109;33498 B09024.134;34006 B090\
    24.110;34917 B09024.148;34983 B09024.119;34995 B09024.149;35240 B09024.120;35700 B09024.139;35\
    741 B09024.121;35927 B09024.140;35977 B09024.122;35714 B09024.150;35948 B09024.123;35752 B0902\
    4.151;35993 B09024.124;36277 B09024.141;36331 B09024.125;36340 B09024.142;36380 B09024.126"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09136
end
end

/- ENReplay.Batches.Degree.B0143 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows09152


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07685 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-618661) 33554432, degreeTerms% "07685 1;07686 -\
    1;24656 -1;24944 -1;24973 -1;25460 -1;27824 -1;27988 -1;29150 -1;29438 -1;27863 -1;29189 -1;28\
    017 -1;29477 -1;33354 -1;33474 -1;33498 -1;34006 -1;34917 -1;34983 -1;34995 -1;35240 -1;35700 \
    -1;35741 -1;35927 -1;35977 -1;35714 -1;35948 -1;35752 -1;35993 -1;36277 -1;36331 -1;36340 -1;3\
    6380 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07686 B09024.143;24656 B09024.144;24944 B09024.103;24973 B09024.145;25460 B09024.104;27824 B09\
    024.131;27988 B09024.105;29150 B09024.132;29438 B09024.106;27863 B09024.146;29189 B09024.107;2\
    8017 B09024.147;29477 B09024.108;33354 B09024.133;33474 B09024.109;33498 B09024.134;34006 B090\
    24.110;34917 B09024.148;34983 B09024.119;34995 B09024.149;35240 B09024.120;35700 B09024.139;35\
    741 B09024.121;35927 B09024.140;35977 B09024.122;35714 B09024.150;35948 B09024.123;35752 B0902\
    4.151;35993 B09024.124;36277 B09024.141;36331 B09024.125;36340 B09024.142;36380 B09024.126"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07691 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-15541) 2097152, degreeTerms% "07691 1;0769\
    5 -1;17152 -1;17564 -1;19968 -1;20530 -2;20190 -1;23821 -1;24007 -1;24945 -1;25462 -1;2799\
    0 -1;29441 -2;29153 -1;33476 -1;34007 -1;24968 -1;25474 -1;28006 -1;29459 -2;29171 -1;3348\
    5 -1;34014 -1;34985 -1;35241 -1;35743 -1;35980 -2;35930 -1;36333 -1;36381 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07695 B09024.94;17152 B09024.95;17564 B09024.96;19968 B09024.97;20530 B09024.98;20190 B09\
      024.99;20530 B09024.100;23821 B09024.101;24007 B09024.102;24945 B09024.103;25462 B09024.\
      104;27990 B09024.105;29441 B09024.106;29153 B09024.107;29441 B09024.108;33476 B09024.109\
      \x3b34007 B09024.110;24968 B09024.111;25474 B09024.112;28006 B09024.113;29459 B09024.114\
      \x3b29171 B09024.115;29459 B09024.116;33485 B09024.117;34014 B09024.118;34985 B09024.119\
      \x3b35241 B09024.120;35743 B09024.121;35980 B09024.122;35930 B09024.123;35980 B09024.124\
      \x3b36333 B09024.125;36381 B09024.126"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07691 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-15541) 2097152, degreeTerms% "07691 1;0769\
    5 -1;17152 -1;17564 -1;20190 -1;20530 -2;19968 -1;23821 -1;24007 -1;24945 -1;25462 -1;2915\
    3 -1;29441 -2;27990 -1;33476 -1;34007 -1;24968 -1;25474 -1;29171 -1;29459 -2;28006 -1;3348\
    5 -1;34014 -1;34985 -1;35241 -1;35930 -1;35980 -2;35743 -1;36333 -1;36381 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07695 B09024.94;17152 B09024.95;17564 B09024.96;19968 B09024.97;20530 B09024.98;20190 B09\
      024.99;20530 B09024.100;23821 B09024.101;24007 B09024.102;24945 B09024.103;25462 B09024.\
      104;27990 B09024.105;29441 B09024.106;29153 B09024.107;29441 B09024.108;33476 B09024.109\
      \x3b34007 B09024.110;24968 B09024.111;25474 B09024.112;28006 B09024.113;29459 B09024.114\
      \x3b29171 B09024.115;29459 B09024.116;33485 B09024.117;34014 B09024.118;34985 B09024.119\
      \x3b35241 B09024.120;35743 B09024.121;35980 B09024.122;35930 B09024.123;35980 B09024.124\
      \x3b36333 B09024.125;36381 B09024.126"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07691 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1618773) 33554432, degreeTerms% "07691 1;07694 \
    -1;19460 -1;19968 -1;20190 -1;20530 -1;23680 -1;23821 -2;24007 -1;27829 -1;27990 -1;29153 -1;2\
    9441 -1;33355 -1;33476 -2;34007 -1;27838 -1;28006 -1;29171 -1;29459 -1;33362 -1;33485 -2;3401\
    4 -1;35702 -1;35743 -1;35930 -1;35980 -1;36278 -1;36333 -2;36381 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07694 B09024.94;19460 B09024.127;19968 B09024.97;20190 B09024.128;20530 B09024.98;23680 B09024\
    .129;23821 B09024.101;23821 B09024.130;24007 B09024.102;27829 B09024.131;27990 B09024.105;2915\
    3 B09024.132;29441 B09024.106;33355 B09024.133;33476 B09024.109;33476 B09024.134;34007 B09024.\
    110;27838 B09024.135;28006 B09024.113;29171 B09024.136;29459 B09024.114;33362 B09024.137;3348\
    5 B09024.117;33485 B09024.138;34014 B09024.118;35702 B09024.139;35743 B09024.121;35930 B09024.\
    140;35980 B09024.122;36278 B09024.141;36333 B09024.125;36333 B09024.142;36381 B09024.126"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07691 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1618773) 33554432, degreeTerms% "07691 1;07694 \
    -1;19460 -1;20190 -1;19968 -1;20530 -1;23680 -1;23821 -2;24007 -1;27829 -1;29153 -1;27990 -1;2\
    9441 -1;33355 -1;33476 -2;34007 -1;27838 -1;29171 -1;28006 -1;29459 -1;33362 -1;33485 -2;3401\
    4 -1;35702 -1;35930 -1;35743 -1;35980 -1;36278 -1;36333 -2;36381 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07694 B09024.94;19460 B09024.127;19968 B09024.97;20190 B09024.128;20530 B09024.98;23680 B09024\
    .129;23821 B09024.101;23821 B09024.130;24007 B09024.102;27829 B09024.131;27990 B09024.105;2915\
    3 B09024.132;29441 B09024.106;33355 B09024.133;33476 B09024.109;33476 B09024.134;34007 B09024.\
    110;27838 B09024.135;28006 B09024.113;29171 B09024.136;29459 B09024.114;33362 B09024.137;3348\
    5 B09024.117;33485 B09024.138;34014 B09024.118;35702 B09024.139;35743 B09024.121;35930 B09024.\
    140;35980 B09024.122;36278 B09024.141;36333 B09024.125;36333 B09024.142;36381 B09024.126"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07691 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-659761) 8388608, degreeTerms% "07691 1;0769\
    3 -1;24657 -1;24945 -2;25462 -1;27829 -2;27990 -2;29153 -2;29441 -2;33355 -1;33476 -2;3400\
    7 -1;34918 -1;34985 -2;35241 -1;35702 -2;35743 -2;35930 -2;35980 -2;36278 -1;36333 -2;3638\
    1 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07693 B09024.152;24657 B09024.144;24945 B09024.103;24945 B09024.145;25462 B09024.104;27829 B09\
    024.131;27990 B09024.105;29153 B09024.132;29441 B09024.106;27829 B09024.146;29153 B09024.107;2\
    7990 B09024.147;29441 B09024.108;33355 B09024.133;33476 B09024.109;33476 B09024.134;34007 B090\
    24.110;34918 B09024.148;34985 B09024.119;34985 B09024.149;35241 B09024.120;35702 B09024.139;35\
    743 B09024.121;35930 B09024.140;35980 B09024.122;35702 B09024.150;35930 B09024.123;35743 B0902\
    4.151;35980 B09024.124;36278 B09024.141;36333 B09024.125;36333 B09024.142;36381 B09024.126"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07691 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-916321) 16777216, degreeTerms% "07691 1;07692 -\
    1;24669 -1;24968 -2;25474 -1;27838 -2;28006 -2;29171 -2;29459 -2;33362 -1;33485 -2;34014 -1;34\
    918 -1;34985 -2;35241 -1;35702 -2;35743 -2;35930 -2;35980 -2;36278 -1;36333 -2;36381 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07692 B09024.152;24669 B09024.159;24968 B09024.111;24968 B09024.155;25474 B09024.112;27838 B09\
    024.135;28006 B09024.113;29171 B09024.136;29459 B09024.114;27838 B09024.158;29171 B09024.115;2\
    8006 B09024.156;29459 B09024.116;33362 B09024.137;33485 B09024.117;33485 B09024.138;34014 B090\
    24.118;34918 B09024.148;34985 B09024.119;34985 B09024.149;35241 B09024.120;35702 B09024.139;35\
    743 B09024.121;35930 B09024.140;35980 B09024.122;35702 B09024.150;35930 B09024.123;35743 B0902\
    4.151;35980 B09024.124;36278 B09024.141;36333 B09024.125;36333 B09024.142;36381 B09024.126"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07696 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-372789) 16777216, degreeTerms% "07696 1;07699 -\
    1;17153 -1;17565 -1;19969 -1;20531 -2;20191 -1;23822 -1;24008 -1;24947 -1;25464 -2;27991 -1;29\
    442 -2;29170 -1;29458 -2;33477 -1;34008 -2;24966 -1;28005 -1;29154 -1;33484 -1;34986 -1;35242 \
    -1;35744 -1;35981 -2;35931 -1;36334 -1;36382 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07699 B09024.162;17153 B09024.95;17565 B09024.96;19969 B09024.97;20531 B09024.98;20191 B0\
      9024.99;20531 B09024.163;23822 B09024.101;24008 B09024.102;24947 B09024.103;25464 B09024\
      .104;27991 B09024.105;29442 B09024.106;29170 B09024.107;29458 B09024.108;33477 B09024.10\
      9;34008 B09024.110;24966 B09024.111;25464 B09024.164;28005 B09024.113;29458 B09024.114;2\
      9154 B09024.115;29442 B09024.116;33484 B09024.117;34008 B09024.165;34986 B09024.119;3524\
      2 B09024.120;35744 B09024.121;35981 B09024.122;35931 B09024.166;35981 B09024.167;36334 B\
      09024.125;36382 B09024.126"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07696 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-372789) 16777216, degreeTerms% "07696 1;07699 -\
    1;17153 -1;17565 -1;20191 -1;20531 -2;19969 -1;23822 -1;24008 -1;24966 -1;25464 -2;29154 -1;29\
    442 -2;28005 -1;29458 -2;33484 -1;34008 -2;24947 -1;29170 -1;27991 -1;33477 -1;34986 -1;35242 \
    -1;35931 -1;35981 -2;35744 -1;36334 -1;36382 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07699 B09024.162;17153 B09024.95;17565 B09024.96;19969 B09024.97;20531 B09024.98;20191 B0\
      9024.99;20531 B09024.163;23822 B09024.101;24008 B09024.102;24947 B09024.103;25464 B09024\
      .104;27991 B09024.105;29442 B09024.106;29170 B09024.107;29458 B09024.108;33477 B09024.10\
      9;34008 B09024.110;24966 B09024.111;25464 B09024.164;28005 B09024.113;29458 B09024.114;2\
      9154 B09024.115;29442 B09024.116;33484 B09024.117;34008 B09024.165;34986 B09024.119;3524\
      2 B09024.120;35744 B09024.121;35981 B09024.122;35931 B09024.166;35981 B09024.167;36334 B\
      09024.125;36382 B09024.126"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07696 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-2178139) 67108864, degreeTerms% "07696 1;07698 \
    -1;19461 -1;19969 -1;20191 -1;20531 -1;23681 -1;23822 -2;24008 -1;27830 -1;27991 -1;29154 -1;2\
    9442 -1;33356 -2;33477 -2;33484 -2;34008 -2;27837 -1;28005 -1;29170 -1;29458 -1;35703 -1;3574\
    4 -1;35931 -1;35981 -1;36279 -1;36334 -2;36382 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07698 B09024.162;19461 B09024.127;19969 B09024.97;20191 B09024.168;20531 B09024.98;23681 B0902\
    4.129;23822 B09024.101;23822 B09024.169;24008 B09024.102;27830 B09024.131;27991 B09024.105;291\
    54 B09024.132;29442 B09024.106;33356 B09024.133;33477 B09024.109;33484 B09024.134;34008 B09024\
    .110;27837 B09024.135;28005 B09024.113;29170 B09024.136;29458 B09024.114;33356 B09024.170;3348\
    4 B09024.117;33477 B09024.138;34008 B09024.165;35703 B09024.139;35744 B09024.121;35931 B09024.\
    140;35981 B09024.122;36279 B09024.141;36334 B09024.125;36334 B09024.171;36382 B09024.126"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07696 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-2178139) 67108864, degreeTerms% "07696 1;0\
    7698 -1;19461 -1;20191 -1;19969 -1;20531 -1;23681 -1;23822 -2;24008 -1;27837 -1;29170 -1;2\
    8005 -1;29458 -1;33356 -2;33477 -2;33484 -2;34008 -2;27830 -1;29154 -1;27991 -1;29442 -1;3\
    5703 -1;35931 -1;35744 -1;35981 -1;36279 -1;36334 -2;36382 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07698 B09024.162;19461 B09024.127;19969 B09024.97;20191 B09024.168;20531 B09024.98;23681 B0902\
    4.129;23822 B09024.101;23822 B09024.169;24008 B09024.102;27830 B09024.131;27991 B09024.105;291\
    54 B09024.132;29442 B09024.106;33356 B09024.133;33477 B09024.109;33484 B09024.134;34008 B09024\
    .110;27837 B09024.135;28005 B09024.113;29170 B09024.136;29458 B09024.114;33356 B09024.170;3348\
    4 B09024.117;33477 B09024.138;34008 B09024.165;35703 B09024.139;35744 B09024.121;35931 B09024.\
    140;35981 B09024.122;36279 B09024.141;36334 B09024.125;36334 B09024.171;36382 B09024.126"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07696 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-350705) 8388608, degreeTerms% "07696 1;07697 -\
    1;24659 -1;24947 -1;24966 -1;25464 -1;27830 -1;27991 -1;29154 -1;29442 -1;27837 -1;29170 -1;28\
    005 -1;29458 -1;33356 -1;33477 -1;33484 -1;34008 -1;34919 -1;34986 -2;35242 -1;35703 -2;35744 \
    -2;35931 -2;35981 -2;36279 -1;36334 -2;36382 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07697 B09024.162;24659 B09024.144;24947 B09024.103;24966 B09024.145;25464 B09024.104;27830 B09\
    024.131;27991 B09024.105;29154 B09024.132;29442 B09024.106;27837 B09024.146;29170 B09024.107;2\
    8005 B09024.147;29458 B09024.108;33356 B09024.133;33477 B09024.109;33484 B09024.134;34008 B090\
    24.110;34919 B09024.148;34986 B09024.119;34986 B09024.172;35242 B09024.120;35703 B09024.139;35\
    744 B09024.121;35931 B09024.140;35981 B09024.122;35703 B09024.173;35931 B09024.166;35744 B0902\
    4.174;35981 B09024.167;36279 B09024.141;36334 B09024.125;36334 B09024.171;36382 B09024.126"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07696 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-350705) 8388608, degreeTerms% "07696 1;07697 -\
    1;24659 -1;24966 -1;24947 -1;25464 -1;27837 -1;28005 -1;29170 -1;29458 -1;27830 -1;29154 -1;27\
    991 -1;29442 -1;33356 -1;33484 -1;33477 -1;34008 -1;34919 -1;34986 -2;35242 -1;35703 -2;35744 \
    -2;35931 -2;35981 -2;36279 -1;36334 -2;36382 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07697 B09024.162;24659 B09024.144;24947 B09024.103;24966 B09024.145;25464 B09024.104;27830 B09\
    024.131;27991 B09024.105;29154 B09024.132;29442 B09024.106;27837 B09024.146;29170 B09024.107;2\
    8005 B09024.147;29458 B09024.108;33356 B09024.133;33477 B09024.109;33484 B09024.134;34008 B090\
    24.110;34919 B09024.148;34986 B09024.119;34986 B09024.172;35242 B09024.120;35703 B09024.139;35\
    744 B09024.121;35931 B09024.140;35981 B09024.122;35703 B09024.173;35931 B09024.166;35744 B0902\
    4.174;35981 B09024.167;36279 B09024.141;36334 B09024.125;36334 B09024.171;36382 B09024.126"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07700 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-219015) 67108864, degreeTerms% "07700 1;07\
    706 -1;17154 -1;17566 -1;19970 -1;20533 -1;20192 -1;20546 -1;23823 -1;24011 -1;24949 -1;25\
    465 -1;27993 -1;29444 -1;29191 -1;29479 -1;33481 -1;34012 -1;24970 -1;25475 -1;28008 -1;29\
    461 -1;29195 -1;29483 -1;33489 -1;34018 -1;34989 -1;35245 -1;35745 -1;35982 -1;35952 -1;35\
    996 -1;36335 -1;36383 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07706 B09024.152;17154 B09024.95;17566 B09024.96;19970 B09024.97;20533 B09024.98;20192 B0\
      9024.99;20546 B09024.100;23823 B09024.101;24011 B09024.102;24949 B09024.103;25465 B09024\
      .104;27993 B09024.105;29444 B09024.106;29191 B09024.107;29479 B09024.108;33481 B09024.10\
      9;34012 B09024.110;24970 B09024.111;25475 B09024.112;28008 B09024.113;29461 B09024.114;2\
      9195 B09024.115;29483 B09024.116;33489 B09024.117;34018 B09024.118;34989 B09024.119;3524\
      5 B09024.120;35745 B09024.121;35982 B09024.122;35952 B09024.123;35996 B09024.124;36335 B\
      09024.125;36383 B09024.126"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07700 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1377543) 33554432, degreeTerms% "07700 1;0\
    7705 -1;17164 -1;17566 -1;20200 -1;20533 -1;19976 -1;20546 -1;23831 -1;24011 -1;24975 -1;2\
    5465 -1;29156 -1;29444 -1;28019 -1;29479 -1;33502 -1;34012 -1;24982 -1;25475 -1;29173 -1;2\
    9461 -1;28023 -1;29483 -1;33507 -1;34018 -1;34998 -1;35245 -1;35935 -1;35982 -1;35755 -1;3\
    5996 -1;36341 -1;36383 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07705 B09024.152;17164 B09024.153;17566 B09024.96;20200 B09024.128;20533 B09024.98;19976 B0902\
    4.154;20546 B09024.100;23831 B09024.130;24011 B09024.102;24975 B09024.145;25465 B09024.104;291\
    56 B09024.132;29444 B09024.106;28019 B09024.147;29479 B09024.108;33502 B09024.134;34012 B09024\
    .110;24982 B09024.155;25475 B09024.112;29173 B09024.136;29461 B09024.114;28023 B09024.156;2948\
    3 B09024.116;33507 B09024.138;34018 B09024.118;34998 B09024.149;35245 B09024.120;35935 B09024.\
    140;35982 B09024.122;35755 B09024.151;35996 B09024.124;36341 B09024.142;36383 B09024.126"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07700 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-3355329) 67108864, degreeTerms% "07700 1;0\
    7704 -1;19445 -1;19970 -1;20200 -1;20533 -1;23682 -1;23823 -1;23831 -1;24011 -1;27828 -1;2\
    7993 -1;29156 -1;29444 -1;33360 -1;33481 -1;33502 -1;34012 -1;27836 -1;28008 -1;29173 -1;2\
    9461 -1;33366 -1;33489 -1;33507 -1;34018 -1;35707 -1;35745 -1;35935 -1;35982 -1;36280 -1;3\
    6335 -1;36341 -1;36383 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07704 B09024.152;19445 B09024.127;19970 B09024.97;20200 B09024.128;20533 B09024.98;23682 B0902\
    4.129;23823 B09024.101;23831 B09024.130;24011 B09024.102;27828 B09024.131;27993 B09024.105;291\
    56 B09024.132;29444 B09024.106;33360 B09024.133;33481 B09024.109;33502 B09024.134;34012 B09024\
    .110;27836 B09024.135;28008 B09024.113;29173 B09024.136;29461 B09024.114;33366 B09024.137;3348\
    9 B09024.117;33507 B09024.138;34018 B09024.118;35707 B09024.139;35745 B09024.121;35935 B09024.\
    140;35982 B09024.122;36280 B09024.141;36335 B09024.125;36341 B09024.142;36383 B09024.126"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09152
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09168


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07700 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-499353) 16777216, degreeTerms% "07700 1;07703 -\
    1;19447 -1;20192 -1;19976 -1;20546 -1;23682 -1;23823 -1;23831 -1;24011 -1;27859 -1;29191 -1;28\
    019 -1;29479 -1;33360 -1;33481 -1;33502 -1;34012 -1;27860 -1;29195 -1;28023 -1;29483 -1;33366 \
    -1;33489 -1;33507 -1;34018 -1;35718 -1;35952 -1;35755 -1;35996 -1;36280 -1;36335 -1;36341 -1;3\
    6383 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07703 B09024.152;19447 B09024.157;20192 B09024.99;19976 B09024.154;20546 B09024.100;23682 B090\
    24.129;23823 B09024.101;23831 B09024.130;24011 B09024.102;27859 B09024.146;29191 B09024.107;28\
    019 B09024.147;29479 B09024.108;33360 B09024.133;33481 B09024.109;33502 B09024.134;34012 B0902\
    4.110;27860 B09024.158;29195 B09024.115;28023 B09024.156;29483 B09024.116;33366 B09024.137;334\
    89 B09024.117;33507 B09024.138;34018 B09024.118;35718 B09024.150;35952 B09024.123;35755 B09024\
    .151;35996 B09024.124;36280 B09024.141;36335 B09024.125;36341 B09024.142;36383 B09024.126"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07700 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-3779653) 67108864, degreeTerms% "07700 1;07\
    702 -1;24661 -1;24949 -1;24975 -1;25465 -1;27828 -1;27993 -1;29156 -1;29444 -1;27859 -1;29\
    191 -1;28019 -1;29479 -1;33360 -1;33481 -1;33502 -1;34012 -1;34922 -1;34989 -1;34998 -1;35\
    245 -1;35707 -1;35745 -1;35935 -1;35982 -1;35718 -1;35952 -1;35755 -1;35996 -1;36280 -1;36\
    335 -1;36341 -1;36383 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07702 B09024.152;24661 B09024.144;24949 B09024.103;24975 B09024.145;25465 B09024.104;27828 B09\
    024.131;27993 B09024.105;29156 B09024.132;29444 B09024.106;27859 B09024.146;29191 B09024.107;2\
    8019 B09024.147;29479 B09024.108;33360 B09024.133;33481 B09024.109;33502 B09024.134;34012 B090\
    24.110;34922 B09024.148;34989 B09024.119;34998 B09024.149;35245 B09024.120;35707 B09024.139;35\
    745 B09024.121;35935 B09024.140;35982 B09024.122;35718 B09024.150;35952 B09024.123;35755 B0902\
    4.151;35996 B09024.124;36280 B09024.141;36335 B09024.125;36341 B09024.142;36383 B09024.126"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07700 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2820931) 67108864, degreeTerms% "07700 1;07\
    701 -1;24671 -1;24970 -1;24982 -1;25475 -1;27836 -1;28008 -1;29173 -1;29461 -1;27860 -1;29\
    195 -1;28023 -1;29483 -1;33366 -1;33489 -1;33507 -1;34018 -1;34922 -1;34989 -1;34998 -1;35\
    245 -1;35707 -1;35745 -1;35935 -1;35982 -1;35718 -1;35952 -1;35755 -1;35996 -1;36280 -1;36\
    335 -1;36341 -1;36383 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07701 B09024.152;24671 B09024.159;24970 B09024.111;24982 B09024.155;25475 B09024.112;27836 B09\
    024.135;28008 B09024.113;29173 B09024.136;29461 B09024.114;27860 B09024.158;29195 B09024.115;2\
    8023 B09024.156;29483 B09024.116;33366 B09024.137;33489 B09024.117;33507 B09024.138;34018 B090\
    24.118;34922 B09024.148;34989 B09024.119;34998 B09024.149;35245 B09024.120;35707 B09024.139;35\
    745 B09024.121;35935 B09024.140;35982 B09024.122;35718 B09024.150;35952 B09024.123;35755 B0902\
    4.151;35996 B09024.124;36280 B09024.141;36335 B09024.125;36341 B09024.142;36383 B09024.126"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07707 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (370399) 33554432, degreeTerms% "07707 1;0771\
    0 -1;17165 -1;17567 -1;19977 -1;20549 -2;20202 -1;23833 -1;24015 -1;24985 -2;25477 -2;2802\
    8 -2;29488 -4;29200 -2;33517 -2;34025 -2;35002 -1;35249 -1;35756 -1;35997 -2;35959 -1;3634\
    2 -1;36384 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07710 B09024.94;17165 B09024.95;17567 B09024.96;19977 B09024.97;20549 B09024.98;20202 B09\
      024.99;20549 B09024.100;23833 B09024.101;24015 B09024.102;24985 B09024.103;25477 B09024.\
      104;28028 B09024.105;29488 B09024.106;29200 B09024.107;29488 B09024.108;33517 B09024.109\
      \x3b34025 B09024.110;24985 B09024.111;25477 B09024.112;28028 B09024.113;29488 B09024.114\
      \x3b29200 B09024.115;29488 B09024.116;33517 B09024.117;34025 B09024.118;35002 B09024.119\
      \x3b35249 B09024.120;35756 B09024.121;35997 B09024.122;35959 B09024.123;35997 B09024.124\
      \x3b36342 B09024.125;36384 B09024.126"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07707 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (370399) 33554432, degreeTerms% "07707 1;0771\
    0 -1;17165 -1;17567 -1;20202 -1;20549 -2;19977 -1;23833 -1;24015 -1;24985 -2;25477 -2;2920\
    0 -2;29488 -4;28028 -2;33517 -2;34025 -2;35002 -1;35249 -1;35959 -1;35997 -2;35756 -1;3634\
    2 -1;36384 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07710 B09024.94;17165 B09024.95;17567 B09024.96;19977 B09024.97;20549 B09024.98;20202 B09\
      024.99;20549 B09024.100;23833 B09024.101;24015 B09024.102;24985 B09024.103;25477 B09024.\
      104;28028 B09024.105;29488 B09024.106;29200 B09024.107;29488 B09024.108;33517 B09024.109\
      \x3b34025 B09024.110;24985 B09024.111;25477 B09024.112;28028 B09024.113;29488 B09024.114\
      \x3b29200 B09024.115;29488 B09024.116;33517 B09024.117;34025 B09024.118;35002 B09024.119\
      \x3b35249 B09024.120;35756 B09024.121;35997 B09024.122;35959 B09024.123;35997 B09024.124\
      \x3b36342 B09024.125;36384 B09024.126"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07707 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-103607) 2097152, degreeTerms% "07707 1;0770\
    9 -1;19442 -1;19977 -1;20202 -1;20549 -1;23685 -1;23833 -2;24015 -1;27858 -2;28028 -2;2920\
    0 -2;29488 -2;33373 -2;33517 -4;34025 -2;35725 -1;35756 -1;35959 -1;35997 -1;36281 -1;3634\
    2 -2;36384 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07709 B09024.94;19442 B09024.127;19977 B09024.97;20202 B09024.128;20549 B09024.98;23685 B09024\
    .129;23833 B09024.101;23833 B09024.130;24015 B09024.102;27858 B09024.131;28028 B09024.105;2920\
    0 B09024.132;29488 B09024.106;33373 B09024.133;33517 B09024.109;33517 B09024.134;34025 B09024.\
    110;27858 B09024.135;28028 B09024.113;29200 B09024.136;29488 B09024.114;33373 B09024.137;3351\
    7 B09024.117;33517 B09024.138;34025 B09024.118;35725 B09024.139;35756 B09024.121;35959 B09024.\
    140;35997 B09024.122;36281 B09024.141;36342 B09024.125;36342 B09024.142;36384 B09024.126"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07707 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-103607) 2097152, degreeTerms% "07707 1;0770\
    9 -1;19442 -1;20202 -1;19977 -1;20549 -1;23685 -1;23833 -2;24015 -1;27858 -2;29200 -2;2802\
    8 -2;29488 -2;33373 -2;33517 -4;34025 -2;35725 -1;35959 -1;35756 -1;35997 -1;36281 -1;3634\
    2 -2;36384 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07709 B09024.94;19442 B09024.127;19977 B09024.97;20202 B09024.128;20549 B09024.98;23685 B09024\
    .129;23833 B09024.101;23833 B09024.130;24015 B09024.102;27858 B09024.131;28028 B09024.105;2920\
    0 B09024.132;29488 B09024.106;33373 B09024.133;33517 B09024.109;33517 B09024.134;34025 B09024.\
    110;27858 B09024.135;28028 B09024.113;29200 B09024.136;29488 B09024.114;33373 B09024.137;3351\
    7 B09024.117;33517 B09024.138;34025 B09024.118;35725 B09024.139;35756 B09024.121;35959 B09024.\
    140;35997 B09024.122;36281 B09024.141;36342 B09024.125;36342 B09024.142;36384 B09024.126"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07707 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (1673337) 67108864, degreeTerms% "07707 1;07708 -\
    1;24674 -1;24985 -2;25477 -1;27858 -2;28028 -2;29200 -2;29488 -2;33373 -1;33517 -2;34025 -1;34\
    926 -1;35002 -2;35249 -1;35725 -2;35756 -2;35959 -2;35997 -2;36281 -1;36342 -2;36384 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07708 B09024.143;24674 B09024.144;24985 B09024.103;24985 B09024.145;25477 B09024.104;27858 B09\
    024.131;28028 B09024.105;29200 B09024.132;29488 B09024.106;27858 B09024.146;29200 B09024.107;2\
    8028 B09024.147;29488 B09024.108;33373 B09024.133;33517 B09024.109;33517 B09024.134;34025 B090\
    24.110;34926 B09024.148;35002 B09024.119;35002 B09024.149;35249 B09024.120;35725 B09024.139;35\
    756 B09024.121;35959 B09024.140;35997 B09024.122;35725 B09024.150;35959 B09024.123;35756 B0902\
    4.151;35997 B09024.124;36281 B09024.141;36342 B09024.125;36342 B09024.142;36384 B09024.126"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (1673337) 67108864, degreeTerms% "07707 1;07708 -\
    1;24674 -1;24985 -2;25477 -1;27858 -2;28028 -2;29200 -2;29488 -2;33373 -1;33517 -2;34025 -1;34\
    926 -1;35002 -2;35249 -1;35725 -2;35756 -2;35959 -2;35997 -2;36281 -1;36342 -2;36384 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07711 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (256659) 67108864, degreeTerms% "07711 1;0771\
    6 -1;17166 -1;17568 -1;19952 -1;20550 -1;20283 -1;20696 -1;23837 -1;24016 -1;24986 -2;2548\
    0 -2;27965 -2;29491 -2;29831 -2;30090 -2;33674 -2;34208 -2;35053 -1;35352 -1;35783 -1;3604\
    3 -1;36174 -1;36292 -1;36423 -1;36563 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07716 B09024.175;17166 B09024.176;17568 B09024.177;19952 B09024.178;20550 B09024.179;20283 B09\
    024.180;20696 B09024.181;23837 B09024.182;24016 B09024.183;24986 B09024.184;25480 B09024.185;2\
    7965 B09024.186;29491 B09024.187;29831 B09024.188;30090 B09024.189;33674 B09024.190;34208 B090\
    24.191;24986 B09024.192;25480 B09024.193;27965 B09024.194;29491 B09024.195;29831 B09024.196;30\
    090 B09024.197;33674 B09024.198;34208 B09024.199;35053 B09024.200;35352 B09024.201;35783 B0902\
    4.202;36043 B09024.203;36174 B09024.204;36292 B09024.205;36423 B09024.206;36563 B09024.207"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07711 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-533577) 33554432, degreeTerms% "07711 1;07715 \
    -1;17341 -1;17568 -1;20414 -1;20550 -1;20491 -1;20696 -1;23956 -1;24016 -1;25362 -2;25480 -2;2\
    9203 -2;29491 -2;29999 -2;30090 -2;34026 -2;34208 -2;35250 -1;35352 -1;35998 -1;36043 -1;3625\
    1 -1;36292 -1;36491 -1;36563 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07715 B09024.175;17341 B09024.208;17568 B09024.177;20414 B09024.209;20550 B09024.179;20491 B09\
    024.210;20696 B09024.181;23956 B09024.211;24016 B09024.183;25362 B09024.212;25480 B09024.185;2\
    9203 B09024.213;29491 B09024.187;29999 B09024.214;30090 B09024.189;34026 B09024.215;34208 B090\
    24.191;25362 B09024.216;25480 B09024.193;29203 B09024.217;29491 B09024.195;29999 B09024.218;30\
    090 B09024.197;34026 B09024.219;34208 B09024.199;35250 B09024.220;35352 B09024.201;35998 B0902\
    4.221;36043 B09024.203;36251 B09024.222;36292 B09024.205;36491 B09024.223;36563 B09024.207"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07711 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-88157) 8388608, degreeTerms% "07711 1;0771\
    4 -1;18986 -1;19952 -1;20414 -1;20550 -1;23689 -1;23837 -1;23956 -1;24016 -1;27782 -2;2796\
    5 -2;29203 -2;29491 -2;33518 -2;33674 -2;34026 -2;34208 -2;35757 -1;35783 -1;35998 -1;3604\
    3 -1;36385 -1;36423 -1;36491 -1;36563 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07714 B09024.175;18986 B09024.224;19952 B09024.178;20414 B09024.209;20550 B09024.179;23689 B09\
    024.225;23837 B09024.182;23956 B09024.211;24016 B09024.183;27782 B09024.226;27965 B09024.186;2\
    9203 B09024.213;29491 B09024.187;33518 B09024.227;33674 B09024.190;34026 B09024.215;34208 B090\
    24.191;27782 B09024.228;27965 B09024.194;29203 B09024.217;29491 B09024.195;33518 B09024.229;33\
    674 B09024.198;34026 B09024.219;34208 B09024.199;35757 B09024.230;35783 B09024.202;35998 B0902\
    4.221;36043 B09024.203;36385 B09024.231;36423 B09024.206;36491 B09024.223;36563 B09024.207"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07711 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-815) 67108864, degreeTerms% "07711 1;0771\
    3 -1;20040 -1;20283 -1;20491 -1;20696 -1;23689 -1;23837 -1;23956 -1;24016 -1;29718 -2;2983\
    1 -2;29999 -2;30090 -2;33518 -2;33674 -2;34026 -2;34208 -2;36140 -1;36174 -1;36251 -1;3629\
    2 -1;36385 -1;36423 -1;36491 -1;36563 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07713 B09024.175;20040 B09024.232;20283 B09024.180;20491 B09024.210;20696 B09024.181;23689 B09\
    024.225;23837 B09024.182;23956 B09024.211;24016 B09024.183;29718 B09024.233;29831 B09024.188;2\
    9999 B09024.214;30090 B09024.189;33518 B09024.227;33674 B09024.190;34026 B09024.215;34208 B090\
    24.191;29718 B09024.234;29831 B09024.196;29999 B09024.218;30090 B09024.197;33518 B09024.229;33\
    674 B09024.198;34026 B09024.219;34208 B09024.199;36140 B09024.235;36174 B09024.204;36251 B0902\
    4.222;36292 B09024.205;36385 B09024.231;36423 B09024.206;36491 B09024.223;36563 B09024.207"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07711 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-127443) 33554432, degreeTerms% "07711 1;07\
    712 -1;24765 -1;24986 -1;25362 -1;25480 -1;27782 -1;27965 -1;29203 -1;29491 -1;29718 -1;29\
    831 -1;29999 -1;30090 -1;33518 -1;33674 -1;34026 -1;34208 -1;33109 -1;35053 -1;35250 -1;35\
    352 -1;35757 -1;35783 -1;35998 -1;36043 -1;36140 -1;36174 -1;36251 -1;36292 -1;36385 -1;36\
    423 -1;36491 -1;36563 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07712 B09024.236;24765 B09024.237;24986 B09024.184;25362 B09024.212;25480 B09024.185;27782 B09\
    024.226;27965 B09024.186;29203 B09024.213;29491 B09024.187;29718 B09024.233;29831 B09024.188;2\
    9999 B09024.214;30090 B09024.189;33518 B09024.227;33674 B09024.190;34026 B09024.215;34208 B090\
    24.191;33109 B09024.238;35053 B09024.200;35250 B09024.220;35352 B09024.201;35757 B09024.230;35\
    783 B09024.202;35998 B09024.221;36043 B09024.203;36140 B09024.235;36174 B09024.204;36251 B0902\
    4.222;36292 B09024.205;36385 B09024.231;36423 B09024.206;36491 B09024.223;36563 B09024.207"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-127443) 33554432, degreeTerms% "07711 1;07\
    712 -1;24765 -1;24986 -1;25362 -1;25480 -1;27782 -1;27965 -1;29203 -1;29491 -1;29718 -1;29\
    831 -1;29999 -1;30090 -1;33518 -1;33674 -1;34026 -1;34208 -1;33109 -1;35053 -1;35250 -1;35\
    352 -1;35757 -1;35783 -1;35998 -1;36043 -1;36140 -1;36174 -1;36251 -1;36292 -1;36385 -1;36\
    423 -1;36491 -1;36563 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07717 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-607449) 33554432, degreeTerms% "07717 1;07722 \
    -1;17167 -1;17569 -1;19954 -1;20552 -1;20276 -1;20691 -1;23838 -1;24018 -1;24989 -2;25482 -2;2\
    7969 -2;29494 -2;29823 -2;30080 -2;33675 -2;34209 -2;35054 -1;35353 -1;35784 -1;36044 -1;3617\
    5 -1;36293 -1;36424 -1;36564 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07722 B09024.175;17167 B09024.176;17569 B09024.177;19954 B09024.178;20552 B09024.179;20276 B09\
    024.180;20691 B09024.181;23838 B09024.182;24018 B09024.183;24989 B09024.184;25482 B09024.185;2\
    7969 B09024.186;29494 B09024.187;29823 B09024.239;30080 B09024.189;33675 B09024.190;34209 B090\
    24.191;24989 B09024.192;25482 B09024.193;27969 B09024.194;29494 B09024.195;29823 B09024.240;30\
    080 B09024.197;33675 B09024.198;34209 B09024.199;35054 B09024.200;35353 B09024.201;35784 B0902\
    4.202;36044 B09024.203;36175 B09024.204;36293 B09024.205;36424 B09024.206;36564 B09024.207"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09168
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09184


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07717 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1395637) 16777216, degreeTerms% "07717 1;07721 \
    -1;17342 -1;17569 -1;20415 -1;20552 -1;20487 -1;20691 -1;23957 -1;24018 -1;25364 -2;25482 -2;2\
    9205 -2;29494 -2;29989 -2;30080 -2;34027 -2;34209 -2;35251 -1;35353 -1;35999 -1;36044 -1;3625\
    2 -1;36293 -1;36492 -1;36564 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07721 B09024.175;17342 B09024.208;17569 B09024.177;20415 B09024.209;20552 B09024.179;20487 B09\
    024.210;20691 B09024.181;23957 B09024.211;24018 B09024.183;25364 B09024.212;25482 B09024.185;2\
    9205 B09024.213;29494 B09024.187;29989 B09024.214;30080 B09024.189;34027 B09024.215;34209 B090\
    24.191;25364 B09024.216;25482 B09024.193;29205 B09024.217;29494 B09024.195;29989 B09024.218;30\
    080 B09024.197;34027 B09024.219;34209 B09024.199;35251 B09024.220;35353 B09024.201;35999 B0902\
    4.221;36044 B09024.203;36252 B09024.241;36293 B09024.205;36492 B09024.223;36564 B09024.207"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07717 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (536265) 67108864, degreeTerms% "07717 1;0772\
    0 -1;18991 -1;19954 -1;20415 -1;20552 -1;23690 -1;23838 -1;23957 -1;24018 -1;27785 -2;2796\
    9 -2;29205 -2;29494 -2;33519 -2;33675 -2;34027 -2;34209 -2;35758 -1;35784 -1;35999 -1;3604\
    4 -1;36386 -1;36424 -1;36492 -1;36564 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07720 B09024.175;18991 B09024.224;19954 B09024.178;20415 B09024.209;20552 B09024.179;23690 B09\
    024.225;23838 B09024.182;23957 B09024.211;24018 B09024.183;27785 B09024.226;27969 B09024.186;2\
    9205 B09024.213;29494 B09024.187;33519 B09024.227;33675 B09024.190;34027 B09024.215;34209 B090\
    24.191;27785 B09024.228;27969 B09024.194;29205 B09024.217;29494 B09024.195;33519 B09024.229;33\
    675 B09024.198;34027 B09024.219;34209 B09024.199;35758 B09024.242;35784 B09024.202;35999 B0902\
    4.221;36044 B09024.203;36386 B09024.231;36424 B09024.206;36492 B09024.223;36564 B09024.207"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07717 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (169015) 33554432, degreeTerms% "07717 1;0771\
    9 -1;20034 -1;20276 -1;20487 -1;20691 -1;23690 -1;23838 -1;23957 -1;24018 -1;29701 -2;2982\
    3 -2;29989 -2;30080 -2;33519 -2;33675 -2;34027 -2;34209 -2;36141 -1;36175 -1;36252 -1;3629\
    3 -1;36386 -1;36424 -1;36492 -1;36564 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07719 B09024.175;20034 B09024.232;20276 B09024.180;20487 B09024.210;20691 B09024.181;23690 B09\
    024.225;23838 B09024.182;23957 B09024.211;24018 B09024.183;29701 B09024.233;29823 B09024.239;2\
    9989 B09024.214;30080 B09024.189;33519 B09024.227;33675 B09024.190;34027 B09024.215;34209 B090\
    24.191;29701 B09024.234;29823 B09024.240;29989 B09024.218;30080 B09024.197;33519 B09024.229;33\
    675 B09024.198;34027 B09024.219;34209 B09024.199;36141 B09024.243;36175 B09024.204;36252 B0902\
    4.241;36293 B09024.205;36386 B09024.231;36424 B09024.206;36492 B09024.223;36564 B09024.207"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07717 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (507685) 33554432, degreeTerms% "07717 1;0771\
    8 -1;24766 -1;24989 -1;25364 -1;25482 -1;27785 -1;27969 -1;29205 -1;29494 -1;29701 -1;2982\
    3 -1;29989 -1;30080 -1;33519 -1;33675 -1;34027 -1;34209 -1;33112 -1;35054 -1;35251 -1;3535\
    3 -1;35758 -1;35784 -1;35999 -1;36044 -1;36141 -1;36175 -1;36252 -1;36293 -1;36386 -1;3642\
    4 -1;36492 -1;36564 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07718 B09024.236;24766 B09024.237;24989 B09024.184;25364 B09024.212;25482 B09024.185;27785 B09\
    024.226;27969 B09024.186;29205 B09024.213;29494 B09024.187;29701 B09024.233;29823 B09024.239;2\
    9989 B09024.214;30080 B09024.189;33519 B09024.227;33675 B09024.190;34027 B09024.215;34209 B090\
    24.191;33112 B09024.238;35054 B09024.200;35251 B09024.220;35353 B09024.201;35758 B09024.242;35\
    784 B09024.202;35999 B09024.221;36044 B09024.203;36141 B09024.243;36175 B09024.204;36252 B0902\
    4.241;36293 B09024.205;36386 B09024.231;36424 B09024.206;36492 B09024.223;36564 B09024.207"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (507685) 33554432, degreeTerms% "07717 1;0771\
    8 -1;24766 -1;24989 -1;25364 -1;25482 -1;27785 -1;27969 -1;29205 -1;29494 -1;29701 -1;2982\
    3 -1;29989 -1;30080 -1;33519 -1;33675 -1;34027 -1;34209 -1;33112 -1;35054 -1;35251 -1;3535\
    3 -1;35758 -1;35784 -1;35999 -1;36044 -1;36141 -1;36175 -1;36252 -1;36293 -1;36386 -1;3642\
    4 -1;36492 -1;36564 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07723 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-508399) 67108864, degreeTerms% "07723 1;07729 -\
    1;17168 -1;17570 -1;19953 -1;20553 -1;20285 -1;20698 -1;23839 -1;24019 -1;24987 -1;25481 -1;27\
    966 -1;29493 -1;29832 -1;30091 -1;33676 -1;34210 -1;24990 -1;25483 -1;27968 -1;29495 -1;29833 \
    -1;30092 -1;33677 -1;34211 -1;35055 -1;35354 -1;35785 -1;36045 -1;36176 -1;36294 -1;36425 -1;3\
    6565 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07729 B09024.175;17168 B09024.176;17570 B09024.177;19953 B09024.178;20553 B09024.179;20285 B09\
    024.180;20698 B09024.181;23839 B09024.182;24019 B09024.183;24987 B09024.184;25481 B09024.185;2\
    7966 B09024.186;29493 B09024.187;29832 B09024.239;30091 B09024.189;33676 B09024.190;34210 B090\
    24.191;24990 B09024.192;25483 B09024.193;27968 B09024.194;29495 B09024.195;29833 B09024.196;30\
    092 B09024.197;33677 B09024.198;34211 B09024.199;35055 B09024.200;35354 B09024.201;35785 B0902\
    4.202;36045 B09024.203;36176 B09024.204;36294 B09024.205;36425 B09024.206;36565 B09024.207"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07723 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-3137701) 67108864, degreeTerms% "07723 1;07\
    728 -1;17343 -1;17570 -1;20416 -1;20553 -1;20492 -1;20698 -1;23958 -1;24019 -1;25363 -1;25\
    481 -1;29204 -1;29493 -1;30000 -1;30091 -1;34028 -1;34210 -1;25365 -1;25483 -1;29206 -1;29\
    495 -1;30001 -1;30092 -1;34029 -1;34211 -1;35252 -1;35354 -1;36000 -1;36045 -1;36253 -1;36\
    294 -1;36493 -1;36565 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07728 B09024.175;17343 B09024.208;17570 B09024.177;20416 B09024.209;20553 B09024.179;20492 B09\
    024.210;20698 B09024.181;23958 B09024.211;24019 B09024.183;25363 B09024.212;25481 B09024.185;2\
    9204 B09024.213;29493 B09024.187;30000 B09024.214;30091 B09024.189;34028 B09024.215;34210 B090\
    24.191;25365 B09024.216;25483 B09024.193;29206 B09024.217;29495 B09024.195;30001 B09024.218;30\
    092 B09024.197;34029 B09024.219;34211 B09024.199;35252 B09024.220;35354 B09024.201;36000 B0902\
    4.221;36045 B09024.203;36253 B09024.222;36294 B09024.205;36493 B09024.223;36565 B09024.207"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07723 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (1359177) 67108864, degreeTerms% "07723 1;07727 -\
    1;18990 -1;19953 -1;20416 -1;20553 -1;23691 -1;23839 -1;23958 -1;24019 -1;27783 -1;27966 -1;29\
    204 -1;29493 -1;33520 -1;33676 -1;34028 -1;34210 -1;27784 -1;27968 -1;29206 -1;29495 -1;33521 \
    -1;33677 -1;34029 -1;34211 -1;35759 -1;35785 -1;36000 -1;36045 -1;36387 -1;36425 -1;36493 -1;3\
    6565 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07727 B09024.175;18990 B09024.224;19953 B09024.178;20416 B09024.209;20553 B09024.179;23691 B09\
    024.225;23839 B09024.182;23958 B09024.211;24019 B09024.183;27783 B09024.226;27966 B09024.186;2\
    9204 B09024.213;29493 B09024.187;33520 B09024.227;33676 B09024.190;34028 B09024.215;34210 B090\
    24.191;27784 B09024.228;27968 B09024.194;29206 B09024.217;29495 B09024.195;33521 B09024.229;33\
    677 B09024.198;34029 B09024.219;34211 B09024.199;35759 B09024.242;35785 B09024.202;36000 B0902\
    4.221;36045 B09024.203;36387 B09024.231;36425 B09024.206;36493 B09024.223;36565 B09024.207"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07723 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-200485) 4194304, degreeTerms% "07723 1;0772\
    6 -1;20041 -1;20285 -1;20492 -1;20698 -1;23691 -1;23839 -1;23958 -1;24019 -1;29710 -1;2983\
    2 -1;30000 -1;30091 -1;33520 -1;33676 -1;34028 -1;34210 -1;29719 -1;29833 -1;30001 -1;3009\
    2 -1;33521 -1;33677 -1;34029 -1;34211 -1;36142 -1;36176 -1;36253 -1;36294 -1;36387 -1;3642\
    5 -1;36493 -1;36565 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07726 B09024.175;20041 B09024.232;20285 B09024.180;20492 B09024.210;20698 B09024.181;23691 B09\
    024.225;23839 B09024.182;23958 B09024.211;24019 B09024.183;29710 B09024.233;29832 B09024.239;3\
    0000 B09024.214;30091 B09024.189;33520 B09024.227;33676 B09024.190;34028 B09024.215;34210 B090\
    24.191;29719 B09024.234;29833 B09024.196;30001 B09024.218;30092 B09024.197;33521 B09024.229;33\
    677 B09024.198;34029 B09024.219;34211 B09024.199;36142 B09024.235;36176 B09024.204;36253 B0902\
    4.222;36294 B09024.205;36387 B09024.231;36425 B09024.206;36493 B09024.223;36565 B09024.207"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07723 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (254183) 16777216, degreeTerms% "07723 1;0772\
    5 -1;24757 -1;24987 -1;25363 -1;25481 -1;27783 -1;27966 -1;29204 -1;29493 -1;29710 -1;2983\
    2 -1;30000 -1;30091 -1;33520 -1;33676 -1;34028 -1;34210 -1;33091 -1;35055 -1;35252 -1;3535\
    4 -1;35759 -1;35785 -1;36000 -1;36045 -1;36142 -1;36176 -1;36253 -1;36294 -1;36387 -1;3642\
    5 -1;36493 -1;36565 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07725 B09024.175;24757 B09024.237;24987 B09024.184;25363 B09024.212;25481 B09024.185;27783 B09\
    024.226;27966 B09024.186;29204 B09024.213;29493 B09024.187;29710 B09024.233;29832 B09024.239;3\
    0000 B09024.214;30091 B09024.189;33520 B09024.227;33676 B09024.190;34028 B09024.215;34210 B090\
    24.191;33091 B09024.238;35055 B09024.200;35252 B09024.220;35354 B09024.201;35759 B09024.242;35\
    785 B09024.202;36000 B09024.221;36045 B09024.203;36142 B09024.235;36176 B09024.204;36253 B0902\
    4.222;36294 B09024.205;36387 B09024.231;36425 B09024.206;36493 B09024.223;36565 B09024.207"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07723 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-355555) 67108864, degreeTerms% "07723 1;07\
    724 -1;24767 -1;24990 -1;25365 -1;25483 -1;27784 -1;27968 -1;29206 -1;29495 -1;29719 -1;29\
    833 -1;30001 -1;30092 -1;33521 -1;33677 -1;34029 -1;34211 -1;33091 -1;35055 -1;35252 -1;35\
    354 -1;35759 -1;35785 -1;36000 -1;36045 -1;36142 -1;36176 -1;36253 -1;36294 -1;36387 -1;36\
    425 -1;36493 -1;36565 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07724 B09024.175;24767 B09024.244;24990 B09024.192;25365 B09024.216;25483 B09024.193;27784 B09\
    024.228;27968 B09024.194;29206 B09024.217;29495 B09024.195;29719 B09024.234;29833 B09024.196;3\
    0001 B09024.218;30092 B09024.197;33521 B09024.229;33677 B09024.198;34029 B09024.219;34211 B090\
    24.199;33091 B09024.238;35055 B09024.200;35252 B09024.220;35354 B09024.201;35759 B09024.242;35\
    785 B09024.202;36000 B09024.221;36045 B09024.203;36142 B09024.235;36176 B09024.204;36253 B0902\
    4.222;36294 B09024.205;36387 B09024.231;36425 B09024.206;36493 B09024.223;36565 B09024.207"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07730 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-234363) 8388608, degreeTerms% "07730 1;07735 -\
    1;17170 -1;17571 -1;19955 -1;20554 -1;20286 -1;20699 -1;23840 -1;24020 -1;24991 -2;25484 -2;27\
    970 -2;29496 -2;29834 -2;30094 -2;33678 -2;34213 -2;35056 -1;35356 -1;35788 -1;36049 -1;36179 \
    -1;36298 -1;36429 -1;36566 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07735 B09024.175;17170 B09024.176;17571 B09024.177;19955 B09024.178;20554 B09024.179;20286 B09\
    024.180;20699 B09024.181;23840 B09024.182;24020 B09024.183;24991 B09024.184;25484 B09024.185;2\
    7970 B09024.186;29496 B09024.187;29834 B09024.188;30094 B09024.189;33678 B09024.190;34213 B090\
    24.191;24991 B09024.192;25484 B09024.193;27970 B09024.194;29496 B09024.195;29834 B09024.196;30\
    094 B09024.197;33678 B09024.198;34213 B09024.199;35056 B09024.200;35356 B09024.201;35788 B0902\
    4.202;36049 B09024.203;36179 B09024.204;36298 B09024.205;36429 B09024.206;36566 B09024.207"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07730 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-310171) 67108864, degreeTerms% "07730 1;07734 \
    -1;17324 -1;17571 -1;20417 -1;20554 -1;20467 -1;20699 -1;23959 -1;24020 -1;25366 -2;25484 -2;2\
    9207 -2;29496 -2;30002 -2;30094 -2;34031 -2;34213 -2;35254 -1;35356 -1;36002 -1;36049 -1;3625\
    7 -1;36298 -1;36494 -1;36566 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07734 B09024.175;17324 B09024.208;17571 B09024.177;20417 B09024.209;20554 B09024.179;20467 B09\
    024.210;20699 B09024.181;23959 B09024.211;24020 B09024.183;25366 B09024.212;25484 B09024.185;2\
    9207 B09024.213;29496 B09024.187;30002 B09024.214;30094 B09024.189;34031 B09024.215;34213 B090\
    24.191;25366 B09024.216;25484 B09024.193;29207 B09024.217;29496 B09024.195;30002 B09024.218;30\
    094 B09024.197;34031 B09024.219;34213 B09024.199;35254 B09024.220;35356 B09024.201;36002 B0902\
    4.221;36049 B09024.203;36257 B09024.222;36298 B09024.205;36494 B09024.223;36566 B09024.207"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07730 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (1435849) 67108864, degreeTerms% "07730 1;07733 \
    -1;18987 -1;19955 -1;20417 -1;20554 -1;23692 -1;23840 -1;23959 -1;24020 -1;27783 -2;27970 -2;2\
    9207 -2;29496 -2;33522 -2;33678 -2;34031 -2;34213 -2;35759 -1;35788 -1;36002 -1;36049 -1;3639\
    1 -1;36429 -1;36494 -1;36566 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07733 B09024.175;18987 B09024.224;19955 B09024.178;20417 B09024.209;20554 B09024.179;23692 B09\
    024.225;23840 B09024.182;23959 B09024.211;24020 B09024.183;27783 B09024.245;27970 B09024.186;2\
    9207 B09024.213;29496 B09024.187;33522 B09024.227;33678 B09024.190;34031 B09024.215;34213 B090\
    24.191;27783 B09024.246;27970 B09024.194;29207 B09024.217;29496 B09024.195;33522 B09024.229;33\
    678 B09024.198;34031 B09024.219;34213 B09024.199;35759 B09024.230;35788 B09024.202;36002 B0902\
    4.221;36049 B09024.203;36391 B09024.231;36429 B09024.206;36494 B09024.223;36566 B09024.207"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07730 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1903929) 67108864, degreeTerms% "07730 1;0\
    7732 -1;20042 -1;20286 -1;20467 -1;20699 -1;23692 -1;23840 -1;23959 -1;24020 -1;29721 -2;2\
    9834 -2;30002 -2;30094 -2;33522 -2;33678 -2;34031 -2;34213 -2;36145 -1;36179 -1;36257 -1;3\
    6298 -1;36391 -1;36429 -1;36494 -1;36566 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07732 B09024.175;20042 B09024.232;20286 B09024.180;20467 B09024.210;20699 B09024.181;23692 B09\
    024.225;23840 B09024.182;23959 B09024.211;24020 B09024.183;29721 B09024.233;29834 B09024.188;3\
    0002 B09024.214;30094 B09024.189;33522 B09024.227;33678 B09024.190;34031 B09024.215;34213 B090\
    24.191;29721 B09024.234;29834 B09024.196;30002 B09024.218;30094 B09024.197;33522 B09024.229;33\
    678 B09024.198;34031 B09024.219;34213 B09024.199;36145 B09024.235;36179 B09024.204;36257 B0902\
    4.222;36298 B09024.205;36391 B09024.231;36429 B09024.206;36494 B09024.223;36566 B09024.207"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07730 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (1139959) 67108864, degreeTerms% "07730 1;07\
    731 -1;24769 -1;24991 -1;25366 -1;25484 -1;27783 -1;27970 -1;29207 -1;29496 -1;29721 -1;29\
    834 -1;30002 -1;30094 -1;33522 -1;33678 -1;34031 -1;34213 -1;33111 -1;35056 -1;35254 -1;35\
    356 -1;35759 -1;35788 -1;36002 -1;36049 -1;36145 -1;36179 -1;36257 -1;36298 -1;36391 -1;36\
    429 -1;36494 -1;36566 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07731 B09024.236;24769 B09024.237;24991 B09024.184;25366 B09024.212;25484 B09024.185;27783 B09\
    024.245;27970 B09024.186;29207 B09024.213;29496 B09024.187;29721 B09024.233;29834 B09024.188;3\
    0002 B09024.214;30094 B09024.189;33522 B09024.227;33678 B09024.190;34031 B09024.215;34213 B090\
    24.191;33111 B09024.238;35056 B09024.200;35254 B09024.220;35356 B09024.201;35759 B09024.230;35\
    788 B09024.202;36002 B09024.221;36049 B09024.203;36145 B09024.235;36179 B09024.204;36257 B0902\
    4.222;36298 B09024.205;36391 B09024.231;36429 B09024.206;36494 B09024.223;36566 B09024.207"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09184
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09200


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07730 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (1139959) 67108864, degreeTerms% "07730 1;07731 -\
    1;24769 -1;24991 -1;25366 -1;25484 -1;27783 -1;27970 -1;29207 -1;29496 -1;29721 -1;29834 -1;30\
    002 -1;30094 -1;33522 -1;33678 -1;34031 -1;34213 -1;33111 -1;35056 -1;35254 -1;35356 -1;35759 \
    -1;35788 -1;36002 -1;36049 -1;36145 -1;36179 -1;36257 -1;36298 -1;36391 -1;36429 -1;36494 -1;3\
    6566 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07731 B09024.236;24769 B09024.237;24991 B09024.184;25366 B09024.212;25484 B09024.185;27783 B09\
    024.245;27970 B09024.186;29207 B09024.213;29496 B09024.187;29721 B09024.233;29834 B09024.188;3\
    0002 B09024.214;30094 B09024.189;33522 B09024.227;33678 B09024.190;34031 B09024.215;34213 B090\
    24.191;33111 B09024.238;35056 B09024.200;35254 B09024.220;35356 B09024.201;35759 B09024.230;35\
    788 B09024.202;36002 B09024.221;36049 B09024.203;36145 B09024.235;36179 B09024.204;36257 B0902\
    4.222;36298 B09024.205;36391 B09024.231;36429 B09024.206;36494 B09024.223;36566 B09024.207"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07736 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (1420665) 67108864, degreeTerms% "07736 1;07742 -\
    1;17171 -1;17572 -1;19957 -1;20556 -1;20287 -1;20701 -1;23841 -1;24022 -1;24992 -1;25485 -1;27\
    973 -1;29498 -1;29835 -1;30095 -1;33679 -1;34214 -1;24993 -1;25486 -1;27974 -1;29499 -1;29836 \
    -1;30096 -1;33680 -1;34215 -1;35057 -1;35357 -1;35789 -1;36050 -1;36180 -1;36299 -1;36430 -1;3\
    6567 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07742 B09024.175;17171 B09024.176;17572 B09024.177;19957 B09024.178;20556 B09024.179;20287 B09\
    024.180;20701 B09024.181;23841 B09024.182;24022 B09024.183;24992 B09024.184;25485 B09024.185;2\
    7973 B09024.186;29498 B09024.187;29835 B09024.188;30095 B09024.189;33679 B09024.190;34214 B090\
    24.191;24993 B09024.192;25486 B09024.193;27974 B09024.194;29499 B09024.195;29836 B09024.196;30\
    096 B09024.197;33680 B09024.198;34215 B09024.199;35057 B09024.200;35357 B09024.201;35789 B0902\
    4.202;36050 B09024.203;36180 B09024.204;36299 B09024.205;36430 B09024.206;36567 B09024.207"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07736 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-482559) 33554432, degreeTerms% "07736 1;07741 -\
    1;17331 -1;17572 -1;20419 -1;20556 -1;20481 -1;20701 -1;23961 -1;24022 -1;25367 -1;25485 -1;29\
    209 -1;29498 -1;30003 -1;30095 -1;34032 -1;34214 -1;25369 -1;25486 -1;29210 -1;29499 -1;30004 \
    -1;30096 -1;34033 -1;34215 -1;35255 -1;35357 -1;36003 -1;36050 -1;36258 -1;36299 -1;36495 -1;3\
    6567 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07741 B09024.175;17331 B09024.208;17572 B09024.177;20419 B09024.209;20556 B09024.179;20481 B09\
    024.210;20701 B09024.181;23961 B09024.211;24022 B09024.183;25367 B09024.212;25485 B09024.185;2\
    9209 B09024.213;29498 B09024.187;30003 B09024.214;30095 B09024.189;34032 B09024.215;34214 B090\
    24.191;25369 B09024.216;25486 B09024.193;29210 B09024.217;29499 B09024.195;30004 B09024.218;30\
    096 B09024.197;34033 B09024.219;34215 B09024.199;35255 B09024.220;35357 B09024.201;36003 B0902\
    4.221;36050 B09024.203;36258 B09024.222;36299 B09024.205;36495 B09024.223;36567 B09024.207"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07736 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (1425263) 67108864, degreeTerms% "07736 1;07740 -\
    1;18992 -1;19957 -1;20419 -1;20556 -1;23693 -1;23841 -1;23961 -1;24022 -1;27786 -1;27973 -1;29\
    209 -1;29498 -1;33523 -1;33679 -1;34032 -1;34214 -1;27787 -1;27974 -1;29210 -1;29499 -1;33524 \
    -1;33680 -1;34033 -1;34215 -1;35760 -1;35789 -1;36003 -1;36050 -1;36392 -1;36430 -1;36495 -1;3\
    6567 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07740 B09024.175;18992 B09024.224;19957 B09024.178;20419 B09024.209;20556 B09024.179;23693 B09\
    024.225;23841 B09024.182;23961 B09024.211;24022 B09024.183;27786 B09024.226;27973 B09024.186;2\
    9209 B09024.213;29498 B09024.187;33523 B09024.227;33679 B09024.190;34032 B09024.215;34214 B090\
    24.191;27787 B09024.228;27974 B09024.194;29210 B09024.217;29499 B09024.195;33524 B09024.229;33\
    680 B09024.198;34033 B09024.219;34215 B09024.199;35760 B09024.230;35789 B09024.202;36003 B0902\
    4.221;36050 B09024.203;36392 B09024.231;36430 B09024.206;36495 B09024.223;36567 B09024.207"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07736 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-229329) 33554432, degreeTerms% "07736 1;07739 -\
    1;20043 -1;20287 -1;20481 -1;20701 -1;23693 -1;23841 -1;23961 -1;24022 -1;29720 -1;29835 -1;30\
    003 -1;30095 -1;33523 -1;33679 -1;34032 -1;34214 -1;29722 -1;29836 -1;30004 -1;30096 -1;33524 \
    -1;33680 -1;34033 -1;34215 -1;36146 -1;36180 -1;36258 -1;36299 -1;36392 -1;36430 -1;36495 -1;3\
    6567 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07739 B09024.175;20043 B09024.232;20287 B09024.180;20481 B09024.210;20701 B09024.181;23693 B09\
    024.225;23841 B09024.182;23961 B09024.211;24022 B09024.183;29720 B09024.233;29835 B09024.188;3\
    0003 B09024.214;30095 B09024.189;33523 B09024.227;33679 B09024.190;34032 B09024.215;34214 B090\
    24.191;29722 B09024.234;29836 B09024.196;30004 B09024.218;30096 B09024.197;33524 B09024.229;33\
    680 B09024.198;34033 B09024.219;34215 B09024.199;36146 B09024.235;36180 B09024.204;36258 B0902\
    4.222;36299 B09024.205;36392 B09024.231;36430 B09024.206;36495 B09024.223;36567 B09024.207"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07736 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1168895) 33554432, degreeTerms% "07736 1;07\
    738 -1;24768 -1;24992 -1;25367 -1;25485 -1;27786 -1;27973 -1;29209 -1;29498 -1;29720 -1;29\
    835 -1;30003 -1;30095 -1;33523 -1;33679 -1;34032 -1;34214 -1;33099 -1;35057 -1;35255 -1;35\
    357 -1;35760 -1;35789 -1;36003 -1;36050 -1;36146 -1;36180 -1;36258 -1;36299 -1;36392 -1;36\
    430 -1;36495 -1;36567 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07738 B09024.175;24768 B09024.237;24992 B09024.184;25367 B09024.212;25485 B09024.185;27786 B09\
    024.226;27973 B09024.186;29209 B09024.213;29498 B09024.187;29720 B09024.233;29835 B09024.188;3\
    0003 B09024.214;30095 B09024.189;33523 B09024.227;33679 B09024.190;34032 B09024.215;34214 B090\
    24.191;33099 B09024.238;35057 B09024.200;35255 B09024.220;35357 B09024.201;35760 B09024.230;35\
    789 B09024.202;36003 B09024.221;36050 B09024.203;36146 B09024.235;36180 B09024.204;36258 B0902\
    4.222;36299 B09024.205;36392 B09024.231;36430 B09024.206;36495 B09024.223;36567 B09024.207"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07736 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-122929) 2097152, degreeTerms% "07736 1;0773\
    7 -1;24770 -1;24993 -1;25369 -1;25486 -1;27787 -1;27974 -1;29210 -1;29499 -1;29722 -1;2983\
    6 -1;30004 -1;30096 -1;33524 -1;33680 -1;34033 -1;34215 -1;33099 -1;35057 -1;35255 -1;3535\
    7 -1;35760 -1;35789 -1;36003 -1;36050 -1;36146 -1;36180 -1;36258 -1;36299 -1;36392 -1;3643\
    0 -1;36495 -1;36567 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07737 B09024.175;24770 B09024.244;24993 B09024.192;25369 B09024.216;25486 B09024.193;27787 B09\
    024.228;27974 B09024.194;29210 B09024.217;29499 B09024.195;29722 B09024.234;29836 B09024.196;3\
    0004 B09024.218;30096 B09024.197;33524 B09024.229;33680 B09024.198;34033 B09024.219;34215 B090\
    24.199;33099 B09024.238;35057 B09024.200;35255 B09024.220;35357 B09024.201;35760 B09024.230;35\
    789 B09024.202;36003 B09024.221;36050 B09024.203;36146 B09024.235;36180 B09024.204;36258 B0902\
    4.222;36299 B09024.205;36392 B09024.231;36430 B09024.206;36495 B09024.223;36567 B09024.207"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07743 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (5739) 2097152, degreeTerms% "07743 1;07748 -1;17\
    172 -1;17573 -1;19956 -1;20558 -1;20288 -1;20702 -1;23842 -1;24024 -1;24994 -2;25487 -2;27972 \
    -2;29501 -2;29839 -2;30099 -2;33684 -2;34219 -2;35059 -1;35359 -1;35790 -1;36051 -1;36181 -1;3\
    6300 -1;36431 -1;36568 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07748 B09024.175;17172 B09024.176;17573 B09024.177;19956 B09024.178;20558 B09024.179;20288 B09\
    024.180;20702 B09024.181;23842 B09024.182;24024 B09024.183;24994 B09024.184;25487 B09024.185;2\
    7972 B09024.186;29501 B09024.187;29839 B09024.188;30099 B09024.189;33684 B09024.190;34219 B090\
    24.191;24994 B09024.192;25487 B09024.193;27972 B09024.194;29501 B09024.195;29839 B09024.196;30\
    099 B09024.197;33684 B09024.198;34219 B09024.199;35059 B09024.200;35359 B09024.201;35790 B0902\
    4.202;36051 B09024.203;36181 B09024.204;36300 B09024.205;36431 B09024.206;36568 B09024.207"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07743 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-656259) 33554432, degreeTerms% "07743 1;07747 -\
    1;17344 -1;17573 -1;20421 -1;20558 -1;20493 -1;20702 -1;23963 -1;24024 -1;25370 -2;25487 -2;29\
    212 -2;29501 -2;30007 -2;30099 -2;34037 -2;34219 -2;35257 -1;35359 -1;36004 -1;36051 -1;36259 \
    -1;36300 -1;36496 -1;36568 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07747 B09024.175;17344 B09024.208;17573 B09024.177;20421 B09024.209;20558 B09024.179;20493 B09\
    024.210;20702 B09024.181;23963 B09024.211;24024 B09024.183;25370 B09024.212;25487 B09024.185;2\
    9212 B09024.213;29501 B09024.187;30007 B09024.214;30099 B09024.189;34037 B09024.215;34219 B090\
    24.191;25370 B09024.216;25487 B09024.193;29212 B09024.217;29501 B09024.195;30007 B09024.218;30\
    099 B09024.197;34037 B09024.219;34219 B09024.199;35257 B09024.220;35359 B09024.201;36004 B0902\
    4.221;36051 B09024.203;36259 B09024.222;36300 B09024.205;36496 B09024.223;36568 B09024.207"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07743 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-142711) 67108864, degreeTerms% "07743 1;07746 -\
    1;18988 -1;19956 -1;20421 -1;20558 -1;23694 -1;23842 -1;23963 -1;24024 -1;27785 -2;27972 -2;29\
    212 -2;29501 -2;33528 -2;33684 -2;34037 -2;34219 -2;35758 -1;35790 -1;36004 -1;36051 -1;36393 \
    -1;36431 -1;36496 -1;36568 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07746 B09024.175;18988 B09024.224;19956 B09024.178;20421 B09024.209;20558 B09024.179;23694 B09\
    024.225;23842 B09024.182;23963 B09024.211;24024 B09024.183;27785 B09024.245;27972 B09024.186;2\
    9212 B09024.213;29501 B09024.187;33528 B09024.227;33684 B09024.190;34037 B09024.215;34219 B090\
    24.191;27785 B09024.246;27972 B09024.194;29212 B09024.217;29501 B09024.195;33528 B09024.229;33\
    684 B09024.198;34037 B09024.219;34219 B09024.199;35758 B09024.230;35790 B09024.202;36004 B0902\
    4.221;36051 B09024.203;36393 B09024.231;36431 B09024.206;36496 B09024.223;36568 B09024.207"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07743 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (818159) 67108864, degreeTerms% "07743 1;07745 -\
    1;20044 -1;20288 -1;20493 -1;20702 -1;23694 -1;23842 -1;23963 -1;24024 -1;29724 -2;29839 -2;30\
    007 -2;30099 -2;33528 -2;33684 -2;34037 -2;34219 -2;36147 -1;36181 -1;36259 -1;36300 -1;36393 \
    -1;36431 -1;36496 -1;36568 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07745 B09024.175;20044 B09024.232;20288 B09024.180;20493 B09024.210;20702 B09024.181;23694 B09\
    024.225;23842 B09024.182;23963 B09024.211;24024 B09024.183;29724 B09024.233;29839 B09024.188;3\
    0007 B09024.214;30099 B09024.189;33528 B09024.227;33684 B09024.190;34037 B09024.215;34219 B090\
    24.191;29724 B09024.234;29839 B09024.196;30007 B09024.218;30099 B09024.197;33528 B09024.229;33\
    684 B09024.198;34037 B09024.219;34219 B09024.199;36147 B09024.235;36181 B09024.204;36259 B0902\
    4.222;36300 B09024.205;36393 B09024.231;36431 B09024.206;36496 B09024.223;36568 B09024.207"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07743 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-85621) 33554432, degreeTerms% "07743 1;07744 -\
    1;24772 -1;24994 -1;25370 -1;25487 -1;27785 -1;27972 -1;29212 -1;29501 -1;29724 -1;29839 -1;30\
    007 -1;30099 -1;33528 -1;33684 -1;34037 -1;34219 -1;33110 -1;35059 -1;35257 -1;35359 -1;35758 \
    -1;35790 -1;36004 -1;36051 -1;36147 -1;36181 -1;36259 -1;36300 -1;36393 -1;36431 -1;36496 -1;3\
    6568 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07744 B09024.236;24772 B09024.237;24994 B09024.184;25370 B09024.212;25487 B09024.185;27785 B09\
    024.245;27972 B09024.186;29212 B09024.213;29501 B09024.187;29724 B09024.233;29839 B09024.188;3\
    0007 B09024.214;30099 B09024.189;33528 B09024.227;33684 B09024.190;34037 B09024.215;34219 B090\
    24.191;33110 B09024.238;35059 B09024.200;35257 B09024.220;35359 B09024.201;35758 B09024.230;35\
    790 B09024.202;36004 B09024.221;36051 B09024.203;36147 B09024.235;36181 B09024.204;36259 B0902\
    4.222;36300 B09024.205;36393 B09024.231;36431 B09024.206;36496 B09024.223;36568 B09024.207"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-85621) 33554432, degreeTerms% "07743 1;07744 -\
    1;24772 -1;24994 -1;25370 -1;25487 -1;27785 -1;27972 -1;29212 -1;29501 -1;29724 -1;29839 -1;30\
    007 -1;30099 -1;33528 -1;33684 -1;34037 -1;34219 -1;33110 -1;35059 -1;35257 -1;35359 -1;35758 \
    -1;35790 -1;36004 -1;36051 -1;36147 -1;36181 -1;36259 -1;36300 -1;36393 -1;36431 -1;36496 -1;3\
    6568 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07749 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-2215653) 67108864, degreeTerms% "07749 1;0\
    7754 -1;17173 -1;17574 -1;19965 -1;20567 -1;20275 -1;20690 -1;23844 -1;24026 -1;24996 -2;2\
    5499 -2;28003 -2;29524 -2;29820 -2;30079 -2;33685 -2;34220 -2;35060 -1;35360 -1;35791 -1;3\
    6052 -1;36182 -1;36301 -1;36432 -1;36569 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07754 B09024.175;17173 B09024.176;17574 B09024.177;19965 B09024.178;20567 B09024.179;20275 B09\
    024.180;20690 B09024.181;23844 B09024.182;24026 B09024.183;24996 B09024.247;25499 B09024.185;2\
    8003 B09024.186;29524 B09024.187;29820 B09024.239;30079 B09024.189;33685 B09024.190;34220 B090\
    24.191;24996 B09024.248;25499 B09024.193;28003 B09024.194;29524 B09024.195;29820 B09024.240;30\
    079 B09024.197;33685 B09024.198;34220 B09024.199;35060 B09024.200;35360 B09024.201;35791 B0902\
    4.202;36052 B09024.203;36182 B09024.204;36301 B09024.205;36432 B09024.206;36569 B09024.207"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07749 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (1083665) 33554432, degreeTerms% "07749 1;07753 \
    -1;17345 -1;17574 -1;20422 -1;20567 -1;20486 -1;20690 -1;23965 -1;24026 -1;25380 -2;25499 -2;2\
    9224 -2;29524 -2;29988 -2;30079 -2;34038 -2;34220 -2;35258 -1;35360 -1;36005 -1;36052 -1;3625\
    1 -1;36301 -1;36497 -1;36569 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07753 B09024.175;17345 B09024.208;17574 B09024.177;20422 B09024.209;20567 B09024.179;20486 B09\
    024.210;20690 B09024.181;23965 B09024.211;24026 B09024.183;25380 B09024.212;25499 B09024.185;2\
    9224 B09024.213;29524 B09024.187;29988 B09024.214;30079 B09024.189;34038 B09024.215;34220 B090\
    24.191;25380 B09024.216;25499 B09024.193;29224 B09024.217;29524 B09024.195;29988 B09024.218;30\
    079 B09024.197;34038 B09024.219;34220 B09024.199;35258 B09024.220;35360 B09024.201;36005 B0902\
    4.221;36052 B09024.203;36251 B09024.241;36301 B09024.205;36497 B09024.223;36569 B09024.207"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07749 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-353485) 67108864, degreeTerms% "07749 1;07752 \
    -1;19013 -1;19965 -1;20422 -1;20567 -1;23697 -1;23844 -1;23965 -1;24026 -1;27804 -2;28003 -2;2\
    9224 -2;29524 -2;33529 -2;33685 -2;34038 -2;34220 -2;35761 -1;35791 -1;36005 -1;36052 -1;3639\
    4 -1;36432 -1;36497 -1;36569 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07752 B09024.175;19013 B09024.224;19965 B09024.178;20422 B09024.209;20567 B09024.179;23697 B09\
    024.225;23844 B09024.182;23965 B09024.211;24026 B09024.183;27804 B09024.226;28003 B09024.186;2\
    9224 B09024.213;29524 B09024.187;33529 B09024.227;33685 B09024.190;34038 B09024.215;34220 B090\
    24.191;27804 B09024.228;28003 B09024.194;29224 B09024.217;29524 B09024.195;33529 B09024.229;33\
    685 B09024.198;34038 B09024.219;34220 B09024.199;35761 B09024.242;35791 B09024.202;36005 B0902\
    4.221;36052 B09024.203;36394 B09024.231;36432 B09024.206;36497 B09024.223;36569 B09024.207"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09200
end
end
