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
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008


public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskMoves.Rows09600
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size6Mask00956
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P027
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P061


public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P028
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P062

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section

/- ENReplay.Batches.Degree.B0152 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows09728


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02642 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-65713) 8388608, degreeTerms% "02642 1;02648 -1;\
    06371 -1;10370 -1;07758 -1;11092 -1;09714 -1;13528 -1;10538 -1;13903 -1;12550 -1;14662 -1;1288\
    8 -1;14789 -1;12967 -1;14863 -1;13730 -1;15077 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02648 B09600.97;06371 B09600.122;07758 B09600.116;09714 B09600.123;10538 B09600.117;12550 B096\
    00.124;12888 B09600.120;12967 B09600.125;13730 B09600.121;10370 B09600.102;11092 B09600.103;13\
    528 B09600.104;13903 B09600.105;14662 B09600.110;14789 B09600.111;14863 B09600.112;15077 B0960\
    0.113"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02642 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (4321) 2097152, degreeTerms% "02642 1;02652 -1;05\
    653 -1;10000 -1;07656 -1;13071 -1;09714 -1;13528 -1;10538 -1;13903 -1;07837 -1;11220 -1;10636 \
    -1;13994 -1;12967 -1;14863 -1;13730 -1;15077 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02652 B09600.97;05653 B09600.126;07656 B09600.115;09714 B09600.123;10538 B09600.117;07837 B096\
    00.127;10636 B09600.119;12967 B09600.125;13730 B09600.121;10000 B09600.100;13071 B09600.101;13\
    528 B09600.104;13903 B09600.105;11220 B09600.108;13994 B09600.109;14863 B09600.112;15077 B0960\
    0.113"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02642 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-38731) 67108864, degreeTerms% "02642 1;0264\
    5 -1;06252 -1;10298 -1;09626 -1;13501 -1;12550 -1;14662 -1;12888 -1;14789 -1;07837 -1;1122\
    0 -1;10636 -1;13994 -1;12967 -1;14863 -1;13730 -1;15077 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02645 B09600.97;06252 B09600.128;09626 B09600.118;07837 B09600.127;10636 B09600.119;12550 B096\
    00.124;12888 B09600.120;12967 B09600.125;13730 B09600.121;10298 B09600.106;13501 B09600.107;11\
    220 B09600.108;13994 B09600.109;14662 B09600.110;14789 B09600.111;14863 B09600.112;15077 B0960\
    0.113"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08253 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-54767) 4194304, degreeTerms% "08253 1;0825\
    9 -1;17683 -1;19058 -1;19106 -1;20827 -1;19068 -1;26032 -1;26179 -1;30328 -1;19110 -1;2616\
    5 -1;26289 -1;30524 -1;20836 -1;30338 -1;30547 -1;36833 -1;32059 -1;32213 -1;32616 -1;3316\
    4 -1;32248 -1;37022 -1;37070 -1;37181 -1;32604 -1;37075 -1;37238 -1;37370 -1;33210 -1;3718\
    8 -1;37377 -1;37481 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08259 B09600.129;17683 B09600.130;19058 B09600.131;19106 B09600.132;20827 B09600.133;19068 B09\
    600.134;26032 B09600.135;26179 B09600.136;30328 B09600.137;19110 B09600.138;26165 B09600.139;2\
    6289 B09600.140;30524 B09600.141;20836 B09600.142;30338 B09600.143;30547 B09600.144;36833 B096\
    00.145;32059 B09600.146;32213 B09600.147;32616 B09600.148;33164 B09600.149;32248 B09600.150;37\
    022 B09600.151;37070 B09600.152;37181 B09600.153;32604 B09600.154;37075 B09600.155;37238 B0960\
    0.156;37370 B09600.157;33210 B09600.158;37188 B09600.159;37377 B09600.160;37481 B09600.161"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08253 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-160981) 67108864, degreeTerms% "08253 1;08258 -\
    1;18085 -1;19058 -1;20035 -1;20827 -1;24655 -1;26032 -1;28138 -1;30328 -1;25741 -1;26165 -1;30\
    420 -1;30524 -1;28172 -1;30338 -1;36787 -1;36833 -1;27613 -1;32213 -1;29702 -1;33164 -1;34911 \
    -1;37022 -1;37099 -1;37181 -1;37047 -1;37075 -1;37292 -1;37370 -1;37123 -1;37188 -1;37426 -1;3\
    7481 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08258 B09600.129;18085 B09600.162;19058 B09600.131;20035 B09600.163;20827 B09600.133;24655 B09\
    600.164;26032 B09600.135;28138 B09600.165;30328 B09600.137;25741 B09600.166;26165 B09600.139;3\
    0420 B09600.167;30524 B09600.141;28172 B09600.168;30338 B09600.143;36787 B09600.169;36833 B096\
    00.145;27613 B09600.170;32213 B09600.147;29702 B09600.171;33164 B09600.149;34911 B09600.172;37\
    022 B09600.151;37099 B09600.173;37181 B09600.153;37047 B09600.207;37075 B09600.155;37292 B0960\
    0.175;37370 B09600.157;37123 B09600.176;37188 B09600.159;37426 B09600.177;37481 B09600.161"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08253 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-4749801) 67108864, degreeTerms% "08253 1;08\
    257 -1;18456 -1;19106 -1;20035 -1;20827 -1;25754 -1;26179 -1;28138 -1;30328 -1;25844 -1;26\
    289 -1;30420 -1;30524 -1;30430 -1;30547 -1;36787 -1;36833 -1;28459 -1;32616 -1;29702 -1;33\
    164 -1;37039 -1;37070 -1;37099 -1;37181 -1;37213 -1;37238 -1;37292 -1;37370 -1;37299 -1;37\
    377 -1;37426 -1;37481 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08257 B09600.129;18456 B09600.178;19106 B09600.132;20035 B09600.163;20827 B09600.133;25754 B09\
    600.179;26179 B09600.136;28138 B09600.165;30328 B09600.137;25844 B09600.180;26289 B09600.140;3\
    0420 B09600.167;30524 B09600.141;30430 B09600.181;30547 B09600.144;36787 B09600.169;36833 B096\
    00.145;28459 B09600.182;32616 B09600.148;29702 B09600.171;33164 B09600.149;37039 B09600.183;37\
    070 B09600.152;37099 B09600.173;37181 B09600.153;37213 B09600.184;37238 B09600.156;37292 B0960\
    0.175;37370 B09600.157;37299 B09600.185;37377 B09600.160;37426 B09600.177;37481 B09600.161"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08253 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1379135) 33554432, degreeTerms% "08253 1;08\
    256 -1;18111 -1;19068 -1;24655 -1;26032 -1;25754 -1;26179 -1;28138 -1;30328 -1;20055 -1;20\
    836 -1;28172 -1;30338 -1;30430 -1;30547 -1;36787 -1;36833 -1;27630 -1;32248 -1;34911 -1;37\
    022 -1;37039 -1;37070 -1;37099 -1;37181 -1;29742 -1;33210 -1;37123 -1;37188 -1;37299 -1;37\
    377 -1;37426 -1;37481 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08256 B09600.129;18111 B09600.186;19068 B09600.134;24655 B09600.164;26032 B09600.135;25754 B09\
    600.179;26179 B09600.136;28138 B09600.165;30328 B09600.137;20055 B09600.187;20836 B09600.142;2\
    8172 B09600.168;30338 B09600.143;30430 B09600.181;30547 B09600.144;36787 B09600.169;36833 B096\
    00.145;27630 B09600.188;32248 B09600.150;34911 B09600.172;37022 B09600.151;37039 B09600.183;37\
    070 B09600.152;37099 B09600.173;37181 B09600.153;29742 B09600.189;33210 B09600.158;37123 B0960\
    0.176;37188 B09600.159;37299 B09600.185;37377 B09600.160;37426 B09600.177;37481 B09600.161"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08253 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-4103339) 67108864, degreeTerms% "08253 1;08\
    255 -1;18435 -1;19110 -1;25741 -1;26165 -1;25844 -1;26289 -1;30420 -1;30524 -1;20055 -1;20\
    836 -1;28172 -1;30338 -1;30430 -1;30547 -1;36787 -1;36833 -1;28441 -1;32604 -1;37047 -1;37\
    075 -1;37213 -1;37238 -1;37292 -1;37370 -1;29742 -1;33210 -1;37123 -1;37188 -1;37299 -1;37\
    377 -1;37426 -1;37481 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08255 B09600.129;18435 B09600.190;19110 B09600.138;25741 B09600.166;26165 B09600.139;25844 B09\
    600.180;26289 B09600.140;30420 B09600.167;30524 B09600.141;20055 B09600.187;20836 B09600.142;2\
    8172 B09600.168;30338 B09600.143;30430 B09600.181;30547 B09600.144;36787 B09600.169;36833 B096\
    00.145;28441 B09600.191;32604 B09600.154;37047 B09600.207;37075 B09600.155;37213 B09600.184;37\
    238 B09600.156;37292 B09600.175;37370 B09600.157;29742 B09600.189;33210 B09600.158;37123 B0960\
    0.176;37188 B09600.159;37299 B09600.185;37377 B09600.160;37426 B09600.177;37481 B09600.161"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08253 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1661891) 67108864, degreeTerms% "08253 1;08\
    254 -1;25974 -1;32059 -1;27613 -1;32213 -1;28459 -1;32616 -1;29702 -1;33164 -1;27630 -1;32\
    248 -1;34911 -1;37022 -1;37039 -1;37070 -1;37099 -1;37181 -1;28441 -1;32604 -1;37047 -1;37\
    075 -1;37213 -1;37238 -1;37292 -1;37370 -1;29742 -1;33210 -1;37123 -1;37188 -1;37299 -1;37\
    377 -1;37426 -1;37481 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08254 B09600.129;25974 B09600.192;32059 B09600.146;27613 B09600.170;32213 B09600.147;28459 B09\
    600.182;32616 B09600.148;29702 B09600.171;33164 B09600.149;27630 B09600.188;32248 B09600.150;3\
    4911 B09600.172;37022 B09600.151;37039 B09600.183;37070 B09600.152;37099 B09600.173;37181 B096\
    00.153;28441 B09600.191;32604 B09600.154;37047 B09600.207;37075 B09600.155;37213 B09600.184;37\
    238 B09600.156;37292 B09600.175;37370 B09600.157;29742 B09600.189;33210 B09600.158;37123 B0960\
    0.176;37188 B09600.159;37299 B09600.185;37377 B09600.160;37426 B09600.177;37481 B09600.161"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02676 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-107415) 16777216, degreeTerms% "02676 1;02677 -\
    1;08266 -1;09846 -1;10291 -1;11099 -1;09923 -1;13078 -1;13487 -1;13909 -1;10397 -1;13587 -1;14\
    673 -1;14807 -1;11193 -1;13960 -1;14853 -1;15089 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02677 B09600.97;08266 B09600.208;09923 B09600.99;09846 B09600.100;13078 B09600.209;10397 B0960\
    0.193;11193 B09600.103;13587 B09600.104;13960 B09600.105;10291 B09600.203;13487 B09600.107;110\
    99 B09600.108;13909 B09600.109;14673 B09600.210;14853 B09600.111;14807 B09600.196;15089 B09600\
    .113"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02676 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-801047) 67108864, degreeTerms% "02676 1;02686 \
    -1;05597 -1;09846 -1;07764 -1;11099 -1;07667 -1;13078 -1;10587 -1;13909 -1;09694 -1;13587 -1;1\
    2936 -1;14807 -1;10559 -1;13960 -1;13742 -1;15089 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02686 B09600.97;05597 B09600.126;07667 B09600.115;09694 B09600.198;10559 B09600.117;07764 B096\
    00.127;10587 B09600.119;12936 B09600.125;13742 B09600.121;09846 B09600.100;13078 B09600.209;13\
    587 B09600.104;13960 B09600.105;11099 B09600.108;13909 B09600.109;14807 B09600.196;15089 B0960\
    0.113"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02676 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (293781) 33554432, degreeTerms% "02676 1;02679 -\
    1;06238 -1;10291 -1;07764 -1;11099 -1;09661 -1;13487 -1;10587 -1;13909 -1;12560 -1;14673 -1;12\
    936 -1;14807 -1;12902 -1;14853 -1;13742 -1;15089 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02679 B09600.97;06238 B09600.128;09661 B09600.118;07764 B09600.127;10587 B09600.119;12560 B096\
    00.124;12902 B09600.120;12936 B09600.125;13742 B09600.121;10291 B09600.203;13487 B09600.107;11\
    099 B09600.108;13909 B09600.109;14673 B09600.210;14853 B09600.111;14807 B09600.196;15089 B0960\
    0.113"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02676 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-173597) 67108864, degreeTerms% "02676 1;02691 \
    -1;05569 -1;09923 -1;07667 -1;13078 -1;09661 -1;13487 -1;10587 -1;13909 -1;07818 -1;11193 -1;1\
    0559 -1;13960 -1;12902 -1;14853 -1;13742 -1;15089 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02691 B09600.97;05569 B09600.114;07667 B09600.115;07818 B09600.116;10559 B09600.117;09661 B096\
    00.118;10587 B09600.119;12902 B09600.120;13742 B09600.121;09923 B09600.99;13078 B09600.209;111\
    93 B09600.103;13960 B09600.105;13487 B09600.107;13909 B09600.109;14853 B09600.111;15089 B09600\
    .113"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02676 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-4411459) 67108864, degreeTerms% "02676 1;0\
    2682 -1;06392 -1;10397 -1;09694 -1;13587 -1;12560 -1;14673 -1;12936 -1;14807 -1;07818 -1;1\
    1193 -1;10559 -1;13960 -1;12902 -1;14853 -1;13742 -1;15089 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02682 B09600.97;06392 B09600.122;07818 B09600.116;09694 B09600.198;10559 B09600.117;12560 B096\
    00.124;12902 B09600.120;12936 B09600.125;13742 B09600.121;10397 B09600.193;11193 B09600.103;13\
    587 B09600.104;13960 B09600.105;14673 B09600.210;14853 B09600.111;14807 B09600.196;15089 B0960\
    0.113"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08260 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-393827) 33554432, degreeTerms% "08260 1;08\
    266 -1;17684 -1;19060 -1;19102 -1;20828 -1;19066 -1;26034 -1;26174 -1;30329 -1;19114 -1;26\
    170 -1;26287 -1;30528 -1;20835 -1;30337 -1;30543 -1;36834 -1;32060 -1;32214 -1;32599 -1;33\
    166 -1;32242 -1;37023 -1;37067 -1;37182 -1;32630 -1;37078 -1;37237 -1;37371 -1;33197 -1;37\
    187 -1;37376 -1;37482 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08266 B09600.129;17684 B09600.130;19060 B09600.131;19102 B09600.132;20828 B09600.133;19066 B09\
    600.134;26034 B09600.135;26174 B09600.136;30329 B09600.137;19114 B09600.138;26170 B09600.139;2\
    6287 B09600.140;30528 B09600.141;20835 B09600.142;30337 B09600.143;30543 B09600.144;36834 B096\
    00.145;32060 B09600.146;32214 B09600.147;32599 B09600.148;33166 B09600.149;32242 B09600.150;37\
    023 B09600.151;37067 B09600.152;37182 B09600.153;32630 B09600.154;37078 B09600.155;37237 B0960\
    0.156;37371 B09600.157;33197 B09600.158;37187 B09600.159;37376 B09600.160;37482 B09600.161"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08260 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-4807905) 67108864, degreeTerms% "08260 1;0\
    8265 -1;18089 -1;19060 -1;20036 -1;20828 -1;24658 -1;26034 -1;28139 -1;30329 -1;25746 -1;2\
    6170 -1;30423 -1;30528 -1;28166 -1;30337 -1;36788 -1;36834 -1;27614 -1;32214 -1;29704 -1;3\
    3166 -1;34913 -1;37023 -1;37101 -1;37182 -1;37050 -1;37078 -1;37293 -1;37371 -1;37119 -1;3\
    7187 -1;37427 -1;37482 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08265 B09600.129;18089 B09600.162;19060 B09600.131;20036 B09600.163;20828 B09600.133;24658 B09\
    600.164;26034 B09600.135;28139 B09600.165;30329 B09600.137;25746 B09600.166;26170 B09600.139;3\
    0423 B09600.167;30528 B09600.141;28166 B09600.168;30337 B09600.143;36788 B09600.169;36834 B096\
    00.145;27614 B09600.170;32214 B09600.147;29704 B09600.171;33166 B09600.149;34913 B09600.211;37\
    023 B09600.151;37101 B09600.173;37182 B09600.153;37050 B09600.174;37078 B09600.155;37293 B0960\
    0.175;37371 B09600.157;37119 B09600.200;37187 B09600.159;37427 B09600.177;37482 B09600.161"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09728
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09744


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08260 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-2901591) 67108864, degreeTerms% "08260 1;08\
    264 -1;18434 -1;19102 -1;20036 -1;20828 -1;25749 -1;26174 -1;28139 -1;30329 -1;25842 -1;26\
    287 -1;30423 -1;30528 -1;30427 -1;30543 -1;36788 -1;36834 -1;28436 -1;32599 -1;29704 -1;33\
    166 -1;37041 -1;37067 -1;37101 -1;37182 -1;37212 -1;37237 -1;37293 -1;37371 -1;37298 -1;37\
    376 -1;37427 -1;37482 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08264 B09600.129;18434 B09600.178;19102 B09600.132;20036 B09600.163;20828 B09600.133;25749 B09\
    600.179;26174 B09600.136;28139 B09600.165;30329 B09600.137;25842 B09600.180;26287 B09600.140;3\
    0423 B09600.167;30528 B09600.141;30427 B09600.181;30543 B09600.144;36788 B09600.169;36834 B096\
    00.145;28436 B09600.182;32599 B09600.148;29704 B09600.171;33166 B09600.149;37041 B09600.183;37\
    067 B09600.152;37101 B09600.173;37182 B09600.153;37212 B09600.184;37237 B09600.156;37293 B0960\
    0.175;37371 B09600.157;37298 B09600.185;37376 B09600.160;37427 B09600.177;37482 B09600.161"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08260 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1089259) 33554432, degreeTerms% "08260 1;08\
    263 -1;18100 -1;19066 -1;24658 -1;26034 -1;25749 -1;26174 -1;28139 -1;30329 -1;20051 -1;20\
    835 -1;28166 -1;30337 -1;30427 -1;30543 -1;36788 -1;36834 -1;27625 -1;32242 -1;34913 -1;37\
    023 -1;37041 -1;37067 -1;37101 -1;37182 -1;29731 -1;33197 -1;37119 -1;37187 -1;37298 -1;37\
    376 -1;37427 -1;37482 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08263 B09600.129;18100 B09600.186;19066 B09600.134;24658 B09600.164;26034 B09600.135;25749 B09\
    600.179;26174 B09600.136;28139 B09600.165;30329 B09600.137;20051 B09600.187;20835 B09600.142;2\
    8166 B09600.168;30337 B09600.143;30427 B09600.181;30543 B09600.144;36788 B09600.169;36834 B096\
    00.145;27625 B09600.202;32242 B09600.150;34913 B09600.211;37023 B09600.151;37041 B09600.183;37\
    067 B09600.152;37101 B09600.173;37182 B09600.153;29731 B09600.189;33197 B09600.158;37119 B0960\
    0.200;37187 B09600.159;37298 B09600.185;37376 B09600.160;37427 B09600.177;37482 B09600.161"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08260 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (263617) 16777216, degreeTerms% "08260 1;0826\
    2 -1;18460 -1;19114 -1;25746 -1;26170 -1;25842 -1;26287 -1;30423 -1;30528 -1;20051 -1;2083\
    5 -1;28166 -1;30337 -1;30427 -1;30543 -1;36788 -1;36834 -1;28471 -1;32630 -1;37050 -1;3707\
    8 -1;37212 -1;37237 -1;37293 -1;37371 -1;29731 -1;33197 -1;37119 -1;37187 -1;37298 -1;3737\
    6 -1;37427 -1;37482 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08262 B09600.129;18460 B09600.190;19114 B09600.138;25746 B09600.166;26170 B09600.139;25842 B09\
    600.180;26287 B09600.140;30423 B09600.167;30528 B09600.141;20051 B09600.187;20835 B09600.142;2\
    8166 B09600.168;30337 B09600.143;30427 B09600.181;30543 B09600.144;36788 B09600.169;36834 B096\
    00.145;28471 B09600.191;32630 B09600.154;37050 B09600.174;37078 B09600.155;37212 B09600.184;37\
    237 B09600.156;37293 B09600.175;37371 B09600.157;29731 B09600.189;33197 B09600.158;37119 B0960\
    0.200;37187 B09600.159;37298 B09600.185;37376 B09600.160;37427 B09600.177;37482 B09600.161"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08260 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-8591051) 67108864, degreeTerms% "08260 1;08\
    261 -1;25976 -1;32060 -1;27614 -1;32214 -1;28436 -1;32599 -1;29704 -1;33166 -1;27625 -1;32\
    242 -1;34913 -1;37023 -1;37041 -1;37067 -1;37101 -1;37182 -1;28471 -1;32630 -1;37050 -1;37\
    078 -1;37212 -1;37237 -1;37293 -1;37371 -1;29731 -1;33197 -1;37119 -1;37187 -1;37298 -1;37\
    376 -1;37427 -1;37482 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08261 B09600.129;25976 B09600.212;32060 B09600.146;27614 B09600.170;32214 B09600.147;28436 B09\
    600.182;32599 B09600.148;29704 B09600.171;33166 B09600.149;27625 B09600.202;32242 B09600.150;3\
    4913 B09600.211;37023 B09600.151;37041 B09600.183;37067 B09600.152;37101 B09600.173;37182 B096\
    00.153;28471 B09600.191;32630 B09600.154;37050 B09600.174;37078 B09600.155;37212 B09600.184;37\
    237 B09600.156;37293 B09600.175;37371 B09600.157;29731 B09600.189;33197 B09600.158;37119 B0960\
    0.200;37187 B09600.159;37298 B09600.185;37376 B09600.160;37427 B09600.177;37482 B09600.161"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02752 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-3238797) 67108864, degreeTerms% "02752 1;02753 \
    -1;08273 -1;09853 -1;10324 -1;11105 -1;10007 -1;13085 -1;13540 -1;13916 -1;10331 -1;13581 -1;1\
    4669 -1;14814 -1;11240 -1;14020 -1;14877 -1;15115 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02753 B09600.97;08273 B09600.98;09853 B09600.99;10007 B09600.100;13085 B09600.101;10324 B09600\
    .193;11105 B09600.103;13540 B09600.104;13916 B09600.105;10331 B09600.106;13581 B09600.107;1124\
    0 B09600.108;14020 B09600.109;14669 B09600.213;14814 B09600.111;14877 B09600.112;15115 B09600.\
    113"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02752 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-3423373) 67108864, degreeTerms% "02752 1;02767 \
    -1;05611 -1;09853 -1;07771 -1;11105 -1;07702 -1;13085 -1;10615 -1;13916 -1;09680 -1;13581 -1;1\
    2948 -1;14814 -1;10699 -1;14020 -1;13796 -1;15115 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02767 B09600.97;05611 B09600.114;07702 B09600.115;07771 B09600.116;10615 B09600.117;09680 B096\
    00.118;10699 B09600.119;12948 B09600.120;13796 B09600.121;09853 B09600.99;13085 B09600.101;111\
    05 B09600.103;13916 B09600.105;13581 B09600.107;14020 B09600.109;14814 B09600.111;15115 B09600\
    .113"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02752 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (2919611) 67108864, degreeTerms% "02752 1;02758 -\
    1;06280 -1;10324 -1;07771 -1;11105 -1;09727 -1;13540 -1;10615 -1;13916 -1;12540 -1;14669 -1;12\
    948 -1;14814 -1;12992 -1;14877 -1;13796 -1;15115 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02758 B09600.97;06280 B09600.122;07771 B09600.116;09727 B09600.198;10615 B09600.117;12540 B096\
    00.214;12948 B09600.120;12992 B09600.125;13796 B09600.121;10324 B09600.193;11105 B09600.103;13\
    540 B09600.104;13916 B09600.105;14669 B09600.213;14814 B09600.111;14877 B09600.112;15115 B0960\
    0.113"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02752 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1759719) 33554432, degreeTerms% "02752 1;02762 \
    -1;05674 -1;10007 -1;07702 -1;13085 -1;09727 -1;13540 -1;10615 -1;13916 -1;07857 -1;11240 -1;1\
    0699 -1;14020 -1;12992 -1;14877 -1;13796 -1;15115 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02762 B09600.97;05674 B09600.126;07702 B09600.115;09727 B09600.198;10615 B09600.117;07857 B096\
    00.127;10699 B09600.119;12992 B09600.125;13796 B09600.121;10007 B09600.100;13085 B09600.101;13\
    540 B09600.104;13916 B09600.105;11240 B09600.108;14020 B09600.109;14877 B09600.112;15115 B0960\
    0.113"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02752 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-5677513) 67108864, degreeTerms% "02752 1;02755 \
    -1;06294 -1;10331 -1;09680 -1;13581 -1;12540 -1;14669 -1;12948 -1;14814 -1;07857 -1;11240 -1;1\
    0699 -1;14020 -1;12992 -1;14877 -1;13796 -1;15115 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02755 B09600.97;06294 B09600.128;09680 B09600.118;07857 B09600.127;10699 B09600.119;12540 B096\
    00.214;12948 B09600.120;12992 B09600.125;13796 B09600.121;10331 B09600.106;13581 B09600.107;11\
    240 B09600.108;14020 B09600.109;14669 B09600.213;14814 B09600.111;14877 B09600.112;15115 B0960\
    0.113"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08267 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (42237) 8388608, degreeTerms% "08267 1;08273 \
    -1;17685 -1;19061 -1;19103 -1;20829 -1;19069 -1;26036 -1;26175 -1;30330 -1;19111 -1;26166 \
    -1;26286 -1;30527 -1;20838 -1;30340 -1;30546 -1;36835 -1;32061 -1;32215 -1;32607 -1;33167 \
    -1;32253 -1;37024 -1;37068 -1;37183 -1;32612 -1;37076 -1;37236 -1;37372 -1;33215 -1;37189 \
    -1;37378 -1;37483 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08273 B09600.129;17685 B09600.130;19061 B09600.131;19103 B09600.132;20829 B09600.133;19069 B09\
    600.134;26036 B09600.135;26175 B09600.136;30330 B09600.137;19111 B09600.138;26166 B09600.139;2\
    6286 B09600.140;30527 B09600.141;20838 B09600.142;30340 B09600.143;30546 B09600.144;36835 B096\
    00.145;32061 B09600.146;32215 B09600.147;32607 B09600.148;33167 B09600.149;32253 B09600.150;37\
    024 B09600.151;37068 B09600.152;37183 B09600.153;32612 B09600.154;37076 B09600.155;37236 B0960\
    0.156;37372 B09600.157;33215 B09600.158;37189 B09600.159;37378 B09600.160;37483 B09600.161"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08267 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-68103) 8388608, degreeTerms% "08267 1;0827\
    2 -1;18090 -1;19061 -1;20037 -1;20829 -1;24661 -1;26036 -1;28141 -1;30330 -1;25742 -1;2616\
    6 -1;30422 -1;30527 -1;28181 -1;30340 -1;36789 -1;36835 -1;27615 -1;32215 -1;29705 -1;3316\
    7 -1;34922 -1;37024 -1;37102 -1;37183 -1;37048 -1;37076 -1;37294 -1;37372 -1;37124 -1;3718\
    9 -1;37428 -1;37483 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08272 B09600.129;18090 B09600.162;19061 B09600.131;20037 B09600.163;20829 B09600.133;24661 B09\
    600.164;26036 B09600.135;28141 B09600.165;30330 B09600.137;25742 B09600.166;26166 B09600.139;3\
    0422 B09600.167;30527 B09600.141;28181 B09600.168;30340 B09600.143;36789 B09600.169;36835 B096\
    00.145;27615 B09600.170;32215 B09600.147;29705 B09600.171;33167 B09600.149;34922 B09600.172;37\
    024 B09600.151;37102 B09600.173;37183 B09600.153;37048 B09600.174;37076 B09600.155;37294 B0960\
    0.175;37372 B09600.157;37124 B09600.176;37189 B09600.159;37428 B09600.177;37483 B09600.161"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08267 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-30877) 2097152, degreeTerms% "08267 1;0827\
    1 -1;18441 -1;19103 -1;20037 -1;20829 -1;25750 -1;26175 -1;28141 -1;30330 -1;25841 -1;2628\
    6 -1;30422 -1;30527 -1;30429 -1;30546 -1;36789 -1;36835 -1;28451 -1;32607 -1;29705 -1;3316\
    7 -1;37042 -1;37068 -1;37102 -1;37183 -1;37211 -1;37236 -1;37294 -1;37372 -1;37300 -1;3737\
    8 -1;37428 -1;37483 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08271 B09600.129;18441 B09600.178;19103 B09600.132;20037 B09600.163;20829 B09600.133;25750 B09\
    600.179;26175 B09600.136;28141 B09600.165;30330 B09600.137;25841 B09600.180;26286 B09600.140;3\
    0422 B09600.167;30527 B09600.141;30429 B09600.181;30546 B09600.144;36789 B09600.169;36835 B096\
    00.145;28451 B09600.182;32607 B09600.148;29705 B09600.171;33167 B09600.149;37042 B09600.183;37\
    068 B09600.152;37102 B09600.173;37183 B09600.153;37211 B09600.184;37236 B09600.156;37294 B0960\
    0.175;37372 B09600.157;37300 B09600.185;37378 B09600.160;37428 B09600.177;37483 B09600.161"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08267 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-2101511) 67108864, degreeTerms% "08267 1;0\
    8270 -1;18112 -1;19069 -1;24661 -1;26036 -1;25750 -1;26175 -1;28141 -1;30330 -1;20059 -1;2\
    0838 -1;28181 -1;30340 -1;30429 -1;30546 -1;36789 -1;36835 -1;27633 -1;32253 -1;34922 -1;3\
    7024 -1;37042 -1;37068 -1;37102 -1;37183 -1;29746 -1;33215 -1;37124 -1;37189 -1;37300 -1;3\
    7378 -1;37428 -1;37483 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08270 B09600.129;18112 B09600.186;19069 B09600.134;24661 B09600.164;26036 B09600.135;25750 B09\
    600.179;26175 B09600.136;28141 B09600.165;30330 B09600.137;20059 B09600.187;20838 B09600.142;2\
    8181 B09600.168;30340 B09600.143;30429 B09600.181;30546 B09600.144;36789 B09600.169;36835 B096\
    00.145;27633 B09600.188;32253 B09600.150;34922 B09600.172;37024 B09600.151;37042 B09600.183;37\
    068 B09600.152;37102 B09600.173;37183 B09600.153;29746 B09600.189;33215 B09600.158;37124 B0960\
    0.176;37189 B09600.159;37300 B09600.185;37378 B09600.160;37428 B09600.177;37483 B09600.161"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08267 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-807015) 16777216, degreeTerms% "08267 1;08\
    269 -1;18442 -1;19111 -1;25742 -1;26166 -1;25841 -1;26286 -1;30422 -1;30527 -1;20059 -1;20\
    838 -1;28181 -1;30340 -1;30429 -1;30546 -1;36789 -1;36835 -1;28456 -1;32612 -1;37048 -1;37\
    076 -1;37211 -1;37236 -1;37294 -1;37372 -1;29746 -1;33215 -1;37124 -1;37189 -1;37300 -1;37\
    378 -1;37428 -1;37483 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08269 B09600.129;18442 B09600.190;19111 B09600.138;25742 B09600.166;26166 B09600.139;25841 B09\
    600.180;26286 B09600.140;30422 B09600.167;30527 B09600.141;20059 B09600.187;20838 B09600.142;2\
    8181 B09600.168;30340 B09600.143;30429 B09600.181;30546 B09600.144;36789 B09600.169;36835 B096\
    00.145;28456 B09600.191;32612 B09600.154;37048 B09600.174;37076 B09600.155;37211 B09600.184;37\
    236 B09600.156;37294 B09600.175;37372 B09600.157;29746 B09600.189;33215 B09600.158;37124 B0960\
    0.176;37189 B09600.159;37300 B09600.185;37378 B09600.160;37428 B09600.177;37483 B09600.161"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08267 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1131127) 33554432, degreeTerms% "08267 1;0\
    8268 -1;25980 -1;32061 -1;27615 -1;32215 -1;28451 -1;32607 -1;29705 -1;33167 -1;27633 -1;3\
    2253 -1;34922 -1;37024 -1;37042 -1;37068 -1;37102 -1;37183 -1;28456 -1;32612 -1;37048 -1;3\
    7076 -1;37211 -1;37236 -1;37294 -1;37372 -1;29746 -1;33215 -1;37124 -1;37189 -1;37300 -1;3\
    7378 -1;37428 -1;37483 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08268 B09600.129;25980 B09600.192;32061 B09600.146;27615 B09600.170;32215 B09600.147;28451 B09\
    600.182;32607 B09600.148;29705 B09600.171;33167 B09600.149;27633 B09600.188;32253 B09600.150;3\
    4922 B09600.172;37024 B09600.151;37042 B09600.183;37068 B09600.152;37102 B09600.173;37183 B096\
    00.153;28456 B09600.191;32612 B09600.154;37048 B09600.174;37076 B09600.155;37211 B09600.184;37\
    236 B09600.156;37294 B09600.175;37372 B09600.157;29746 B09600.189;33215 B09600.158;37124 B0960\
    0.176;37189 B09600.159;37300 B09600.185;37378 B09600.160;37428 B09600.177;37483 B09600.161"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08274 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-881473) 33554432, degreeTerms% "08274 1;08278 \
    -1;17686 -1;19077 -2;19122 -2;20839 -2;26043 -1;26188 -2;30342 -2;26298 -1;30549 -2;36836 -1;3\
    2078 -1;32259 -2;32636 -2;33221 -2;37025 -1;37079 -2;37190 -2;37240 -1;37379 -2;37484 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08278 B09600.199;17686 B09600.130;19077 B09600.131;19122 B09600.132;20839 B09600.133;19077 B09\
    600.134;26043 B09600.135;26188 B09600.136;30342 B09600.137;19122 B09600.138;26188 B09600.139;2\
    6298 B09600.140;30549 B09600.141;20839 B09600.142;30342 B09600.143;30549 B09600.144;36836 B096\
    00.145;32078 B09600.146;32259 B09600.147;32636 B09600.148;33221 B09600.149;32259 B09600.150;37\
    025 B09600.151;37079 B09600.152;37190 B09600.153;32636 B09600.154;37079 B09600.155;37240 B0960\
    0.156;37379 B09600.157;33221 B09600.158;37190 B09600.159;37379 B09600.160;37484 B09600.161"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09744
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09760


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08274 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-9129) 67108864, degreeTerms% "08274 1;0827\
    7 -1;18113 -1;19077 -1;20063 -1;20839 -1;24672 -1;26043 -1;28187 -2;30342 -2;25755 -1;2618\
    8 -1;30432 -1;30549 -1;36790 -1;36836 -1;27626 -1;32259 -1;29748 -1;33221 -1;34923 -1;3702\
    5 -1;37125 -2;37190 -2;37051 -1;37079 -1;37301 -1;37379 -1;37429 -1;37484 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08277 B09600.199;18113 B09600.162;19077 B09600.131;20063 B09600.163;20839 B09600.133;24672 B09\
    600.164;26043 B09600.135;28187 B09600.165;30342 B09600.137;25755 B09600.166;26188 B09600.139;3\
    0432 B09600.167;30549 B09600.141;28187 B09600.168;30342 B09600.143;36790 B09600.169;36836 B096\
    00.145;27626 B09600.215;32259 B09600.147;29748 B09600.171;33221 B09600.149;34923 B09600.172;37\
    025 B09600.151;37125 B09600.216;37190 B09600.153;37051 B09600.174;37079 B09600.155;37301 B0960\
    0.175;37379 B09600.157;37125 B09600.176;37190 B09600.159;37429 B09600.177;37484 B09600.161"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08274 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-71215) 2097152, degreeTerms% "08274 1;0827\
    6 -1;18461 -1;19122 -1;20063 -1;20839 -1;25755 -1;26188 -1;28187 -1;30342 -1;25847 -1;2629\
    8 -1;30432 -2;30549 -2;36790 -1;36836 -1;28472 -1;32636 -1;29748 -1;33221 -1;37051 -1;3707\
    9 -1;37125 -1;37190 -1;37215 -1;37240 -1;37301 -2;37379 -2;37429 -1;37484 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08276 B09600.199;18461 B09600.178;19122 B09600.132;20063 B09600.163;20839 B09600.133;25755 B09\
    600.179;26188 B09600.136;28187 B09600.165;30342 B09600.137;25847 B09600.180;26298 B09600.140;3\
    0432 B09600.167;30549 B09600.141;30432 B09600.181;30549 B09600.144;36790 B09600.169;36836 B096\
    00.145;28472 B09600.182;32636 B09600.148;29748 B09600.171;33221 B09600.149;37051 B09600.201;37\
    079 B09600.152;37125 B09600.216;37190 B09600.153;37215 B09600.184;37240 B09600.156;37301 B0960\
    0.175;37379 B09600.157;37301 B09600.185;37379 B09600.160;37429 B09600.177;37484 B09600.161"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08274 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-9129) 67108864, degreeTerms% "08274 1;0827\
    7 -1;18113 -1;19077 -1;24672 -1;26043 -1;25755 -1;26188 -1;28187 -2;30342 -2;20063 -1;2083\
    9 -1;30432 -1;30549 -1;36790 -1;36836 -1;27626 -1;32259 -1;34923 -1;37025 -1;37051 -1;3707\
    9 -1;37125 -2;37190 -2;29748 -1;33221 -1;37301 -1;37379 -1;37429 -1;37484 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08277 B09600.199;18113 B09600.162;19077 B09600.131;20063 B09600.163;20839 B09600.133;24672 B09\
    600.164;26043 B09600.135;28187 B09600.165;30342 B09600.137;25755 B09600.166;26188 B09600.139;3\
    0432 B09600.167;30549 B09600.141;28187 B09600.168;30342 B09600.143;36790 B09600.169;36836 B096\
    00.145;27626 B09600.215;32259 B09600.147;29748 B09600.171;33221 B09600.149;34923 B09600.172;37\
    025 B09600.151;37125 B09600.216;37190 B09600.153;37051 B09600.174;37079 B09600.155;37301 B0960\
    0.175;37379 B09600.157;37125 B09600.176;37190 B09600.159;37429 B09600.177;37484 B09600.161"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08274 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-71215) 2097152, degreeTerms% "08274 1;0827\
    6 -1;18461 -1;19122 -1;25755 -1;26188 -1;25847 -1;26298 -1;30432 -2;30549 -2;20063 -1;2083\
    9 -1;28187 -1;30342 -1;36790 -1;36836 -1;28472 -1;32636 -1;37051 -1;37079 -1;37215 -1;3724\
    0 -1;37301 -2;37379 -2;29748 -1;33221 -1;37125 -1;37190 -1;37429 -1;37484 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08276 B09600.199;18461 B09600.178;19122 B09600.132;20063 B09600.163;20839 B09600.133;25755 B09\
    600.179;26188 B09600.136;28187 B09600.165;30342 B09600.137;25847 B09600.180;26298 B09600.140;3\
    0432 B09600.167;30549 B09600.141;30432 B09600.181;30549 B09600.144;36790 B09600.169;36836 B096\
    00.145;28472 B09600.182;32636 B09600.148;29748 B09600.171;33221 B09600.149;37051 B09600.201;37\
    079 B09600.152;37125 B09600.216;37190 B09600.153;37215 B09600.184;37240 B09600.156;37301 B0960\
    0.175;37379 B09600.157;37301 B09600.185;37379 B09600.160;37429 B09600.177;37484 B09600.161"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08274 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-135525) 2097152, degreeTerms% "08274 1;0827\
    5 -1;25958 -1;32078 -1;27626 -2;32259 -2;28472 -2;32636 -2;29748 -2;33221 -2;34923 -1;3702\
    5 -1;37051 -2;37079 -2;37125 -2;37190 -2;37215 -1;37240 -1;37301 -2;37379 -2;37429 -1;3748\
    4 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08275 B09600.199;25958 B09600.192;32078 B09600.146;27626 B09600.215;32259 B09600.147;28472 B09\
    600.182;32636 B09600.148;29748 B09600.171;33221 B09600.149;27626 B09600.202;32259 B09600.150;3\
    4923 B09600.172;37025 B09600.151;37051 B09600.201;37079 B09600.152;37125 B09600.216;37190 B096\
    00.153;28472 B09600.191;32636 B09600.154;37051 B09600.174;37079 B09600.155;37215 B09600.184;37\
    240 B09600.156;37301 B09600.175;37379 B09600.157;29748 B09600.189;33221 B09600.158;37125 B0960\
    0.176;37190 B09600.159;37301 B09600.185;37379 B09600.160;37429 B09600.177;37484 B09600.161"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08279 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-116135) 16777216, degreeTerms% "08279 1;08283 -\
    1;17688 -1;19078 -2;19126 -2;20840 -2;26044 -1;26192 -2;30343 -2;26302 -1;30552 -2;36839 -1;32\
    068 -1;32234 -2;32624 -2;33188 -2;37027 -1;37083 -2;37191 -2;37244 -1;37380 -2;37485 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08283 B09600.199;17688 B09600.130;19078 B09600.131;19126 B09600.132;20840 B09600.133;19078 B09\
    600.134;26044 B09600.135;26192 B09600.136;30343 B09600.137;19126 B09600.138;26192 B09600.139;2\
    6302 B09600.140;30552 B09600.141;20840 B09600.142;30343 B09600.143;30552 B09600.144;36839 B096\
    00.145;32068 B09600.146;32234 B09600.147;32624 B09600.148;33188 B09600.149;32234 B09600.150;37\
    027 B09600.151;37083 B09600.152;37191 B09600.153;32624 B09600.154;37083 B09600.155;37244 B0960\
    0.156;37380 B09600.157;33188 B09600.158;37191 B09600.159;37380 B09600.160;37485 B09600.161"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08279 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-541595) 33554432, degreeTerms% "08279 1;08282 -\
    1;18095 -1;19078 -1;20045 -1;20840 -1;24652 -1;26044 -1;28152 -2;30343 -2;25759 -1;26192 -1;30\
    434 -1;30552 -1;36793 -1;36839 -1;27614 -1;32234 -1;29723 -1;33188 -1;34908 -1;37027 -1;37114 \
    -2;37191 -2;37050 -1;37083 -1;37302 -1;37380 -1;37430 -1;37485 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08282 B09600.199;18095 B09600.162;19078 B09600.131;20045 B09600.163;20840 B09600.133;24652 B09\
    600.164;26044 B09600.135;28152 B09600.165;30343 B09600.137;25759 B09600.166;26192 B09600.139;3\
    0434 B09600.167;30552 B09600.141;28152 B09600.168;30343 B09600.143;36793 B09600.169;36839 B096\
    00.145;27614 B09600.215;32234 B09600.147;29723 B09600.171;33188 B09600.149;34908 B09600.172;37\
    027 B09600.151;37114 B09600.173;37191 B09600.153;37050 B09600.206;37083 B09600.155;37302 B0960\
    0.175;37380 B09600.157;37114 B09600.200;37191 B09600.159;37430 B09600.177;37485 B09600.161"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08279 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-864223) 67108864, degreeTerms% "08279 1;08281 -\
    1;18462 -1;19126 -1;20045 -1;20840 -1;25759 -1;26192 -1;28152 -1;30343 -1;25851 -1;26302 -1;30\
    434 -2;30552 -2;36793 -1;36839 -1;28465 -1;32624 -1;29723 -1;33188 -1;37050 -1;37083 -1;37114 \
    -1;37191 -1;37219 -1;37244 -1;37302 -2;37380 -2;37430 -1;37485 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08281 B09600.199;18462 B09600.178;19126 B09600.132;20045 B09600.163;20840 B09600.133;25759 B09\
    600.179;26192 B09600.136;28152 B09600.165;30343 B09600.137;25851 B09600.180;26302 B09600.140;3\
    0434 B09600.167;30552 B09600.141;30434 B09600.181;30552 B09600.144;36793 B09600.169;36839 B096\
    00.145;28465 B09600.182;32624 B09600.148;29723 B09600.171;33188 B09600.149;37050 B09600.183;37\
    083 B09600.152;37114 B09600.173;37191 B09600.153;37219 B09600.184;37244 B09600.156;37302 B0960\
    0.175;37380 B09600.157;37302 B09600.185;37380 B09600.160;37430 B09600.177;37485 B09600.161"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08279 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-541595) 33554432, degreeTerms% "08279 1;08282 -\
    1;18095 -1;19078 -1;24652 -1;26044 -1;25759 -1;26192 -1;28152 -2;30343 -2;20045 -1;20840 -1;30\
    434 -1;30552 -1;36793 -1;36839 -1;27614 -1;32234 -1;34908 -1;37027 -1;37050 -1;37083 -1;37114 \
    -2;37191 -2;29723 -1;33188 -1;37302 -1;37380 -1;37430 -1;37485 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08282 B09600.199;18095 B09600.162;19078 B09600.131;20045 B09600.163;20840 B09600.133;24652 B09\
    600.164;26044 B09600.135;28152 B09600.165;30343 B09600.137;25759 B09600.166;26192 B09600.139;3\
    0434 B09600.167;30552 B09600.141;28152 B09600.168;30343 B09600.143;36793 B09600.169;36839 B096\
    00.145;27614 B09600.215;32234 B09600.147;29723 B09600.171;33188 B09600.149;34908 B09600.172;37\
    027 B09600.151;37114 B09600.173;37191 B09600.153;37050 B09600.206;37083 B09600.155;37302 B0960\
    0.175;37380 B09600.157;37114 B09600.200;37191 B09600.159;37430 B09600.177;37485 B09600.161"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08279 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-864223) 67108864, degreeTerms% "08279 1;08281 -\
    1;18462 -1;19126 -1;25759 -1;26192 -1;25851 -1;26302 -1;30434 -2;30552 -2;20045 -1;20840 -1;28\
    152 -1;30343 -1;36793 -1;36839 -1;28465 -1;32624 -1;37050 -1;37083 -1;37219 -1;37244 -1;37302 \
    -2;37380 -2;29723 -1;33188 -1;37114 -1;37191 -1;37430 -1;37485 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08281 B09600.199;18462 B09600.178;19126 B09600.132;20045 B09600.163;20840 B09600.133;25759 B09\
    600.179;26192 B09600.136;28152 B09600.165;30343 B09600.137;25851 B09600.180;26302 B09600.140;3\
    0434 B09600.167;30552 B09600.141;30434 B09600.181;30552 B09600.144;36793 B09600.169;36839 B096\
    00.145;28465 B09600.182;32624 B09600.148;29723 B09600.171;33188 B09600.149;37050 B09600.183;37\
    083 B09600.152;37114 B09600.173;37191 B09600.153;37219 B09600.184;37244 B09600.156;37302 B0960\
    0.175;37380 B09600.157;37302 B09600.185;37380 B09600.160;37430 B09600.177;37485 B09600.161"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08279 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-168965) 33554432, degreeTerms% "08279 1;08280 \
    -1;25960 -1;32068 -1;27614 -2;32234 -2;28465 -2;32624 -2;29723 -2;33188 -2;34908 -1;37027 -1;3\
    7050 -2;37083 -2;37114 -2;37191 -2;37219 -1;37244 -1;37302 -2;37380 -2;37430 -1;37485 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08280 B09600.199;25960 B09600.192;32068 B09600.146;27614 B09600.215;32234 B09600.147;28465 B09\
    600.182;32624 B09600.148;29723 B09600.171;33188 B09600.149;27614 B09600.202;32234 B09600.150;3\
    4908 B09600.172;37027 B09600.151;37050 B09600.183;37083 B09600.152;37114 B09600.173;37191 B096\
    00.153;28465 B09600.191;32624 B09600.154;37050 B09600.206;37083 B09600.155;37219 B09600.184;37\
    244 B09600.156;37302 B09600.175;37380 B09600.157;29723 B09600.189;33188 B09600.158;37114 B0960\
    0.200;37191 B09600.159;37302 B09600.185;37380 B09600.160;37430 B09600.177;37485 B09600.161"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08284 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-3016127) 67108864, degreeTerms% "08284 1;0\
    8290 -1;17689 -1;19079 -1;19127 -1;20841 -1;19081 -1;26045 -1;26194 -1;30344 -1;19123 -1;2\
    6189 -1;26300 -1;30551 -1;20842 -1;30345 -1;30555 -1;36840 -1;32073 -1;32241 -1;32629 -1;3\
    3196 -1;32247 -1;37028 -1;37084 -1;37192 -1;32603 -1;37081 -1;37243 -1;37381 -1;33209 -1;3\
    7193 -1;37382 -1;37486 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08290 B09600.129;17689 B09600.130;19079 B09600.131;19127 B09600.132;20841 B09600.133;19081 B09\
    600.134;26045 B09600.135;26194 B09600.136;30344 B09600.137;19123 B09600.138;26189 B09600.139;2\
    6300 B09600.217;30551 B09600.141;20842 B09600.142;30345 B09600.143;30555 B09600.144;36840 B096\
    00.145;32073 B09600.146;32241 B09600.147;32629 B09600.148;33196 B09600.149;32247 B09600.150;37\
    028 B09600.151;37084 B09600.152;37192 B09600.153;32603 B09600.154;37081 B09600.155;37243 B0960\
    0.218;37381 B09600.157;33209 B09600.158;37193 B09600.159;37382 B09600.160;37486 B09600.161"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08284 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-5274461) 67108864, degreeTerms% "08284 1;0\
    8289 -1;18101 -1;19079 -1;20052 -1;20841 -1;24666 -1;26045 -1;28167 -1;30344 -1;25756 -1;2\
    6189 -1;30433 -1;30551 -1;28173 -1;30345 -1;36794 -1;36840 -1;27621 -1;32241 -1;29730 -1;3\
    3196 -1;34914 -1;37028 -1;37120 -1;37192 -1;37048 -1;37081 -1;37303 -1;37381 -1;37124 -1;3\
    7193 -1;37431 -1;37486 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08289 B09600.129;18101 B09600.162;19079 B09600.131;20052 B09600.163;20841 B09600.133;24666 B09\
    600.164;26045 B09600.135;28167 B09600.165;30344 B09600.137;25756 B09600.166;26189 B09600.139;3\
    0433 B09600.167;30551 B09600.141;28173 B09600.168;30345 B09600.143;36794 B09600.169;36840 B096\
    00.145;27621 B09600.215;32241 B09600.147;29730 B09600.171;33196 B09600.149;34914 B09600.172;37\
    028 B09600.151;37120 B09600.173;37192 B09600.153;37048 B09600.207;37081 B09600.155;37303 B0960\
    0.175;37381 B09600.157;37124 B09600.200;37193 B09600.159;37431 B09600.177;37486 B09600.161"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08284 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1925485) 67108864, degreeTerms% "08284 1;0\
    8288 -1;18463 -1;19127 -1;20052 -1;20841 -1;25761 -1;26194 -1;28167 -1;30344 -1;25849 -1;2\
    6300 -1;30433 -1;30551 -1;30436 -1;30555 -1;36794 -1;36840 -1;28469 -1;32629 -1;29730 -1;3\
    3196 -1;37054 -1;37084 -1;37120 -1;37192 -1;37218 -1;37243 -1;37303 -1;37381 -1;37304 -1;3\
    7382 -1;37431 -1;37486 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08288 B09600.129;18463 B09600.178;19127 B09600.132;20052 B09600.163;20841 B09600.133;25761 B09\
    600.179;26194 B09600.136;28167 B09600.165;30344 B09600.137;25849 B09600.219;26300 B09600.217;3\
    0433 B09600.167;30551 B09600.141;30436 B09600.181;30555 B09600.144;36794 B09600.169;36840 B096\
    00.145;28469 B09600.182;32629 B09600.148;29730 B09600.171;33196 B09600.149;37054 B09600.183;37\
    084 B09600.152;37120 B09600.173;37192 B09600.153;37218 B09600.220;37243 B09600.218;37303 B0960\
    0.175;37381 B09600.157;37304 B09600.185;37382 B09600.160;37431 B09600.177;37486 B09600.161"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08284 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-11528049) 67108864, degreeTerms% "08284 1;\
    08287 -1;18114 -1;19081 -1;24666 -1;26045 -1;25761 -1;26194 -1;28167 -1;30344 -1;20056 -1;\
    20842 -1;28173 -1;30345 -1;30436 -1;30555 -1;36794 -1;36840 -1;27628 -1;32247 -1;34914 -1;\
    37028 -1;37054 -1;37084 -1;37120 -1;37192 -1;29741 -1;33209 -1;37124 -1;37193 -1;37304 -1;\
    37382 -1;37431 -1;37486 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08287 B09600.129;18114 B09600.186;19081 B09600.134;24666 B09600.164;26045 B09600.135;25761 B09\
    600.179;26194 B09600.136;28167 B09600.165;30344 B09600.137;20056 B09600.187;20842 B09600.142;2\
    8173 B09600.168;30345 B09600.143;30436 B09600.181;30555 B09600.144;36794 B09600.169;36840 B096\
    00.145;27628 B09600.188;32247 B09600.150;34914 B09600.172;37028 B09600.151;37054 B09600.183;37\
    084 B09600.152;37120 B09600.173;37192 B09600.153;29741 B09600.189;33209 B09600.158;37124 B0960\
    0.200;37193 B09600.159;37304 B09600.185;37382 B09600.160;37431 B09600.177;37486 B09600.161"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08284 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-182641) 2097152, degreeTerms% "08284 1;08286 -\
    1;18436 -1;19123 -1;25756 -1;26189 -1;25849 -1;26300 -1;30433 -1;30551 -1;20056 -1;20842 -1;28\
    173 -1;30345 -1;30436 -1;30555 -1;36794 -1;36840 -1;28439 -1;32603 -1;37048 -1;37081 -1;37218 \
    -1;37243 -1;37303 -1;37381 -1;29741 -1;33209 -1;37124 -1;37193 -1;37304 -1;37382 -1;37431 -1;3\
    7486 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08286 B09600.129;18436 B09600.190;19123 B09600.138;25756 B09600.166;26189 B09600.139;25849 B09\
    600.219;26300 B09600.217;30433 B09600.167;30551 B09600.141;20056 B09600.187;20842 B09600.142;2\
    8173 B09600.168;30345 B09600.143;30436 B09600.181;30555 B09600.144;36794 B09600.169;36840 B096\
    00.145;28439 B09600.191;32603 B09600.154;37048 B09600.207;37081 B09600.155;37218 B09600.220;37\
    243 B09600.218;37303 B09600.175;37381 B09600.157;29741 B09600.189;33209 B09600.158;37124 B0960\
    0.200;37193 B09600.159;37304 B09600.185;37382 B09600.160;37431 B09600.177;37486 B09600.161"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09760
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09776


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08284 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-12063955) 67108864, degreeTerms% "08284 1;0\
    8285 -1;25961 -1;32073 -1;27621 -1;32241 -1;28469 -1;32629 -1;29730 -1;33196 -1;27628 -1;3\
    2247 -1;34914 -1;37028 -1;37054 -1;37084 -1;37120 -1;37192 -1;28439 -1;32603 -1;37048 -1;3\
    7081 -1;37218 -1;37243 -1;37303 -1;37381 -1;29741 -1;33209 -1;37124 -1;37193 -1;37304 -1;3\
    7382 -1;37431 -1;37486 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08285 B09600.129;25961 B09600.192;32073 B09600.146;27621 B09600.215;32241 B09600.147;28469 B09\
    600.182;32629 B09600.148;29730 B09600.171;33196 B09600.149;27628 B09600.188;32247 B09600.150;3\
    4914 B09600.172;37028 B09600.151;37054 B09600.183;37084 B09600.152;37120 B09600.173;37192 B096\
    00.153;28439 B09600.191;32603 B09600.154;37048 B09600.207;37081 B09600.155;37218 B09600.220;37\
    243 B09600.218;37303 B09600.175;37381 B09600.157;29741 B09600.189;33209 B09600.158;37124 B0960\
    0.200;37193 B09600.159;37304 B09600.185;37382 B09600.160;37431 B09600.177;37486 B09600.161"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08291 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-6857789) 67108864, degreeTerms% "08291 1;08295 \
    -1;17690 -1;19082 -2;19124 -2;20843 -2;26047 -1;26190 -2;30346 -2;26299 -1;30554 -2;36841 -1;3\
    2076 -1;32252 -2;32611 -2;33214 -2;37029 -1;37082 -2;37194 -2;37242 -1;37383 -2;37487 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08295 B09600.199;17690 B09600.130;19082 B09600.131;19124 B09600.132;20843 B09600.133;19082 B09\
    600.134;26047 B09600.135;26190 B09600.136;30346 B09600.137;19124 B09600.138;26190 B09600.139;2\
    6299 B09600.140;30554 B09600.141;20843 B09600.142;30346 B09600.143;30554 B09600.144;36841 B096\
    00.145;32076 B09600.146;32252 B09600.147;32611 B09600.148;33214 B09600.149;32252 B09600.150;37\
    029 B09600.151;37082 B09600.152;37194 B09600.153;32611 B09600.154;37082 B09600.155;37242 B0960\
    0.156;37383 B09600.157;33214 B09600.158;37194 B09600.159;37383 B09600.160;37487 B09600.161"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08291 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2601523) 33554432, degreeTerms% "08291 1;08294 \
    -1;18115 -1;19082 -1;20060 -1;20843 -1;24673 -1;26047 -1;28182 -2;30346 -2;25757 -1;26190 -1;3\
    0435 -1;30554 -1;36795 -1;36841 -1;27629 -1;32252 -1;29745 -1;33214 -1;34925 -1;37029 -1;3712\
    6 -2;37194 -2;37053 -1;37082 -1;37305 -1;37383 -1;37432 -1;37487 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08294 B09600.199;18115 B09600.162;19082 B09600.131;20060 B09600.163;20843 B09600.133;24673 B09\
    600.164;26047 B09600.135;28182 B09600.165;30346 B09600.137;25757 B09600.166;26190 B09600.139;3\
    0435 B09600.167;30554 B09600.141;28182 B09600.168;30346 B09600.143;36795 B09600.169;36841 B096\
    00.145;27629 B09600.215;32252 B09600.147;29745 B09600.171;33214 B09600.149;34925 B09600.172;37\
    029 B09600.151;37126 B09600.216;37194 B09600.153;37053 B09600.207;37082 B09600.155;37305 B0960\
    0.175;37383 B09600.157;37126 B09600.176;37194 B09600.159;37432 B09600.177;37487 B09600.161"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08291 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-7193813) 67108864, degreeTerms% "08291 1;08293 \
    -1;18443 -1;19124 -1;20060 -1;20843 -1;25757 -1;26190 -1;28182 -1;30346 -1;25848 -1;26299 -1;3\
    0435 -2;30554 -2;36795 -1;36841 -1;28454 -1;32611 -1;29745 -1;33214 -1;37053 -1;37082 -1;3712\
    6 -1;37194 -1;37217 -1;37242 -1;37305 -2;37383 -2;37432 -1;37487 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08293 B09600.199;18443 B09600.178;19124 B09600.132;20060 B09600.163;20843 B09600.133;25757 B09\
    600.179;26190 B09600.136;28182 B09600.165;30346 B09600.137;25848 B09600.180;26299 B09600.140;3\
    0435 B09600.167;30554 B09600.141;30435 B09600.181;30554 B09600.144;36795 B09600.169;36841 B096\
    00.145;28454 B09600.182;32611 B09600.148;29745 B09600.171;33214 B09600.149;37053 B09600.221;37\
    082 B09600.152;37126 B09600.216;37194 B09600.153;37217 B09600.184;37242 B09600.156;37305 B0960\
    0.175;37383 B09600.157;37305 B09600.185;37383 B09600.160;37432 B09600.177;37487 B09600.161"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08291 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-2601523) 33554432, degreeTerms% "08291 1;08294 \
    -1;18115 -1;19082 -1;24673 -1;26047 -1;25757 -1;26190 -1;28182 -2;30346 -2;20060 -1;20843 -1;3\
    0435 -1;30554 -1;36795 -1;36841 -1;27629 -1;32252 -1;34925 -1;37029 -1;37053 -1;37082 -1;3712\
    6 -2;37194 -2;29745 -1;33214 -1;37305 -1;37383 -1;37432 -1;37487 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08294 B09600.199;18115 B09600.162;19082 B09600.131;20060 B09600.163;20843 B09600.133;24673 B09\
    600.164;26047 B09600.135;28182 B09600.165;30346 B09600.137;25757 B09600.166;26190 B09600.139;3\
    0435 B09600.167;30554 B09600.141;28182 B09600.168;30346 B09600.143;36795 B09600.169;36841 B096\
    00.145;27629 B09600.215;32252 B09600.147;29745 B09600.171;33214 B09600.149;34925 B09600.172;37\
    029 B09600.151;37126 B09600.216;37194 B09600.153;37053 B09600.207;37082 B09600.155;37305 B0960\
    0.175;37383 B09600.157;37126 B09600.176;37194 B09600.159;37432 B09600.177;37487 B09600.161"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08291 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-7193813) 67108864, degreeTerms% "08291 1;08293 \
    -1;18443 -1;19124 -1;25757 -1;26190 -1;25848 -1;26299 -1;30435 -2;30554 -2;20060 -1;20843 -1;2\
    8182 -1;30346 -1;36795 -1;36841 -1;28454 -1;32611 -1;37053 -1;37082 -1;37217 -1;37242 -1;3730\
    5 -2;37383 -2;29745 -1;33214 -1;37126 -1;37194 -1;37432 -1;37487 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08293 B09600.199;18443 B09600.178;19124 B09600.132;20060 B09600.163;20843 B09600.133;25757 B09\
    600.179;26190 B09600.136;28182 B09600.165;30346 B09600.137;25848 B09600.180;26299 B09600.140;3\
    0435 B09600.167;30554 B09600.141;30435 B09600.181;30554 B09600.144;36795 B09600.169;36841 B096\
    00.145;28454 B09600.182;32611 B09600.148;29745 B09600.171;33214 B09600.149;37053 B09600.221;37\
    082 B09600.152;37126 B09600.216;37194 B09600.153;37217 B09600.184;37242 B09600.156;37305 B0960\
    0.175;37383 B09600.157;37305 B09600.185;37383 B09600.160;37432 B09600.177;37487 B09600.161"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08291 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-3393181) 67108864, degreeTerms% "08291 1;08292 \
    -1;25963 -1;32076 -1;27629 -2;32252 -2;28454 -2;32611 -2;29745 -2;33214 -2;34925 -1;37029 -1;3\
    7053 -2;37082 -2;37126 -2;37194 -2;37217 -1;37242 -1;37305 -2;37383 -2;37432 -1;37487 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08292 B09600.199;25963 B09600.192;32076 B09600.146;27629 B09600.215;32252 B09600.147;28454 B09\
    600.182;32611 B09600.148;29745 B09600.171;33214 B09600.149;27629 B09600.202;32252 B09600.150;3\
    4925 B09600.172;37029 B09600.151;37053 B09600.221;37082 B09600.152;37126 B09600.216;37194 B096\
    00.153;28454 B09600.191;32611 B09600.154;37053 B09600.207;37082 B09600.155;37217 B09600.184;37\
    242 B09600.156;37305 B09600.175;37383 B09600.157;29745 B09600.189;33214 B09600.158;37126 B0960\
    0.176;37194 B09600.159;37305 B09600.185;37383 B09600.160;37432 B09600.177;37487 B09600.161"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02553 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-556075) 67108864, degreeTerms% "02553 1;02554 -\
    1;08300 -1;09860 -2;10377 -2;11119 -2;13032 -1;13460 -2;13828 -2;14651 -1;14722 -2;15046 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02554 B09600.97;08300 B09600.98;09860 B09600.99;09860 B09600.100;13032 B09600.222;10377 B09600\
    .102;11119 B09600.103;13460 B09600.104;13828 B09600.105;10377 B09600.203;13460 B09600.194;1111\
    9 B09600.108;13828 B09600.109;14651 B09600.204;14722 B09600.111;14722 B09600.196;15046 B09600.\
    113"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02553 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-264703) 33554432, degreeTerms% "02553 1;02560 -\
    1;05492 -1;09860 -1;07713 -1;11119 -1;07628 -1;13032 -1;10412 -2;13828 -2;09613 -1;13460 -1;12\
    831 -1;14722 -1;13624 -1;15046 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02560 B09600.197;05492 B09600.114;07628 B09600.223;07713 B09600.116;10412 B09600.117;09613 B09\
    600.205;10412 B09600.119;12831 B09600.120;13624 B09600.121;09860 B09600.99;13032 B09600.222;11\
    119 B09600.103;13828 B09600.105;13460 B09600.194;13828 B09600.109;14722 B09600.111;15046 B0960\
    0.113"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02553 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (49893) 67108864, degreeTerms% "02553 1;02556 -1;\
    06336 -1;10377 -1;07713 -1;11119 -1;09613 -1;13460 -1;10412 -1;13828 -1;12517 -1;14651 -1;1283\
    1 -2;14722 -2;13624 -1;15046 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02556 B09600.197;06336 B09600.122;07713 B09600.116;09613 B09600.123;10412 B09600.117;12517 B09\
    600.124;12831 B09600.120;12831 B09600.125;13624 B09600.121;10377 B09600.102;11119 B09600.103;1\
    3460 B09600.104;13828 B09600.105;14651 B09600.204;14722 B09600.111;14722 B09600.196;15046 B096\
    00.113"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02553 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-264703) 33554432, degreeTerms% "02553 1;02560 \
    -1;05492 -1;09860 -1;07628 -1;13032 -1;09613 -1;13460 -1;10412 -2;13828 -2;07713 -1;11119 -1;1\
    2831 -1;14722 -1;13624 -1;15046 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02560 B09600.197;05492 B09600.114;07628 B09600.223;07713 B09600.116;10412 B09600.117;09613 B09\
    600.205;10412 B09600.119;12831 B09600.120;13624 B09600.121;09860 B09600.99;13032 B09600.222;11\
    119 B09600.103;13828 B09600.105;13460 B09600.194;13828 B09600.109;14722 B09600.111;15046 B0960\
    0.113"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02553 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (49893) 67108864, degreeTerms% "02553 1;0255\
    6 -1;06336 -1;10377 -1;09613 -1;13460 -1;12517 -1;14651 -1;12831 -2;14722 -2;07713 -1;1111\
    9 -1;10412 -1;13828 -1;13624 -1;15046 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02556 B09600.197;06336 B09600.122;07713 B09600.116;09613 B09600.123;10412 B09600.117;12517 B09\
    600.124;12831 B09600.120;12831 B09600.125;13624 B09600.121;10377 B09600.102;11119 B09600.103;1\
    3460 B09600.104;13828 B09600.105;14651 B09600.204;14722 B09600.111;14722 B09600.196;15046 B096\
    00.113"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08296 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-639651) 67108864, degreeTerms% "08296 1;08300 \
    -1;17691 -1;19083 -2;19140 -2;20844 -2;26048 -1;26210 -2;30348 -2;26315 -1;30570 -2;36856 -1;3\
    2065 -1;32229 -2;32621 -2;33182 -2;37030 -1;37085 -2;37195 -2;37245 -1;37384 -2;37488 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08300 B09600.199;17691 B09600.130;19083 B09600.131;19140 B09600.132;20844 B09600.133;19083 B09\
    600.134;26048 B09600.135;26210 B09600.136;30348 B09600.137;19140 B09600.138;26210 B09600.139;2\
    6315 B09600.140;30570 B09600.141;20844 B09600.142;30348 B09600.143;30570 B09600.144;36856 B096\
    00.145;32065 B09600.146;32229 B09600.147;32621 B09600.148;33182 B09600.149;32229 B09600.150;37\
    030 B09600.151;37085 B09600.224;37195 B09600.153;32621 B09600.154;37085 B09600.225;37245 B0960\
    0.226;37384 B09600.157;33182 B09600.158;37195 B09600.159;37384 B09600.160;37488 B09600.161"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08296 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-468649) 33554432, degreeTerms% "08296 1;08299 \
    -1;18091 -1;19083 -1;20040 -1;20844 -1;24648 -1;26048 -1;28145 -2;30348 -2;25777 -1;26210 -1;3\
    0445 -1;30570 -1;36810 -1;36856 -1;27610 -1;32229 -1;29718 -1;33182 -1;34905 -1;37030 -1;3710\
    7 -2;37195 -2;37043 -1;37085 -1;37306 -1;37384 -1;37433 -1;37488 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08299 B09600.199;18091 B09600.162;19083 B09600.131;20040 B09600.163;20844 B09600.133;24648 B09\
    600.164;26048 B09600.135;28145 B09600.165;30348 B09600.137;25777 B09600.166;26210 B09600.139;3\
    0445 B09600.167;30570 B09600.141;28145 B09600.168;30348 B09600.143;36810 B09600.169;36856 B096\
    00.145;27610 B09600.215;32229 B09600.147;29718 B09600.171;33182 B09600.149;34905 B09600.172;37\
    030 B09600.151;37107 B09600.173;37195 B09600.153;37043 B09600.206;37085 B09600.225;37306 B0960\
    0.175;37384 B09600.157;37107 B09600.200;37195 B09600.159;37433 B09600.177;37488 B09600.161"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08296 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (352525) 33554432, degreeTerms% "08296 1;08298 -\
    1;18464 -1;19140 -1;20040 -1;20844 -1;25777 -1;26210 -1;28145 -1;30348 -1;25864 -1;26315 -1;30\
    445 -2;30570 -2;36810 -1;36856 -1;28463 -1;32621 -1;29718 -1;33182 -1;37043 -1;37085 -1;37107 \
    -1;37195 -1;37220 -1;37245 -1;37306 -2;37384 -2;37433 -1;37488 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08298 B09600.199;18464 B09600.178;19140 B09600.132;20040 B09600.163;20844 B09600.133;25777 B09\
    600.179;26210 B09600.136;28145 B09600.165;30348 B09600.137;25864 B09600.180;26315 B09600.140;3\
    0445 B09600.167;30570 B09600.141;30445 B09600.181;30570 B09600.144;36810 B09600.169;36856 B096\
    00.145;28463 B09600.182;32621 B09600.148;29718 B09600.171;33182 B09600.149;37043 B09600.183;37\
    085 B09600.224;37107 B09600.173;37195 B09600.153;37220 B09600.227;37245 B09600.226;37306 B0960\
    0.175;37384 B09600.157;37306 B09600.185;37384 B09600.160;37433 B09600.177;37488 B09600.161"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08296 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-468649) 33554432, degreeTerms% "08296 1;08299 \
    -1;18091 -1;19083 -1;24648 -1;26048 -1;25777 -1;26210 -1;28145 -2;30348 -2;20040 -1;20844 -1;3\
    0445 -1;30570 -1;36810 -1;36856 -1;27610 -1;32229 -1;34905 -1;37030 -1;37043 -1;37085 -1;3710\
    7 -2;37195 -2;29718 -1;33182 -1;37306 -1;37384 -1;37433 -1;37488 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08299 B09600.199;18091 B09600.162;19083 B09600.131;20040 B09600.163;20844 B09600.133;24648 B09\
    600.164;26048 B09600.135;28145 B09600.165;30348 B09600.137;25777 B09600.166;26210 B09600.139;3\
    0445 B09600.167;30570 B09600.141;28145 B09600.168;30348 B09600.143;36810 B09600.169;36856 B096\
    00.145;27610 B09600.215;32229 B09600.147;29718 B09600.171;33182 B09600.149;34905 B09600.172;37\
    030 B09600.151;37107 B09600.173;37195 B09600.153;37043 B09600.206;37085 B09600.225;37306 B0960\
    0.175;37384 B09600.157;37107 B09600.200;37195 B09600.159;37433 B09600.177;37488 B09600.161"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09776
end
end

/- ENReplay.Batches.Degree.B0153 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows09792


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08296 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (352525) 33554432, degreeTerms% "08296 1;0829\
    8 -1;18464 -1;19140 -1;25777 -1;26210 -1;25864 -1;26315 -1;30445 -2;30570 -2;20040 -1;2084\
    4 -1;28145 -1;30348 -1;36810 -1;36856 -1;28463 -1;32621 -1;37043 -1;37085 -1;37220 -1;3724\
    5 -1;37306 -2;37384 -2;29718 -1;33182 -1;37107 -1;37195 -1;37433 -1;37488 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08298 B09792.0;18464 B09792.1;19140 B09792.2;20040 B09792.3;20844 B09792.4;25777 B09792.5;2621\
    0 B09792.6;28145 B09792.7;30348 B09792.8;25864 B09792.9;26315 B09792.10;30445 B09792.11;30570 \
    B09792.12;30445 B09792.13;30570 B09792.14;36810 B09792.15;36856 B09792.16;28463 B09792.17;3262\
    1 B09792.18;29718 B09792.19;33182 B09792.20;37043 B09792.21;37085 B09792.22;37107 B09792.23;37\
    195 B09792.24;37220 B09792.25;37245 B09792.26;37306 B09792.27;37384 B09792.28;37306 B09792.29;\
    37384 B09792.30;37433 B09792.31;37488 B09792.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08296 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-544851) 67108864, degreeTerms% "08296 1;08297 -\
    1;25969 -1;32065 -1;27610 -2;32229 -2;28463 -2;32621 -2;29718 -2;33182 -2;34905 -1;37030 -1;37\
    043 -2;37085 -2;37107 -2;37195 -2;37220 -1;37245 -1;37306 -2;37384 -2;37433 -1;37488 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08297 B09792.0;25969 B09792.33;32065 B09792.34;27610 B09792.35;32229 B09792.36;28463 B097\
      92.17;32621 B09792.18;29718 B09792.19;33182 B09792.20;27610 B09792.37;32229 B09792.38;34\
      905 B09792.39;37030 B09792.40;37043 B09792.21;37085 B09792.22;37107 B09792.23;37195 B097\
      92.24;28463 B09792.41;32621 B09792.42;37043 B09792.43;37085 B09792.44;37220 B09792.25;37\
      245 B09792.26;37306 B09792.27;37384 B09792.28;29718 B09792.45;33182 B09792.46;37107 B097\
      92.47;37195 B09792.48;37306 B09792.29;37384 B09792.30;37433 B09792.31;37488 B09792.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02566 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-983145) 67108864, degreeTerms% "02566 1;02567 -\
    1;08307 -1;09867 -1;10384 -1;11132 -1;09895 -1;13043 -1;13474 -1;13848 -1;10297 -1;13481 -1;14\
    661 -1;14736 -1;11139 -1;13855 -1;14761 -1;15051 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02567 B09792.49;08307 B09792.50;09867 B09792.51;09895 B09792.52;13043 B09792.53;10384 B09792.5\
    4;11132 B09792.55;13474 B09792.56;13848 B09792.57;10297 B09792.58;13481 B09792.59;11139 B09792\
    .60;13855 B09792.61;14661 B09792.62;14736 B09792.63;14761 B09792.64;15051 B09792.65"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02566 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (3607) 524288, degreeTerms% "02566 1;02581 -1;054\
    99 -1;09867 -1;07726 -1;11132 -1;07632 -1;13043 -1;10426 -1;13848 -1;09620 -1;13481 -1;12837 -\
    1;14736 -1;10440 -1;13855 -1;13636 -1;15051 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02581 B09792.49;05499 B09792.66;07632 B09792.67;07726 B09792.68;10426 B09792.69;09620 B09792.7\
    0;10440 B09792.71;12837 B09792.72;13636 B09792.73;09867 B09792.51;13043 B09792.53;11132 B09792\
    .55;13848 B09792.57;13481 B09792.59;13855 B09792.61;14736 B09792.63;15051 B09792.65"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02566 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1074667) 67108864, degreeTerms% "02566 1;02572 \
    -1;06350 -1;10384 -1;07726 -1;11132 -1;09639 -1;13474 -1;10426 -1;13848 -1;12522 -1;14661 -1;1\
    2837 -1;14736 -1;12850 -1;14761 -1;13636 -1;15051 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02572 B09792.49;06350 B09792.74;07726 B09792.68;09639 B09792.75;10426 B09792.69;12522 B09792.7\
    6;12837 B09792.72;12850 B09792.77;13636 B09792.73;10384 B09792.54;11132 B09792.55;13474 B09792\
    .56;13848 B09792.57;14661 B09792.62;14736 B09792.63;14761 B09792.64;15051 B09792.65"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02566 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (994895) 67108864, degreeTerms% "02566 1;0257\
    6 -1;05520 -1;09895 -1;07632 -1;13043 -1;09639 -1;13474 -1;10426 -1;13848 -1;07732 -1;1113\
    9 -1;10440 -1;13855 -1;12850 -1;14761 -1;13636 -1;15051 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02576 B09792.49;05520 B09792.78;07632 B09792.67;09639 B09792.75;10426 B09792.69;07732 B09792.7\
    9;10440 B09792.71;12850 B09792.77;13636 B09792.73;09895 B09792.52;13043 B09792.53;13474 B09792\
    .56;13848 B09792.57;11139 B09792.60;13855 B09792.61;14761 B09792.64;15051 B09792.65"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02566 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-229697) 67108864, degreeTerms% "02566 1;02569 -\
    1;06231 -1;10297 -1;09620 -1;13481 -1;12522 -1;14661 -1;12837 -1;14736 -1;07732 -1;11139 -1;10\
    440 -1;13855 -1;12850 -1;14761 -1;13636 -1;15051 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02569 B09792.49;06231 B09792.80;09620 B09792.70;07732 B09792.79;10440 B09792.71;12522 B09792.7\
    6;12837 B09792.72;12850 B09792.77;13636 B09792.73;10297 B09792.58;13481 B09792.59;11139 B09792\
    .60;13855 B09792.61;14661 B09792.62;14736 B09792.63;14761 B09792.64;15051 B09792.65"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08301 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-3251305) 67108864, degreeTerms% "08301 1;08\
    307 -1;17692 -1;19084 -1;19141 -1;20846 -1;19086 -1;26049 -1;26212 -1;30350 -1;19131 -1;26\
    198 -1;26311 -1;30565 -1;20847 -1;30351 -1;30573 -1;36857 -1;32066 -1;32230 -1;32622 -1;33\
    183 -1;32231 -1;37031 -1;37086 -1;37196 -1;32600 -1;37087 -1;37246 -1;37385 -1;33185 -1;37\
    197 -1;37386 -1;37489 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08307 B09792.81;17692 B09792.82;19084 B09792.83;19141 B09792.2;20846 B09792.4;19086 B09792.84;\
    26049 B09792.85;26212 B09792.6;30350 B09792.8;19131 B09792.86;26198 B09792.87;26311 B09792.88;\
    30565 B09792.12;20847 B09792.89;30351 B09792.90;30573 B09792.14;36857 B09792.16;32066 B09792.3\
    4;32230 B09792.36;32622 B09792.18;33183 B09792.20;32231 B09792.38;37031 B09792.40;37086 B09792\
    .22;37196 B09792.24;32600 B09792.42;37087 B09792.91;37246 B09792.26;37385 B09792.28;33185 B097\
    92.46;37197 B09792.48;37386 B09792.30;37489 B09792.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08301 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-148657) 4194304, degreeTerms% "08301 1;0830\
    6 -1;18092 -1;19084 -1;20041 -1;20846 -1;24650 -1;26049 -1;28147 -1;30350 -1;25765 -1;2619\
    8 -1;30440 -1;30565 -1;28148 -1;30351 -1;36811 -1;36857 -1;27612 -1;32230 -1;29719 -1;3318\
    3 -1;34906 -1;37031 -1;37108 -1;37196 -1;37045 -1;37087 -1;37307 -1;37385 -1;37109 -1;3719\
    7 -1;37434 -1;37489 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08306 B09792.81;18092 B09792.92;19084 B09792.83;20041 B09792.3;20846 B09792.4;24650 B09792.93;\
    26049 B09792.85;28147 B09792.7;30350 B09792.8;25765 B09792.94;26198 B09792.87;30440 B09792.11;\
    30565 B09792.12;28148 B09792.95;30351 B09792.90;36811 B09792.15;36857 B09792.16;27612 B09792.3\
    5;32230 B09792.36;29719 B09792.19;33183 B09792.20;34906 B09792.39;37031 B09792.40;37108 B09792\
    .23;37196 B09792.24;37045 B09792.96;37087 B09792.91;37307 B09792.27;37385 B09792.28;37109 B097\
    92.47;37197 B09792.48;37434 B09792.31;37489 B09792.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08301 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-327697) 67108864, degreeTerms% "08301 1;08305 -\
    1;18465 -1;19141 -1;20041 -1;20846 -1;25779 -1;26212 -1;28147 -1;30350 -1;25860 -1;26311 -1;30\
    440 -1;30565 -1;30447 -1;30573 -1;36811 -1;36857 -1;28464 -1;32622 -1;29719 -1;33183 -1;37044 \
    -1;37086 -1;37108 -1;37196 -1;37221 -1;37246 -1;37307 -1;37385 -1;37308 -1;37386 -1;37434 -1;3\
    7489 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08305 B09792.81;18465 B09792.1;19141 B09792.2;20041 B09792.3;20846 B09792.4;25779 B09792.5;262\
    12 B09792.6;28147 B09792.7;30350 B09792.8;25860 B09792.97;26311 B09792.88;30440 B09792.11;3056\
    5 B09792.12;30447 B09792.13;30573 B09792.14;36811 B09792.15;36857 B09792.16;28464 B09792.17;32\
    622 B09792.18;29719 B09792.19;33183 B09792.20;37044 B09792.21;37086 B09792.22;37108 B09792.23;\
    37196 B09792.24;37221 B09792.25;37246 B09792.26;37307 B09792.27;37385 B09792.28;37308 B09792.2\
    9;37386 B09792.30;37434 B09792.31;37489 B09792.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08301 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-329325) 67108864, degreeTerms% "08301 1;08\
    304 -1;18096 -1;19086 -1;24650 -1;26049 -1;25779 -1;26212 -1;28147 -1;30350 -1;20042 -1;20\
    847 -1;28148 -1;30351 -1;30447 -1;30573 -1;36811 -1;36857 -1;27616 -1;32231 -1;34906 -1;37\
    031 -1;37044 -1;37086 -1;37108 -1;37196 -1;29721 -1;33185 -1;37109 -1;37197 -1;37308 -1;37\
    386 -1;37434 -1;37489 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08304 B09792.81;18096 B09792.98;19086 B09792.84;24650 B09792.93;26049 B09792.85;25779 B09\
      792.5;26212 B09792.6;28147 B09792.7;30350 B09792.8;20042 B09792.99;20847 B09792.89;2814\
      8 B09792.95;30351 B09792.90;30447 B09792.13;30573 B09792.14;36811 B09792.15;36857 B09792\
      .16;27616 B09792.37;32231 B09792.38;34906 B09792.39;37031 B09792.40;37044 B09792.21;3708\
      6 B09792.22;37108 B09792.23;37196 B09792.24;29721 B09792.45;33185 B09792.46;37109 B09792\
      .47;37197 B09792.48;37308 B09792.29;37386 B09792.30;37434 B09792.31;37489 B09792.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08301 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2421963) 33554432, degreeTerms% "08301 1;0\
    8303 -1;18437 -1;19131 -1;25765 -1;26198 -1;25860 -1;26311 -1;30440 -1;30565 -1;20042 -1;2\
    0847 -1;28148 -1;30351 -1;30447 -1;30573 -1;36811 -1;36857 -1;28437 -1;32600 -1;37045 -1;3\
    7087 -1;37221 -1;37246 -1;37307 -1;37385 -1;29721 -1;33185 -1;37109 -1;37197 -1;37308 -1;3\
    7386 -1;37434 -1;37489 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08303 B09792.81;18437 B09792.100;19131 B09792.86;25765 B09792.94;26198 B09792.87;25860 B09792.\
    97;26311 B09792.88;30440 B09792.11;30565 B09792.12;20042 B09792.99;20847 B09792.89;28148 B0979\
    2.95;30351 B09792.90;30447 B09792.13;30573 B09792.14;36811 B09792.15;36857 B09792.16;28437 B09\
    792.41;32600 B09792.42;37045 B09792.96;37087 B09792.91;37221 B09792.25;37246 B09792.26;37307 B\
    09792.27;37385 B09792.28;29721 B09792.45;33185 B09792.46;37109 B09792.47;37197 B09792.48;3730\
    8 B09792.29;37386 B09792.30;37434 B09792.31;37489 B09792.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08301 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-2704601) 67108864, degreeTerms% "08301 1;0\
    8302 -1;25970 -1;32066 -1;27612 -1;32230 -1;28464 -1;32622 -1;29719 -1;33183 -1;27616 -1;3\
    2231 -1;34906 -1;37031 -1;37044 -1;37086 -1;37108 -1;37196 -1;28437 -1;32600 -1;37045 -1;3\
    7087 -1;37221 -1;37246 -1;37307 -1;37385 -1;29721 -1;33185 -1;37109 -1;37197 -1;37308 -1;3\
    7386 -1;37434 -1;37489 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08302 B09792.81;25970 B09792.33;32066 B09792.34;27612 B09792.35;32230 B09792.36;28464 B09792.1\
    7;32622 B09792.18;29719 B09792.19;33183 B09792.20;27616 B09792.37;32231 B09792.38;34906 B09792\
    .39;37031 B09792.40;37044 B09792.21;37086 B09792.22;37108 B09792.23;37196 B09792.24;28437 B097\
    92.41;32600 B09792.42;37045 B09792.96;37087 B09792.91;37221 B09792.25;37246 B09792.26;37307 B0\
    9792.27;37385 B09792.28;29721 B09792.45;33185 B09792.46;37109 B09792.47;37197 B09792.48;37308 \
    B09792.29;37386 B09792.30;37434 B09792.31;37489 B09792.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02608 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1848035) 67108864, degreeTerms% "02608 1;0260\
    9 -1;08312 -1;09902 -2;10345 -2;11153 -2;13049 -1;13493 -2;13869 -2;14677 -1;14768 -2;15065 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02609 B09792.49;08312 B09792.50;09902 B09792.51;09902 B09792.52;13049 B09792.53;10345 B09792.1\
    01;11153 B09792.55;13493 B09792.56;13869 B09792.57;10345 B09792.102;13493 B09792.59;11153 B097\
    92.60;13869 B09792.61;14677 B09792.62;14768 B09792.63;14768 B09792.64;15065 B09792.65"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02608 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1153909) 67108864, degreeTerms% "02608 1;0\
    2615 -1;05534 -1;09902 -1;07739 -1;11153 -1;07645 -1;13049 -1;10468 -2;13869 -2;09653 -1;1\
    3493 -1;12862 -1;14768 -1;13657 -1;15065 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02615 B09792.103;05534 B09792.66;07645 B09792.67;07739 B09792.68;10468 B09792.69;09653 B09792.\
    70;10468 B09792.71;12862 B09792.72;13657 B09792.73;09902 B09792.51;13049 B09792.53;11153 B0979\
    2.55;13869 B09792.57;13493 B09792.59;13869 B09792.61;14768 B09792.63;15065 B09792.65"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02608 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1069211) 33554432, degreeTerms% "02608 1;0\
    2611 -1;06273 -1;10345 -1;07739 -1;11153 -1;09653 -1;13493 -1;10468 -1;13869 -1;12536 -1;1\
    4677 -1;12862 -2;14768 -2;13657 -1;15065 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02611 B09792.103;06273 B09792.74;07739 B09792.68;09653 B09792.75;10468 B09792.69;12536 B09792.\
    76;12862 B09792.72;12862 B09792.77;13657 B09792.73;10345 B09792.101;11153 B09792.55;13493 B097\
    92.56;13869 B09792.57;14677 B09792.62;14768 B09792.63;14768 B09792.64;15065 B09792.65"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09792
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09808


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02608 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1153909) 67108864, degreeTerms% "02608 1;02615 \
    -1;05534 -1;09902 -1;07645 -1;13049 -1;09653 -1;13493 -1;10468 -2;13869 -2;07739 -1;11153 -1;1\
    2862 -1;14768 -1;13657 -1;15065 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02615 B09792.103;05534 B09792.66;07645 B09792.67;07739 B09792.68;10468 B09792.69;09653 B09792.\
    70;10468 B09792.71;12862 B09792.72;13657 B09792.73;09902 B09792.51;13049 B09792.53;11153 B0979\
    2.55;13869 B09792.57;13493 B09792.59;13869 B09792.61;14768 B09792.63;15065 B09792.65"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02608 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1069211) 33554432, degreeTerms% "02608 1;02611 \
    -1;06273 -1;10345 -1;09653 -1;13493 -1;12536 -1;14677 -1;12862 -2;14768 -2;07739 -1;11153 -1;1\
    0468 -1;13869 -1;13657 -1;15065 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02611 B09792.103;06273 B09792.74;07739 B09792.68;09653 B09792.75;10468 B09792.69;12536 B09792.\
    76;12862 B09792.72;12862 B09792.77;13657 B09792.73;10345 B09792.101;11153 B09792.55;13493 B097\
    92.56;13869 B09792.57;14677 B09792.62;14768 B09792.63;14768 B09792.64;15065 B09792.65"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08308 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (65261) 33554432, degreeTerms% "08308 1;08312 -1;\
    17693 -1;19087 -2;19135 -2;20849 -2;26051 -1;26203 -2;30353 -2;26306 -1;30572 -2;36858 -1;3206\
    7 -1;32232 -2;32608 -2;33186 -2;37032 -1;37088 -2;37198 -2;37247 -1;37387 -2;37490 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08312 B09792.0;17693 B09792.82;19087 B09792.83;19135 B09792.2;20849 B09792.4;19087 B09792\
      .84;26051 B09792.85;26203 B09792.6;30353 B09792.8;19135 B09792.86;26203 B09792.87;26306 \
      B09792.10;30572 B09792.12;20849 B09792.89;30353 B09792.90;30572 B09792.14;36858 B09792.1\
      6;32067 B09792.34;32232 B09792.36;32608 B09792.18;33186 B09792.20;32232 B09792.38;37032 \
      B09792.40;37088 B09792.22;37198 B09792.24;32608 B09792.42;37088 B09792.44;37247 B09792.1\
      04;37387 B09792.28;33186 B09792.46;37198 B09792.48;37387 B09792.30;37490 B09792.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08308 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-719645) 33554432, degreeTerms% "08308 1;08311 -\
    1;18097 -1;19087 -1;20043 -1;20849 -1;24653 -1;26051 -1;28150 -2;30353 -2;25770 -1;26203 -1;30\
    446 -1;30572 -1;36812 -1;36858 -1;27617 -1;32232 -1;29722 -1;33186 -1;34909 -1;37032 -1;37110 \
    -2;37198 -2;37046 -1;37088 -1;37309 -1;37387 -1;37435 -1;37490 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08311 B09792.0;18097 B09792.92;19087 B09792.83;20043 B09792.3;20849 B09792.4;24653 B09792\
      .93;26051 B09792.85;28150 B09792.7;30353 B09792.8;25770 B09792.94;26203 B09792.87;30446 \
      B09792.11;30572 B09792.12;28150 B09792.95;30353 B09792.90;36812 B09792.15;36858 B09792.1\
      6;27617 B09792.35;32232 B09792.36;29722 B09792.19;33186 B09792.20;34909 B09792.39;37032 \
      B09792.40;37110 B09792.23;37198 B09792.24;37046 B09792.43;37088 B09792.44;37309 B09792.2\
      7;37387 B09792.28;37110 B09792.47;37198 B09792.48;37435 B09792.31;37490 B09792.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08308 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-173279) 8388608, degreeTerms% "08308 1;0831\
    0 -1;18444 -1;19135 -1;20043 -1;20849 -1;25770 -1;26203 -1;28150 -1;30353 -1;25855 -1;2630\
    6 -1;30446 -2;30572 -2;36812 -1;36858 -1;28452 -1;32608 -1;29722 -1;33186 -1;37046 -1;3708\
    8 -1;37110 -1;37198 -1;37222 -1;37247 -1;37309 -2;37387 -2;37435 -1;37490 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08310 B09792.0;18444 B09792.1;19135 B09792.2;20043 B09792.3;20849 B09792.4;25770 B09792.5;2620\
    3 B09792.6;28150 B09792.7;30353 B09792.8;25855 B09792.9;26306 B09792.10;30446 B09792.11;30572 \
    B09792.12;30446 B09792.13;30572 B09792.14;36812 B09792.15;36858 B09792.16;28452 B09792.17;3260\
    8 B09792.18;29722 B09792.19;33186 B09792.20;37046 B09792.21;37088 B09792.22;37110 B09792.23;37\
    198 B09792.24;37222 B09792.105;37247 B09792.104;37309 B09792.27;37387 B09792.28;37309 B09792.2\
    9;37387 B09792.30;37435 B09792.31;37490 B09792.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08308 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-719645) 33554432, degreeTerms% "08308 1;08311 -\
    1;18097 -1;19087 -1;24653 -1;26051 -1;25770 -1;26203 -1;28150 -2;30353 -2;20043 -1;20849 -1;30\
    446 -1;30572 -1;36812 -1;36858 -1;27617 -1;32232 -1;34909 -1;37032 -1;37046 -1;37088 -1;37110 \
    -2;37198 -2;29722 -1;33186 -1;37309 -1;37387 -1;37435 -1;37490 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08311 B09792.0;18097 B09792.92;19087 B09792.83;20043 B09792.3;20849 B09792.4;24653 B09792\
      .93;26051 B09792.85;28150 B09792.7;30353 B09792.8;25770 B09792.94;26203 B09792.87;30446 \
      B09792.11;30572 B09792.12;28150 B09792.95;30353 B09792.90;36812 B09792.15;36858 B09792.1\
      6;27617 B09792.35;32232 B09792.36;29722 B09792.19;33186 B09792.20;34909 B09792.39;37032 \
      B09792.40;37110 B09792.23;37198 B09792.24;37046 B09792.43;37088 B09792.44;37309 B09792.2\
      7;37387 B09792.28;37110 B09792.47;37198 B09792.48;37435 B09792.31;37490 B09792.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08308 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-173279) 8388608, degreeTerms% "08308 1;0831\
    0 -1;18444 -1;19135 -1;25770 -1;26203 -1;25855 -1;26306 -1;30446 -2;30572 -2;20043 -1;2084\
    9 -1;28150 -1;30353 -1;36812 -1;36858 -1;28452 -1;32608 -1;37046 -1;37088 -1;37222 -1;3724\
    7 -1;37309 -2;37387 -2;29722 -1;33186 -1;37110 -1;37198 -1;37435 -1;37490 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08310 B09792.0;18444 B09792.1;19135 B09792.2;20043 B09792.3;20849 B09792.4;25770 B09792.5;2620\
    3 B09792.6;28150 B09792.7;30353 B09792.8;25855 B09792.9;26306 B09792.10;30446 B09792.11;30572 \
    B09792.12;30446 B09792.13;30572 B09792.14;36812 B09792.15;36858 B09792.16;28452 B09792.17;3260\
    8 B09792.18;29722 B09792.19;33186 B09792.20;37046 B09792.21;37088 B09792.22;37110 B09792.23;37\
    198 B09792.24;37222 B09792.105;37247 B09792.104;37309 B09792.27;37387 B09792.28;37309 B09792.2\
    9;37387 B09792.30;37435 B09792.31;37490 B09792.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08308 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-6913783) 67108864, degreeTerms% "08308 1;08309 \
    -1;25972 -1;32067 -1;27617 -2;32232 -2;28452 -2;32608 -2;29722 -2;33186 -2;34909 -1;37032 -1;3\
    7046 -2;37088 -2;37110 -2;37198 -2;37222 -1;37247 -1;37309 -2;37387 -2;37435 -1;37490 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08309 B09792.0;25972 B09792.33;32067 B09792.34;27617 B09792.35;32232 B09792.36;28452 B097\
      92.17;32608 B09792.18;29722 B09792.19;33186 B09792.20;27617 B09792.37;32232 B09792.38;34\
      909 B09792.39;37032 B09792.40;37046 B09792.21;37088 B09792.22;37110 B09792.23;37198 B097\
      92.24;28452 B09792.41;32608 B09792.42;37046 B09792.43;37088 B09792.44;37222 B09792.105;3\
      7247 B09792.104;37309 B09792.27;37387 B09792.28;29722 B09792.45;33186 B09792.46;37110 B0\
      9792.47;37198 B09792.48;37309 B09792.29;37387 B09792.30;37435 B09792.31;37490 B09792.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02621 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-223345) 67108864, degreeTerms% "02621 1;02622 -\
    1;08319 -1;09909 -1;10403 -1;11173 -1;10035 -1;13107 -1;13568 -1;13935 -1;10279 -1;13461 -1;14\
    680 -1;14828 -1;11200 -1;13967 -1;14859 -1;15070 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02622 B09792.49;08319 B09792.50;09909 B09792.51;10035 B09792.52;13107 B09792.53;10403 B09792.5\
    4;11173 B09792.55;13568 B09792.56;13935 B09792.57;10279 B09792.58;13461 B09792.106;11200 B0979\
    2.60;13967 B09792.61;14680 B09792.62;14828 B09792.63;14859 B09792.107;15070 B09792.65"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02621 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (60955) 4194304, degreeTerms% "02621 1;02636 -1;0\
    5541 -1;09909 -1;07784 -1;11173 -1;07649 -1;13107 -1;10531 -1;13935 -1;09614 -1;13461 -1;1287\
    5 -1;14828 -1;10622 -1;13967 -1;13723 -1;15070 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02636 B09792.49;05541 B09792.66;07649 B09792.67;07784 B09792.68;10531 B09792.69;09614 B09792.1\
    08;10622 B09792.71;12875 B09792.72;13723 B09792.73;09909 B09792.51;13107 B09792.53;11173 B0979\
    2.55;13935 B09792.57;13461 B09792.106;13967 B09792.61;14828 B09792.63;15070 B09792.65"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02621 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-754381) 33554432, degreeTerms% "02621 1;02627 \
    -1;06385 -1;10403 -1;07784 -1;11173 -1;09707 -1;13568 -1;10531 -1;13935 -1;12546 -1;14680 -1;1\
    2875 -1;14828 -1;12961 -1;14859 -1;13723 -1;15070 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02627 B09792.49;06385 B09792.74;07784 B09792.68;09707 B09792.75;10531 B09792.69;12546 B09792.7\
    6;12875 B09792.72;12961 B09792.77;13723 B09792.73;10403 B09792.54;11173 B09792.55;13568 B09792\
    .56;13935 B09792.57;14680 B09792.62;14828 B09792.63;14859 B09792.107;15070 B09792.65"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02621 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-118177) 67108864, degreeTerms% "02621 1;02631 \
    -1;05646 -1;10035 -1;07649 -1;13107 -1;09707 -1;13568 -1;10531 -1;13935 -1;07824 -1;11200 -1;1\
    0622 -1;13967 -1;12961 -1;14859 -1;13723 -1;15070 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02631 B09792.49;05646 B09792.78;07649 B09792.67;09707 B09792.75;10531 B09792.69;07824 B09792.7\
    9;10622 B09792.71;12961 B09792.77;13723 B09792.73;10035 B09792.52;13107 B09792.53;13568 B09792\
    .56;13935 B09792.57;11200 B09792.60;13967 B09792.61;14859 B09792.107;15070 B09792.65"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02621 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-434513) 67108864, degreeTerms% "02621 1;02624 \
    -1;06210 -1;10279 -1;09614 -1;13461 -1;12546 -1;14680 -1;12875 -1;14828 -1;07824 -1;11200 -1;1\
    0622 -1;13967 -1;12961 -1;14859 -1;13723 -1;15070 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02624 B09792.49;06210 B09792.80;09614 B09792.108;07824 B09792.79;10622 B09792.71;12546 B09792.\
    76;12875 B09792.72;12961 B09792.77;13723 B09792.73;10279 B09792.58;13461 B09792.106;11200 B097\
    92.60;13967 B09792.61;14680 B09792.62;14828 B09792.63;14859 B09792.107;15070 B09792.65"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08313 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1537597) 67108864, degreeTerms% "08313 1;0\
    8319 -1;17694 -1;19088 -1;19142 -1;20850 -1;19095 -1;26052 -1;26215 -1;30355 -1;19128 -1;2\
    6195 -1;26307 -1;30564 -1;20853 -1;30359 -1;30582 -1;36859 -1;32070 -1;32237 -1;32627 -1;3\
    3191 -1;32244 -1;37033 -1;37089 -1;37199 -1;32597 -1;37085 -1;37248 -1;37388 -1;33206 -1;3\
    7202 -1;37391 -1;37491 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08319 B09792.81;17694 B09792.82;19088 B09792.83;19142 B09792.2;20850 B09792.4;19095 B09792.84;\
    26052 B09792.85;26215 B09792.6;30355 B09792.8;19128 B09792.86;26195 B09792.87;26307 B09792.88;\
    30564 B09792.12;20853 B09792.89;30359 B09792.90;30582 B09792.14;36859 B09792.16;32070 B09792.3\
    4;32237 B09792.36;32627 B09792.18;33191 B09792.20;32244 B09792.38;37033 B09792.40;37089 B09792\
    .22;37199 B09792.24;32597 B09792.42;37085 B09792.91;37248 B09792.109;37388 B09792.28;33206 B09\
    792.46;37202 B09792.48;37391 B09792.30;37491 B09792.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08313 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-354177) 16777216, degreeTerms% "08313 1;08\
    318 -1;18098 -1;19088 -1;20046 -1;20850 -1;24662 -1;26052 -1;28162 -1;30355 -1;25762 -1;26\
    195 -1;30438 -1;30564 -1;28169 -1;30359 -1;36813 -1;36859 -1;27619 -1;32237 -1;29726 -1;33\
    191 -1;34910 -1;37033 -1;37115 -1;37199 -1;37043 -1;37085 -1;37310 -1;37388 -1;37121 -1;37\
    202 -1;37436 -1;37491 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08318 B09792.81;18098 B09792.92;19088 B09792.83;20046 B09792.3;20850 B09792.4;24662 B09792.93;\
    26052 B09792.85;28162 B09792.7;30355 B09792.8;25762 B09792.94;26195 B09792.87;30438 B09792.11;\
    30564 B09792.12;28169 B09792.95;30359 B09792.90;36813 B09792.15;36859 B09792.16;27619 B09792.3\
    5;32237 B09792.36;29726 B09792.19;33191 B09792.20;34910 B09792.39;37033 B09792.40;37115 B09792\
    .23;37199 B09792.24;37043 B09792.96;37085 B09792.91;37310 B09792.27;37388 B09792.28;37121 B097\
    92.47;37202 B09792.48;37436 B09792.31;37491 B09792.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08313 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-3034691) 67108864, degreeTerms% "08313 1;0\
    8317 -1;18466 -1;19142 -1;20046 -1;20850 -1;25782 -1;26215 -1;28162 -1;30355 -1;25856 -1;2\
    6307 -1;30438 -1;30564 -1;30453 -1;30582 -1;36813 -1;36859 -1;28468 -1;32627 -1;29726 -1;3\
    3191 -1;37051 -1;37089 -1;37115 -1;37199 -1;37223 -1;37248 -1;37310 -1;37388 -1;37313 -1;3\
    7391 -1;37436 -1;37491 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08317 B09792.81;18466 B09792.1;19142 B09792.2;20046 B09792.3;20850 B09792.4;25782 B09792.5;262\
    15 B09792.6;28162 B09792.7;30355 B09792.8;25856 B09792.97;26307 B09792.88;30438 B09792.11;3056\
    4 B09792.12;30453 B09792.13;30582 B09792.14;36813 B09792.15;36859 B09792.16;28468 B09792.17;32\
    627 B09792.18;29726 B09792.19;33191 B09792.20;37051 B09792.21;37089 B09792.22;37115 B09792.23;\
    37199 B09792.24;37223 B09792.110;37248 B09792.109;37310 B09792.27;37388 B09792.28;37313 B09792\
    .29;37391 B09792.30;37436 B09792.31;37491 B09792.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09808
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09824


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08313 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-854765) 67108864, degreeTerms% "08313 1;08316 -\
    1;18116 -1;19095 -1;24662 -1;26052 -1;25782 -1;26215 -1;28162 -1;30355 -1;20053 -1;20853 -1;28\
    169 -1;30359 -1;30453 -1;30582 -1;36813 -1;36859 -1;27626 -1;32244 -1;34910 -1;37033 -1;37051 \
    -1;37089 -1;37115 -1;37199 -1;29739 -1;33206 -1;37121 -1;37202 -1;37313 -1;37391 -1;37436 -1;3\
    7491 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08316 B09792.81;18116 B09792.98;19095 B09792.84;24662 B09792.93;26052 B09792.85;25782 B09\
      792.5;26215 B09792.6;28162 B09792.7;30355 B09792.8;20053 B09792.99;20853 B09792.89;2816\
      9 B09792.95;30359 B09792.90;30453 B09792.13;30582 B09792.14;36813 B09792.15;36859 B09792\
      .16;27626 B09792.111;32244 B09792.38;34910 B09792.39;37033 B09792.40;37051 B09792.21;370\
      89 B09792.22;37115 B09792.23;37199 B09792.24;29739 B09792.45;33206 B09792.46;37121 B0979\
      2.47;37202 B09792.48;37313 B09792.29;37391 B09792.30;37436 B09792.31;37491 B09792.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08313 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (408891) 67108864, degreeTerms% "08313 1;0831\
    5 -1;18431 -1;19128 -1;25762 -1;26195 -1;25856 -1;26307 -1;30438 -1;30564 -1;20053 -1;2085\
    3 -1;28169 -1;30359 -1;30453 -1;30582 -1;36813 -1;36859 -1;28433 -1;32597 -1;37043 -1;3708\
    5 -1;37223 -1;37248 -1;37310 -1;37388 -1;29739 -1;33206 -1;37121 -1;37202 -1;37313 -1;3739\
    1 -1;37436 -1;37491 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08315 B09792.81;18431 B09792.100;19128 B09792.86;25762 B09792.94;26195 B09792.87;25856 B09792.\
    97;26307 B09792.88;30438 B09792.11;30564 B09792.12;20053 B09792.99;20853 B09792.89;28169 B0979\
    2.95;30359 B09792.90;30453 B09792.13;30582 B09792.14;36813 B09792.15;36859 B09792.16;28433 B09\
    792.41;32597 B09792.42;37043 B09792.96;37085 B09792.91;37223 B09792.110;37248 B09792.109;3731\
    0 B09792.27;37388 B09792.28;29739 B09792.45;33206 B09792.46;37121 B09792.47;37202 B09792.48;37\
    313 B09792.29;37391 B09792.30;37436 B09792.31;37491 B09792.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08313 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-794101) 8388608, degreeTerms% "08313 1;0831\
    4 -1;25973 -1;32070 -1;27619 -1;32237 -1;28468 -1;32627 -1;29726 -1;33191 -1;27626 -1;3224\
    4 -1;34910 -1;37033 -1;37051 -1;37089 -1;37115 -1;37199 -1;28433 -1;32597 -1;37043 -1;3708\
    5 -1;37223 -1;37248 -1;37310 -1;37388 -1;29739 -1;33206 -1;37121 -1;37202 -1;37313 -1;3739\
    1 -1;37436 -1;37491 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08314 B09792.81;25973 B09792.33;32070 B09792.34;27619 B09792.35;32237 B09792.36;28468 B09792.1\
    7;32627 B09792.18;29726 B09792.19;33191 B09792.20;27626 B09792.111;32244 B09792.38;34910 B0979\
    2.39;37033 B09792.40;37051 B09792.21;37089 B09792.22;37115 B09792.23;37199 B09792.24;28433 B09\
    792.41;32597 B09792.42;37043 B09792.96;37085 B09792.91;37223 B09792.110;37248 B09792.109;3731\
    0 B09792.27;37388 B09792.28;29739 B09792.45;33206 B09792.46;37121 B09792.47;37202 B09792.48;37\
    313 B09792.29;37391 B09792.30;37436 B09792.31;37491 B09792.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02663 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-2990835) 33554432, degreeTerms% "02663 1;02664 \
    -1;08324 -1;09937 -2;10304 -2;11180 -2;13113 -1;13494 -2;13941 -2;14683 -1;14839 -2;15084 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02664 B09792.49;08324 B09792.50;09937 B09792.51;09937 B09792.52;13113 B09792.53;10304 B09792.5\
    4;11180 B09792.55;13494 B09792.112;13941 B09792.57;10304 B09792.58;13494 B09792.106;11180 B097\
    92.60;13941 B09792.61;14683 B09792.113;14839 B09792.63;14839 B09792.64;15084 B09792.65"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02663 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-69545) 4194304, degreeTerms% "02663 1;02670 -1;\
    05562 -1;09937 -1;07797 -1;11180 -1;07662 -1;13113 -1;10545 -2;13941 -2;09654 -1;13494 -1;1289\
    5 -1;14839 -1;13737 -1;15084 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02670 B09792.103;05562 B09792.66;07662 B09792.67;07797 B09792.68;10545 B09792.69;09654 B09792.\
    108;10545 B09792.71;12895 B09792.72;13737 B09792.73;09937 B09792.51;13113 B09792.53;11180 B097\
    92.55;13941 B09792.57;13494 B09792.106;13941 B09792.61;14839 B09792.63;15084 B09792.65"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02663 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-342467) 67108864, degreeTerms% "02663 1;02666 -\
    1;06245 -1;10304 -1;07797 -1;11180 -1;09654 -1;13494 -1;10545 -1;13941 -1;12557 -1;14683 -1;12\
    895 -2;14839 -2;13737 -1;15084 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02666 B09792.103;06245 B09792.74;07797 B09792.68;09654 B09792.114;10545 B09792.69;12557 B09792\
    .76;12895 B09792.72;12895 B09792.77;13737 B09792.73;10304 B09792.54;11180 B09792.55;13494 B097\
    92.112;13941 B09792.57;14683 B09792.113;14839 B09792.63;14839 B09792.64;15084 B09792.65"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02663 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-69545) 4194304, degreeTerms% "02663 1;02670 -1;\
    05562 -1;09937 -1;07662 -1;13113 -1;09654 -1;13494 -1;10545 -2;13941 -2;07797 -1;11180 -1;1289\
    5 -1;14839 -1;13737 -1;15084 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02670 B09792.103;05562 B09792.66;07662 B09792.67;07797 B09792.68;10545 B09792.69;09654 B09792.\
    108;10545 B09792.71;12895 B09792.72;13737 B09792.73;09937 B09792.51;13113 B09792.53;11180 B097\
    92.55;13941 B09792.57;13494 B09792.106;13941 B09792.61;14839 B09792.63;15084 B09792.65"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02663 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-342467) 67108864, degreeTerms% "02663 1;02666 -\
    1;06245 -1;10304 -1;09654 -1;13494 -1;12557 -1;14683 -1;12895 -2;14839 -2;07797 -1;11180 -1;10\
    545 -1;13941 -1;13737 -1;15084 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02666 B09792.103;06245 B09792.74;07797 B09792.68;09654 B09792.114;10545 B09792.69;12557 B09792\
    .76;12895 B09792.72;12895 B09792.77;13737 B09792.73;10304 B09792.54;11180 B09792.55;13494 B097\
    92.112;13941 B09792.57;14683 B09792.113;14839 B09792.63;14839 B09792.64;15084 B09792.65"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08320 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-725607) 67108864, degreeTerms% "08320 1;08324 -\
    1;17695 -1;19090 -2;19132 -2;20851 -2;26054 -1;26200 -2;30356 -2;26309 -1;30568 -2;36860 -1;32\
    071 -1;32238 -2;32601 -2;33193 -2;37034 -1;37088 -2;37200 -2;37249 -1;37389 -2;37492 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08324 B09792.0;17695 B09792.82;19090 B09792.83;19132 B09792.2;20851 B09792.4;19090 B09792\
      .84;26054 B09792.85;26200 B09792.6;30356 B09792.8;19132 B09792.86;26200 B09792.87;26309 \
      B09792.10;30568 B09792.12;20851 B09792.89;30356 B09792.90;30568 B09792.14;36860 B09792.1\
      6;32071 B09792.34;32238 B09792.36;32601 B09792.18;33193 B09792.20;32238 B09792.38;37034 \
      B09792.40;37088 B09792.115;37200 B09792.24;32601 B09792.42;37088 B09792.91;37249 B09792.\
      104;37389 B09792.28;33193 B09792.46;37200 B09792.48;37389 B09792.30;37492 B09792.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08320 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1240493) 16777216, degreeTerms% "08320 1;08323 \
    -1;18102 -1;19090 -1;20048 -1;20851 -1;24664 -1;26054 -1;28163 -2;30356 -2;25767 -1;26200 -1;3\
    0443 -1;30568 -1;36814 -1;36860 -1;27623 -1;32238 -1;29728 -1;33193 -1;34912 -1;37034 -1;3711\
    6 -2;37200 -2;37046 -1;37088 -1;37311 -1;37389 -1;37437 -1;37492 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08323 B09792.0;18102 B09792.92;19090 B09792.83;20048 B09792.3;20851 B09792.4;24664 B09792\
      .93;26054 B09792.85;28163 B09792.7;30356 B09792.8;25767 B09792.94;26200 B09792.87;30443 \
      B09792.11;30568 B09792.12;28163 B09792.95;30356 B09792.90;36814 B09792.15;36860 B09792.1\
      6;27623 B09792.35;32238 B09792.36;29728 B09792.19;33193 B09792.20;34912 B09792.39;37034 \
      B09792.40;37116 B09792.23;37200 B09792.24;37046 B09792.96;37088 B09792.91;37311 B09792.2\
      7;37389 B09792.28;37116 B09792.47;37200 B09792.48;37437 B09792.31;37492 B09792.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08320 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-2767895) 67108864, degreeTerms% "08320 1;0\
    8322 -1;18438 -1;19132 -1;20048 -1;20851 -1;25767 -1;26200 -1;28163 -1;30356 -1;25858 -1;2\
    6309 -1;30443 -2;30568 -2;36814 -1;36860 -1;28438 -1;32601 -1;29728 -1;33193 -1;37046 -1;3\
    7088 -1;37116 -1;37200 -1;37224 -1;37249 -1;37311 -2;37389 -2;37437 -1;37492 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08322 B09792.0;18438 B09792.1;19132 B09792.2;20048 B09792.3;20851 B09792.4;25767 B09792.5;2620\
    0 B09792.6;28163 B09792.7;30356 B09792.8;25858 B09792.9;26309 B09792.10;30443 B09792.11;30568 \
    B09792.12;30443 B09792.13;30568 B09792.14;36814 B09792.15;36860 B09792.16;28438 B09792.17;3260\
    1 B09792.18;29728 B09792.19;33193 B09792.20;37046 B09792.116;37088 B09792.115;37116 B09792.23;\
    37200 B09792.24;37224 B09792.105;37249 B09792.104;37311 B09792.27;37389 B09792.28;37311 B09792\
    .29;37389 B09792.30;37437 B09792.31;37492 B09792.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08320 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1240493) 16777216, degreeTerms% "08320 1;0\
    8323 -1;18102 -1;19090 -1;24664 -1;26054 -1;25767 -1;26200 -1;28163 -2;30356 -2;20048 -1;2\
    0851 -1;30443 -1;30568 -1;36814 -1;36860 -1;27623 -1;32238 -1;34912 -1;37034 -1;37046 -1;3\
    7088 -1;37116 -2;37200 -2;29728 -1;33193 -1;37311 -1;37389 -1;37437 -1;37492 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08323 B09792.0;18102 B09792.92;19090 B09792.83;20048 B09792.3;20851 B09792.4;24664 B09792\
      .93;26054 B09792.85;28163 B09792.7;30356 B09792.8;25767 B09792.94;26200 B09792.87;30443 \
      B09792.11;30568 B09792.12;28163 B09792.95;30356 B09792.90;36814 B09792.15;36860 B09792.1\
      6;27623 B09792.35;32238 B09792.36;29728 B09792.19;33193 B09792.20;34912 B09792.39;37034 \
      B09792.40;37116 B09792.23;37200 B09792.24;37046 B09792.96;37088 B09792.91;37311 B09792.2\
      7;37389 B09792.28;37116 B09792.47;37200 B09792.48;37437 B09792.31;37492 B09792.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08320 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-2767895) 67108864, degreeTerms% "08320 1;0\
    8322 -1;18438 -1;19132 -1;25767 -1;26200 -1;25858 -1;26309 -1;30443 -2;30568 -2;20048 -1;2\
    0851 -1;28163 -1;30356 -1;36814 -1;36860 -1;28438 -1;32601 -1;37046 -1;37088 -1;37224 -1;3\
    7249 -1;37311 -2;37389 -2;29728 -1;33193 -1;37116 -1;37200 -1;37437 -1;37492 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08322 B09792.0;18438 B09792.1;19132 B09792.2;20048 B09792.3;20851 B09792.4;25767 B09792.5;2620\
    0 B09792.6;28163 B09792.7;30356 B09792.8;25858 B09792.9;26309 B09792.10;30443 B09792.11;30568 \
    B09792.12;30443 B09792.13;30568 B09792.14;36814 B09792.15;36860 B09792.16;28438 B09792.17;3260\
    1 B09792.18;29728 B09792.19;33193 B09792.20;37046 B09792.116;37088 B09792.115;37116 B09792.23;\
    37200 B09792.24;37224 B09792.105;37249 B09792.104;37311 B09792.27;37389 B09792.28;37311 B09792\
    .29;37389 B09792.30;37437 B09792.31;37492 B09792.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08320 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-15520377) 67108864, degreeTerms% "08320 1;\
    08321 -1;25975 -1;32071 -1;27623 -2;32238 -2;28438 -2;32601 -2;29728 -2;33193 -2;34912 -1;\
    37034 -1;37046 -2;37088 -2;37116 -2;37200 -2;37224 -1;37249 -1;37311 -2;37389 -2;37437 -1;\
    37492 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08321 B09792.0;25975 B09792.33;32071 B09792.34;27623 B09792.35;32238 B09792.36;28438 B097\
      92.17;32601 B09792.18;29728 B09792.19;33193 B09792.20;27623 B09792.37;32238 B09792.38;34\
      912 B09792.39;37034 B09792.40;37046 B09792.116;37088 B09792.115;37116 B09792.23;37200 B0\
      9792.24;28438 B09792.41;32601 B09792.42;37046 B09792.96;37088 B09792.91;37224 B09792.105\
      \x3b37249 B09792.104;37311 B09792.27;37389 B09792.28;29728 B09792.45;33193 B09792.46;371\
      16 B09792.47;37200 B09792.48;37311 B09792.29;37389 B09792.30;37437 B09792.31;37492 B0979\
      2.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02697 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-232085) 67108864, degreeTerms% "02697 1;02698 \
    -1;08331 -1;09944 -1;10352 -1;11186 -1;10042 -1;13117 -1;13575 -1;13948 -1;10286 -1;13475 -1;1\
    4664 -1;14846 -1;11213 -1;13980 -1;14864 -1;15096 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02698 B09792.49;08331 B09792.50;09944 B09792.51;10042 B09792.52;13117 B09792.53;10352 B09792.1\
    01;11186 B09792.55;13575 B09792.56;13948 B09792.57;10286 B09792.102;13475 B09792.106;11213 B09\
    792.60;13980 B09792.61;14664 B09792.117;14846 B09792.63;14864 B09792.64;15096 B09792.65"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02697 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (647581) 67108864, degreeTerms% "02697 1;02712 -\
    1;05576 -1;09944 -1;07804 -1;11186 -1;07673 -1;13117 -1;10573 -1;13948 -1;09640 -1;13475 -1;12\
    909 -1;14846 -1;10650 -1;13980 -1;13763 -1;15096 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02712 B09792.49;05576 B09792.66;07673 B09792.67;07804 B09792.68;10573 B09792.69;09640 B09792.1\
    08;10650 B09792.71;12909 B09792.72;13763 B09792.73;09944 B09792.51;13117 B09792.53;11186 B0979\
    2.55;13948 B09792.57;13475 B09792.106;13980 B09792.61;14846 B09792.63;15096 B09792.65"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09824
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09840


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02697 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (2059) 4194304, degreeTerms% "02697 1;02703 -1;06\
    287 -1;10352 -1;07804 -1;11186 -1;09721 -1;13575 -1;10573 -1;13948 -1;12523 -1;14664 -1;12909 \
    -1;14846 -1;12973 -1;14864 -1;13763 -1;15096 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02703 B09792.49;06287 B09792.74;07804 B09792.68;09721 B09792.75;10573 B09792.69;12523 B09792.1\
    18;12909 B09792.72;12973 B09792.77;13763 B09792.73;10352 B09792.101;11186 B09792.55;13575 B097\
    92.56;13948 B09792.57;14664 B09792.117;14846 B09792.63;14864 B09792.64;15096 B09792.65"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02697 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (673265) 67108864, degreeTerms% "02697 1;0270\
    7 -1;05660 -1;10042 -1;07673 -1;13117 -1;09721 -1;13575 -1;10573 -1;13948 -1;07831 -1;1121\
    3 -1;10650 -1;13980 -1;12973 -1;14864 -1;13763 -1;15096 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02707 B09792.49;05660 B09792.78;07673 B09792.67;09721 B09792.75;10573 B09792.69;07831 B09792.7\
    9;10650 B09792.71;12973 B09792.77;13763 B09792.73;10042 B09792.52;13117 B09792.53;13575 B09792\
    .56;13948 B09792.57;11213 B09792.60;13980 B09792.61;14864 B09792.64;15096 B09792.65"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02697 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-5318867) 67108864, degreeTerms% "02697 1;02700 \
    -1;06217 -1;10286 -1;09640 -1;13475 -1;12523 -1;14664 -1;12909 -1;14846 -1;07831 -1;11213 -1;1\
    0650 -1;13980 -1;12973 -1;14864 -1;13763 -1;15096 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02700 B09792.49;06217 B09792.80;09640 B09792.108;07831 B09792.79;10650 B09792.71;12523 B09792.\
    118;12909 B09792.72;12973 B09792.77;13763 B09792.73;10286 B09792.102;13475 B09792.106;11213 B0\
    9792.60;13980 B09792.61;14664 B09792.117;14846 B09792.63;14864 B09792.64;15096 B09792.65"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08325 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-2110619) 67108864, degreeTerms% "08325 1;08\
    331 -1;17696 -1;19091 -1;19136 -1;20852 -1;19096 -1;26056 -1;26205 -1;30357 -1;19129 -1;26\
    196 -1;26304 -1;30567 -1;20855 -1;30361 -1;30580 -1;36861 -1;32072 -1;32239 -1;32609 -1;33\
    194 -1;32245 -1;37035 -1;37090 -1;37201 -1;32598 -1;37086 -1;37246 -1;37390 -1;33207 -1;37\
    203 -1;37392 -1;37493 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08331 B09792.81;17696 B09792.82;19091 B09792.83;19136 B09792.2;20852 B09792.4;19096 B09792.84;\
    26056 B09792.85;26205 B09792.6;30357 B09792.8;19129 B09792.86;26196 B09792.87;26304 B09792.88;\
    30567 B09792.12;20855 B09792.89;30361 B09792.90;30580 B09792.14;36861 B09792.16;32072 B09792.3\
    4;32239 B09792.36;32609 B09792.18;33194 B09792.20;32245 B09792.38;37035 B09792.40;37090 B09792\
    .115;37201 B09792.24;32598 B09792.42;37086 B09792.91;37246 B09792.109;37390 B09792.28;33207 B0\
    9792.46;37203 B09792.48;37392 B09792.30;37493 B09792.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08325 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (66245) 33554432, degreeTerms% "08325 1;0833\
    0 -1;18103 -1;19091 -1;20049 -1;20852 -1;24667 -1;26056 -1;28165 -1;30357 -1;25763 -1;2619\
    6 -1;30441 -1;30567 -1;28171 -1;30361 -1;36815 -1;36861 -1;27624 -1;32239 -1;29729 -1;3319\
    4 -1;34915 -1;37035 -1;37117 -1;37201 -1;37044 -1;37086 -1;37312 -1;37390 -1;37122 -1;3720\
    3 -1;37438 -1;37493 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08330 B09792.81;18103 B09792.92;19091 B09792.83;20049 B09792.3;20852 B09792.4;24667 B09792.93;\
    26056 B09792.85;28165 B09792.7;30357 B09792.8;25763 B09792.94;26196 B09792.87;30441 B09792.11;\
    30567 B09792.12;28171 B09792.95;30361 B09792.90;36815 B09792.15;36861 B09792.16;27624 B09792.3\
    5;32239 B09792.36;29729 B09792.19;33194 B09792.20;34915 B09792.39;37035 B09792.40;37117 B09792\
    .23;37201 B09792.24;37044 B09792.96;37086 B09792.91;37312 B09792.27;37390 B09792.28;37122 B097\
    92.47;37203 B09792.48;37438 B09792.31;37493 B09792.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08325 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (537857) 67108864, degreeTerms% "08325 1;0832\
    9 -1;18445 -1;19136 -1;20049 -1;20852 -1;25772 -1;26205 -1;28165 -1;30357 -1;25853 -1;2630\
    4 -1;30441 -1;30567 -1;30451 -1;30580 -1;36815 -1;36861 -1;28453 -1;32609 -1;29729 -1;3319\
    4 -1;37052 -1;37090 -1;37117 -1;37201 -1;37221 -1;37246 -1;37312 -1;37390 -1;37314 -1;3739\
    2 -1;37438 -1;37493 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08329 B09792.81;18445 B09792.1;19136 B09792.2;20049 B09792.3;20852 B09792.4;25772 B09792.5;262\
    05 B09792.6;28165 B09792.7;30357 B09792.8;25853 B09792.97;26304 B09792.88;30441 B09792.11;3056\
    7 B09792.12;30451 B09792.13;30580 B09792.14;36815 B09792.15;36861 B09792.16;28453 B09792.17;32\
    609 B09792.18;29729 B09792.19;33194 B09792.20;37052 B09792.116;37090 B09792.115;37117 B09792.2\
    3;37201 B09792.24;37221 B09792.110;37246 B09792.109;37312 B09792.27;37390 B09792.28;37314 B097\
    92.29;37392 B09792.30;37438 B09792.31;37493 B09792.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08325 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-215911) 67108864, degreeTerms% "08325 1;08328 -\
    1;18117 -1;19096 -1;24667 -1;26056 -1;25772 -1;26205 -1;28165 -1;30357 -1;20054 -1;20855 -1;28\
    171 -1;30361 -1;30451 -1;30580 -1;36815 -1;36861 -1;27627 -1;32245 -1;34915 -1;37035 -1;37052 \
    -1;37090 -1;37117 -1;37201 -1;29740 -1;33207 -1;37122 -1;37203 -1;37314 -1;37392 -1;37438 -1;3\
    7493 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08328 B09792.81;18117 B09792.98;19096 B09792.84;24667 B09792.93;26056 B09792.85;25772 B09\
      792.5;26205 B09792.6;28165 B09792.7;30357 B09792.8;20054 B09792.99;20855 B09792.89;2817\
      1 B09792.95;30361 B09792.90;30451 B09792.13;30580 B09792.14;36815 B09792.15;36861 B09792\
      .16;27627 B09792.111;32245 B09792.38;34915 B09792.39;37035 B09792.40;37052 B09792.116;37\
      090 B09792.115;37117 B09792.23;37201 B09792.24;29740 B09792.45;33207 B09792.46;37122 B09\
      792.47;37203 B09792.48;37314 B09792.29;37392 B09792.30;37438 B09792.31;37493 B09792.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08325 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (1284159) 33554432, degreeTerms% "08325 1;08327 -\
    1;18432 -1;19129 -1;25763 -1;26196 -1;25853 -1;26304 -1;30441 -1;30567 -1;20054 -1;20855 -1;28\
    171 -1;30361 -1;30451 -1;30580 -1;36815 -1;36861 -1;28435 -1;32598 -1;37044 -1;37086 -1;37221 \
    -1;37246 -1;37312 -1;37390 -1;29740 -1;33207 -1;37122 -1;37203 -1;37314 -1;37392 -1;37438 -1;3\
    7493 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08327 B09792.81;18432 B09792.100;19129 B09792.86;25763 B09792.94;26196 B09792.87;25853 B09792.\
    97;26304 B09792.88;30441 B09792.11;30567 B09792.12;20054 B09792.99;20855 B09792.89;28171 B0979\
    2.95;30361 B09792.90;30451 B09792.13;30580 B09792.14;36815 B09792.15;36861 B09792.16;28435 B09\
    792.41;32598 B09792.42;37044 B09792.96;37086 B09792.91;37221 B09792.110;37246 B09792.109;3731\
    2 B09792.27;37390 B09792.28;29740 B09792.45;33207 B09792.46;37122 B09792.47;37203 B09792.48;37\
    314 B09792.29;37392 B09792.30;37438 B09792.31;37493 B09792.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08325 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (3495455) 67108864, degreeTerms% "08325 1;08326 -\
    1;25977 -1;32072 -1;27624 -1;32239 -1;28453 -1;32609 -1;29729 -1;33194 -1;27627 -1;32245 -1;34\
    915 -1;37035 -1;37052 -1;37090 -1;37117 -1;37201 -1;28435 -1;32598 -1;37044 -1;37086 -1;37221 \
    -1;37246 -1;37312 -1;37390 -1;29740 -1;33207 -1;37122 -1;37203 -1;37314 -1;37392 -1;37438 -1;3\
    7493 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08326 B09792.81;25977 B09792.33;32072 B09792.34;27624 B09792.35;32239 B09792.36;28453 B09792.1\
    7;32609 B09792.18;29729 B09792.19;33194 B09792.20;27627 B09792.111;32245 B09792.38;34915 B0979\
    2.39;37035 B09792.40;37052 B09792.116;37090 B09792.115;37117 B09792.23;37201 B09792.24;28435 B\
    09792.41;32598 B09792.42;37044 B09792.96;37086 B09792.91;37221 B09792.110;37246 B09792.109;373\
    12 B09792.27;37390 B09792.28;29740 B09792.45;33207 B09792.46;37122 B09792.47;37203 B09792.48;3\
    7314 B09792.29;37392 B09792.30;37438 B09792.31;37493 B09792.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (2, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02773 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1153091) 67108864, degreeTerms% "02773 1;02774 \
    -1;08336 -1;10049 -2;10312 -2;11233 -2;13129 -1;13569 -2;14008 -2;14653 -1;14871 -2;15122 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02774 B09792.49;08336 B09792.50;10049 B09792.51;10049 B09792.52;13129 B09792.53;10312 B09792.1\
    01;11233 B09792.55;13569 B09792.112;14008 B09792.57;10312 B09792.102;13569 B09792.106;11233 B0\
    9792.60;14008 B09792.61;14653 B09792.119;14871 B09792.63;14871 B09792.64;15122 B09792.65"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (2, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02773 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-267739) 67108864, degreeTerms% "02773 1;02780 \
    -1;05681 -1;10049 -1;07844 -1;11233 -1;07708 -1;13129 -1;10720 -2;14008 -2;09708 -1;13569 -1;1\
    3005 -1;14871 -1;13822 -1;15122 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02780 B09792.103;05681 B09792.66;07708 B09792.67;07844 B09792.68;10720 B09792.69;09708 B09792.\
    108;10720 B09792.71;13005 B09792.72;13822 B09792.73;10049 B09792.51;13129 B09792.53;11233 B097\
    92.55;14008 B09792.57;13569 B09792.106;14008 B09792.61;14871 B09792.63;15122 B09792.65"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (2, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02773 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-230383) 67108864, degreeTerms% "02773 1;02776 \
    -1;06259 -1;10312 -1;07844 -1;11233 -1;09708 -1;13569 -1;10720 -1;14008 -1;12518 -1;14653 -1;1\
    3005 -2;14871 -2;13822 -1;15122 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02776 B09792.103;06259 B09792.74;07844 B09792.68;09708 B09792.114;10720 B09792.69;12518 B09792\
    .120;13005 B09792.72;13005 B09792.77;13822 B09792.73;10312 B09792.101;11233 B09792.55;13569 B0\
    9792.112;14008 B09792.57;14653 B09792.119;14871 B09792.63;14871 B09792.64;15122 B09792.65"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (2, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02773 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-267739) 67108864, degreeTerms% "02773 1;02780 \
    -1;05681 -1;10049 -1;07708 -1;13129 -1;09708 -1;13569 -1;10720 -2;14008 -2;07844 -1;11233 -1;1\
    3005 -1;14871 -1;13822 -1;15122 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02780 B09792.103;05681 B09792.66;07708 B09792.67;07844 B09792.68;10720 B09792.69;09708 B09792.\
    108;10720 B09792.71;13005 B09792.72;13822 B09792.73;10049 B09792.51;13129 B09792.53;11233 B097\
    92.55;14008 B09792.57;13569 B09792.106;14008 B09792.61;14871 B09792.63;15122 B09792.65"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (2, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02773 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-230383) 67108864, degreeTerms% "02773 1;02776 \
    -1;06259 -1;10312 -1;09708 -1;13569 -1;12518 -1;14653 -1;13005 -2;14871 -2;07844 -1;11233 -1;1\
    0720 -1;14008 -1;13822 -1;15122 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02776 B09792.103;06259 B09792.74;07844 B09792.68;09708 B09792.114;10720 B09792.69;12518 B09792\
    .120;13005 B09792.72;13005 B09792.77;13822 B09792.73;10312 B09792.101;11233 B09792.55;13569 B0\
    9792.112;14008 B09792.57;14653 B09792.119;14871 B09792.63;14871 B09792.64;15122 B09792.65"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08332 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (196157) 8388608, degreeTerms% "08332 1;0833\
    6 -1;17697 -1;19097 -2;19133 -2;20856 -2;26060 -1;26201 -2;30363 -2;26303 -1;30579 -2;3686\
    2 -1;32075 -1;32250 -2;32606 -2;33212 -2;37036 -1;37089 -2;37204 -2;37245 -1;37393 -2;3749\
    4 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08336 B09792.0;17697 B09792.82;19097 B09792.83;19133 B09792.2;20856 B09792.4;19097 B09792\
      .84;26060 B09792.85;26201 B09792.6;30363 B09792.8;19133 B09792.86;26201 B09792.87;26303 \
      B09792.10;30579 B09792.12;20856 B09792.89;30363 B09792.90;30579 B09792.14;36862 B09792.1\
      6;32075 B09792.34;32250 B09792.36;32606 B09792.18;33212 B09792.20;32250 B09792.38;37036 \
      B09792.40;37089 B09792.115;37204 B09792.24;32606 B09792.42;37089 B09792.91;37245 B09792.\
      104;37393 B09792.28;33212 B09792.46;37204 B09792.48;37393 B09792.30;37494 B09792.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08332 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1380099) 67108864, degreeTerms% "08332 1;0\
    8335 -1;18118 -1;19097 -1;20057 -1;20856 -1;24674 -1;26060 -1;28180 -2;30363 -2;25768 -1;2\
    6201 -1;30449 -1;30579 -1;36816 -1;36862 -1;27631 -1;32250 -1;29744 -1;33212 -1;34926 -1;3\
    7036 -1;37125 -2;37204 -2;37051 -1;37089 -1;37315 -1;37393 -1;37439 -1;37494 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08335 B09792.0;18118 B09792.92;19097 B09792.83;20057 B09792.3;20856 B09792.4;24674 B09792.93;2\
    6060 B09792.85;28180 B09792.7;30363 B09792.8;25768 B09792.94;26201 B09792.87;30449 B09792.11;3\
    0579 B09792.12;28180 B09792.95;30363 B09792.90;36816 B09792.15;36862 B09792.16;27631 B09792.12\
    1;32250 B09792.36;29744 B09792.19;33212 B09792.20;34926 B09792.39;37036 B09792.40;37125 B09792\
    .23;37204 B09792.24;37051 B09792.96;37089 B09792.91;37315 B09792.27;37393 B09792.28;37125 B097\
    92.47;37204 B09792.48;37439 B09792.31;37494 B09792.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09840
end
end

/- ENReplay.Batches.Degree.B0154 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows09856


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08332 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-3841857) 67108864, degreeTerms% "08332 1;08334 \
    -1;18439 -1;19133 -1;20057 -1;20856 -1;25768 -1;26201 -1;28180 -1;30363 -1;25852 -1;26303 -1;3\
    0449 -2;30579 -2;36816 -1;36862 -1;28450 -1;32606 -1;29744 -1;33212 -1;37051 -1;37089 -1;3712\
    5 -1;37204 -1;37220 -1;37245 -1;37315 -2;37393 -2;37439 -1;37494 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08334 B09792.0;18439 B09792.1;19133 B09792.2;20057 B09792.3;20856 B09792.4;25768 B09792.5;2620\
    1 B09792.6;28180 B09792.7;30363 B09792.8;25852 B09792.9;26303 B09792.10;30449 B09792.11;30579 \
    B09792.12;30449 B09792.13;30579 B09792.14;36816 B09792.15;36862 B09792.16;28450 B09792.17;3260\
    6 B09792.18;29744 B09792.19;33212 B09792.20;37051 B09792.116;37089 B09792.115;37125 B09792.23;\
    37204 B09792.24;37220 B09792.105;37245 B09792.104;37315 B09792.27;37393 B09792.28;37315 B09792\
    .29;37393 B09792.30;37439 B09792.31;37494 B09792.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08332 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1380099) 67108864, degreeTerms% "08332 1;08335 \
    -1;18118 -1;19097 -1;24674 -1;26060 -1;25768 -1;26201 -1;28180 -2;30363 -2;20057 -1;20856 -1;3\
    0449 -1;30579 -1;36816 -1;36862 -1;27631 -1;32250 -1;34926 -1;37036 -1;37051 -1;37089 -1;3712\
    5 -2;37204 -2;29744 -1;33212 -1;37315 -1;37393 -1;37439 -1;37494 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08335 B09792.0;18118 B09792.92;19097 B09792.83;20057 B09792.3;20856 B09792.4;24674 B09792.93;2\
    6060 B09792.85;28180 B09792.7;30363 B09792.8;25768 B09792.94;26201 B09792.87;30449 B09792.11;3\
    0579 B09792.12;28180 B09792.95;30363 B09792.90;36816 B09792.15;36862 B09792.16;27631 B09792.12\
    1;32250 B09792.36;29744 B09792.19;33212 B09792.20;34926 B09792.39;37036 B09792.40;37125 B09792\
    .23;37204 B09792.24;37051 B09792.96;37089 B09792.91;37315 B09792.27;37393 B09792.28;37125 B097\
    92.47;37204 B09792.48;37439 B09792.31;37494 B09792.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08332 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-3841857) 67108864, degreeTerms% "08332 1;08334 \
    -1;18439 -1;19133 -1;25768 -1;26201 -1;25852 -1;26303 -1;30449 -2;30579 -2;20057 -1;20856 -1;2\
    8180 -1;30363 -1;36816 -1;36862 -1;28450 -1;32606 -1;37051 -1;37089 -1;37220 -1;37245 -1;3731\
    5 -2;37393 -2;29744 -1;33212 -1;37125 -1;37204 -1;37439 -1;37494 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08334 B09792.0;18439 B09792.1;19133 B09792.2;20057 B09792.3;20856 B09792.4;25768 B09792.5;2620\
    1 B09792.6;28180 B09792.7;30363 B09792.8;25852 B09792.9;26303 B09792.10;30449 B09792.11;30579 \
    B09792.12;30449 B09792.13;30579 B09792.14;36816 B09792.15;36862 B09792.16;28450 B09792.17;3260\
    6 B09792.18;29744 B09792.19;33212 B09792.20;37051 B09792.116;37089 B09792.115;37125 B09792.23;\
    37204 B09792.24;37220 B09792.105;37245 B09792.104;37315 B09792.27;37393 B09792.28;37315 B09792\
    .29;37393 B09792.30;37439 B09792.31;37494 B09792.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08332 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1021663) 33554432, degreeTerms% "08332 1;08333 \
    -1;25981 -1;32075 -1;27631 -2;32250 -2;28450 -2;32606 -2;29744 -2;33212 -2;34926 -1;37036 -1;3\
    7051 -2;37089 -2;37125 -2;37204 -2;37220 -1;37245 -1;37315 -2;37393 -2;37439 -1;37494 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08333 B09792.0;25981 B09792.33;32075 B09792.34;27631 B09792.121;32250 B09792.36;28450 B09792.1\
    7;32606 B09792.18;29744 B09792.19;33212 B09792.20;27631 B09792.111;32250 B09792.38;34926 B0979\
    2.39;37036 B09792.40;37051 B09792.116;37089 B09792.115;37125 B09792.23;37204 B09792.24;28450 B\
    09792.41;32606 B09792.42;37051 B09792.96;37089 B09792.91;37220 B09792.105;37245 B09792.104;373\
    15 B09792.27;37393 B09792.28;29744 B09792.45;33212 B09792.46;37125 B09792.47;37204 B09792.48;3\
    7315 B09792.29;37393 B09792.30;37439 B09792.31;37494 B09792.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03095 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1230941) 67108864, degreeTerms% "03095 1;03098 \
    -1;08343 -1;10416 -1;10626 -1;11484 -1;11001 -1;13830 -1;13969 -1;14330 -1;11121 -1;14687 -1;1\
    4726 -1;15130 -1;11792 -1;15457 -1;15490 -1;15635 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03098 B09792.122;08343 B09792.123;10416 B09792.124;10626 B09792.125;11484 B09792.126;11001 B09\
    792.127;13830 B09792.128;13969 B09792.129;14330 B09792.130;11121 B09792.131;14687 B09792.132;1\
    4726 B09792.133;15130 B09792.134;11792 B09792.135;15457 B09792.136;15490 B09792.137;15635 B097\
    92.138"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03095 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-701091) 33554432, degreeTerms% "03095 1;03107 -\
    1;06659 -1;10416 -1;08070 -1;11484 -1;10477 -1;13830 -1;11528 -1;14330 -1;12877 -1;14687 -1;14\
    494 -1;15130 -1;14827 -1;15457 -1;15199 -1;15635 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03107 B09792.122;06659 B09792.139;08070 B09792.140;10416 B09792.124;11484 B09792.126;10477 B09\
    792.141;11528 B09792.142;13830 B09792.128;14330 B09792.130;12877 B09792.143;14494 B09792.144;1\
    4687 B09792.132;15130 B09792.134;14827 B09792.145;15199 B09792.146;15457 B09792.136;15635 B097\
    92.138"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03095 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-358575) 16777216, degreeTerms% "03095 1;03102 -\
    1;06770 -1;10626 -1;08070 -1;11484 -1;10708 -1;13969 -1;11528 -1;14330 -1;13007 -1;14726 -1;14\
    494 -1;15130 -1;14870 -1;15490 -1;15199 -1;15635 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03102 B09792.122;06770 B09792.147;08070 B09792.140;10626 B09792.125;11484 B09792.126;10708 B09\
    792.148;11528 B09792.142;13969 B09792.129;14330 B09792.130;13007 B09792.149;14494 B09792.144;1\
    4726 B09792.133;15130 B09792.134;14870 B09792.150;15199 B09792.146;15490 B09792.137;15635 B097\
    92.138"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03095 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-895855) 67108864, degreeTerms% "03095 1;03097 -\
    1;08441 -1;11001 -1;10477 -1;13830 -1;10708 -1;13969 -1;11528 -1;14330 -1;11247 -1;11792 -1;14\
    827 -1;15457 -1;14870 -1;15490 -1;15199 -1;15635 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03097 B09792.122;08441 B09792.151;10477 B09792.141;10708 B09792.148;11528 B09792.142;11001 B09\
    792.127;13830 B09792.128;13969 B09792.129;14330 B09792.130;11247 B09792.152;14827 B09792.145;1\
    4870 B09792.150;15199 B09792.146;11792 B09792.135;15457 B09792.136;15490 B09792.137;15635 B097\
    92.138"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03095 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-983565) 67108864, degreeTerms% "03095 1;03096 -\
    1;09159 -1;11121 -1;12877 -1;14687 -1;13007 -1;14726 -1;14494 -1;15130 -1;11247 -1;11792 -1;14\
    827 -1;15457 -1;14870 -1;15490 -1;15199 -1;15635 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03096 B09792.122;09159 B09792.153;12877 B09792.143;13007 B09792.149;14494 B09792.144;11121 B09\
    792.131;14687 B09792.132;14726 B09792.133;15130 B09792.134;11247 B09792.152;14827 B09792.145;1\
    4870 B09792.150;15199 B09792.146;11792 B09792.135;15457 B09792.136;15490 B09792.137;15635 B097\
    92.138"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08337 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (7129) 262144, degreeTerms% "08337 1;08343 -1;176\
    98 -1;19143 -1;19153 -1;20857 -1;19232 -1;26216 -1;26237 -1;30366 -1;19266 -1;26316 -1;26327 -\
    1;30585 -1;20898 -1;30668 -1;30679 -1;36918 -1;32524 -1;32708 -1;32746 -1;33831 -1;35024 -1;37\
    139 -1;37150 -1;37517 -1;35066 -1;37328 -1;37339 -1;37576 -1;35798 -1;37665 -1;37675 -1;37795 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08343 B09792.154;17698 B09792.155;19143 B09792.156;19153 B09792.157;20857 B09792.158;19232 B09\
    792.159;26216 B09792.160;26237 B09792.161;30366 B09792.162;19266 B09792.163;26316 B09792.164;2\
    6327 B09792.165;30585 B09792.166;20898 B09792.167;30668 B09792.168;30679 B09792.169;36918 B097\
    92.170;32524 B09792.171;32708 B09792.172;32746 B09792.173;33831 B09792.174;35024 B09792.175;37\
    139 B09792.176;37150 B09792.177;37517 B09792.178;35066 B09792.179;37328 B09792.180;37339 B0979\
    2.181;37576 B09792.182;35798 B09792.183;37665 B09792.184;37675 B09792.185;37795 B09792.186"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08337 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (411009) 16777216, degreeTerms% "08337 1;08342 -\
    1;18467 -1;19143 -1;20362 -1;20857 -1;25783 -1;26216 -1;28919 -1;30366 -1;25865 -1;26316 -1;30\
    456 -1;30585 -1;30530 -1;30668 -1;36863 -1;36918 -1;28654 -1;32708 -1;29904 -1;33831 -1;37091 \
    -1;37139 -1;37495 -1;37517 -1;37250 -1;37328 -1;37545 -1;37576 -1;37614 -1;37665 -1;37730 -1;3\
    7795 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08342 B09792.154;18467 B09792.187;19143 B09792.156;20362 B09792.188;20857 B09792.158;25783 B09\
    792.189;26216 B09792.160;28919 B09792.190;30366 B09792.162;25865 B09792.191;26316 B09792.164;3\
    0456 B09792.192;30585 B09792.166;30530 B09792.193;30668 B09792.168;36863 B09792.194;36918 B097\
    92.170;28654 B09792.195;32708 B09792.172;29904 B09792.196;33831 B09792.174;37091 B09792.197;37\
    139 B09792.176;37495 B09792.198;37517 B09792.178;37250 B09792.199;37328 B09792.180;37545 B0979\
    2.200;37576 B09792.182;37614 B09792.201;37665 B09792.184;37730 B09792.202;37795 B09792.186"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08337 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (412983) 33554432, degreeTerms% "08337 1;08341 -\
    1;18497 -1;19153 -1;20362 -1;20857 -1;25802 -1;26237 -1;28919 -1;30366 -1;25875 -1;26327 -1;30\
    456 -1;30585 -1;30540 -1;30679 -1;36863 -1;36918 -1;28688 -1;32746 -1;29904 -1;33831 -1;37097 \
    -1;37150 -1;37495 -1;37517 -1;37261 -1;37339 -1;37545 -1;37576 -1;37624 -1;37675 -1;37730 -1;3\
    7795 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08341 B09792.154;18497 B09792.203;19153 B09792.157;20362 B09792.188;20857 B09792.158;25802 B09\
    792.204;26237 B09792.161;28919 B09792.190;30366 B09792.162;25875 B09792.205;26327 B09792.165;3\
    0456 B09792.192;30585 B09792.166;30540 B09792.206;30679 B09792.169;36863 B09792.194;36918 B097\
    92.170;28688 B09792.207;32746 B09792.173;29904 B09792.196;33831 B09792.174;37097 B09792.208;37\
    150 B09792.177;37495 B09792.198;37517 B09792.178;37261 B09792.209;37339 B09792.181;37545 B0979\
    2.200;37576 B09792.182;37624 B09792.210;37675 B09792.185;37730 B09792.202;37795 B09792.186"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08337 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (2575) 8388608, degreeTerms% "08337 1;08340 \
    -1;18846 -1;19232 -1;25783 -1;26216 -1;25802 -1;26237 -1;28919 -1;30366 -1;20830 -1;20898 \
    -1;30530 -1;30668 -1;30540 -1;30679 -1;36863 -1;36918 -1;34916 -1;35024 -1;37091 -1;37139 \
    -1;37097 -1;37150 -1;37495 -1;37517 -1;35699 -1;35798 -1;37614 -1;37665 -1;37624 -1;37675 \
    -1;37730 -1;37795 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08340 B09792.154;18846 B09792.211;19232 B09792.159;25783 B09792.189;26216 B09792.160;25802 B09\
    792.204;26237 B09792.161;28919 B09792.190;30366 B09792.162;20830 B09792.212;20898 B09792.167;3\
    0530 B09792.193;30668 B09792.168;30540 B09792.206;30679 B09792.169;36863 B09792.194;36918 B097\
    92.170;34916 B09792.213;35024 B09792.175;37091 B09792.197;37139 B09792.176;37097 B09792.208;37\
    150 B09792.177;37495 B09792.198;37517 B09792.178;35699 B09792.214;35798 B09792.183;37614 B0979\
    2.201;37665 B09792.184;37624 B09792.210;37675 B09792.185;37730 B09792.202;37795 B09792.186"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08337 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (277185) 67108864, degreeTerms% "08337 1;08339 -\
    1;18865 -1;19266 -1;25865 -1;26316 -1;25875 -1;26327 -1;30456 -1;30585 -1;20830 -1;20898 -1;30\
    530 -1;30668 -1;30540 -1;30679 -1;36863 -1;36918 -1;34940 -1;35066 -1;37250 -1;37328 -1;37261 \
    -1;37339 -1;37545 -1;37576 -1;35699 -1;35798 -1;37614 -1;37665 -1;37624 -1;37675 -1;37730 -1;3\
    7795 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08339 B09792.154;18865 B09792.215;19266 B09792.163;25865 B09792.191;26316 B09792.164;25875 B09\
    792.205;26327 B09792.165;30456 B09792.192;30585 B09792.166;20830 B09792.212;20898 B09792.167;3\
    0530 B09792.193;30668 B09792.168;30540 B09792.206;30679 B09792.169;36863 B09792.194;36918 B097\
    92.170;34940 B09792.216;35066 B09792.179;37250 B09792.199;37328 B09792.180;37261 B09792.209;37\
    339 B09792.181;37545 B09792.200;37576 B09792.182;35699 B09792.214;35798 B09792.183;37614 B0979\
    2.201;37665 B09792.184;37624 B09792.210;37675 B09792.185;37730 B09792.202;37795 B09792.186"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08337 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-134425) 8388608, degreeTerms% "08337 1;08338 -\
    1;28074 -1;32524 -1;28654 -1;32708 -1;28688 -1;32746 -1;29904 -1;33831 -1;34916 -1;35024 -1;37\
    091 -1;37139 -1;37097 -1;37150 -1;37495 -1;37517 -1;34940 -1;35066 -1;37250 -1;37328 -1;37261 \
    -1;37339 -1;37545 -1;37576 -1;35699 -1;35798 -1;37614 -1;37665 -1;37624 -1;37675 -1;37730 -1;3\
    7795 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08338 B09792.154;28074 B09792.217;32524 B09792.171;28654 B09792.195;32708 B09792.172;28688 B09\
    792.207;32746 B09792.173;29904 B09792.196;33831 B09792.174;34916 B09792.213;35024 B09792.175;3\
    7091 B09792.197;37139 B09792.176;37097 B09792.208;37150 B09792.177;37495 B09792.198;37517 B097\
    92.178;34940 B09792.216;35066 B09792.179;37250 B09792.199;37328 B09792.180;37261 B09792.209;37\
    339 B09792.181;37545 B09792.200;37576 B09792.182;35699 B09792.214;35798 B09792.183;37614 B0979\
    2.201;37665 B09792.184;37624 B09792.210;37675 B09792.185;37730 B09792.202;37795 B09792.186"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03153 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-447705) 16777216, degreeTerms% "03153 1;03156 \
    -1;08349 -1;10444 -2;11503 -1;11007 -1;13857 -2;14348 -1;11127 -1;14694 -2;15156 -1;11798 -1;1\
    5470 -2;15655 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03156 B09792.122;08349 B09792.123;10444 B09792.124;10444 B09792.125;11503 B09792.126;11007 B09\
    792.127;13857 B09792.128;13857 B09792.129;14348 B09792.130;11127 B09792.131;14694 B09792.218;1\
    4694 B09792.133;15156 B09792.134;11798 B09792.135;15470 B09792.219;15470 B09792.137;15655 B097\
    92.138"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09856
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09872


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03153 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-2447393) 67108864, degreeTerms% "03153 1;03160 \
    -1;06686 -1;10444 -1;08088 -1;11503 -1;10519 -1;13857 -1;11548 -1;14348 -1;12911 -1;14694 -1;1\
    4510 -1;15156 -1;14845 -1;15470 -1;15211 -1;15655 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03160 B09792.220;06686 B09792.139;08088 B09792.140;10444 B09792.124;11503 B09792.126;10519 B09\
    792.141;11548 B09792.142;13857 B09792.128;14348 B09792.130;12911 B09792.143;14510 B09792.144;1\
    4694 B09792.218;15156 B09792.134;14845 B09792.145;15211 B09792.146;15470 B09792.219;15655 B097\
    92.138"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2447393) 67108864, degreeTerms% "03153 1;03160 \
    -1;06686 -1;10444 -1;08088 -1;11503 -1;10519 -1;13857 -1;11548 -1;14348 -1;12911 -1;14694 -1;1\
    4510 -1;15156 -1;14845 -1;15470 -1;15211 -1;15655 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03153 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-331181) 67108864, degreeTerms% "03153 1;03155 -\
    1;08455 -1;11007 -1;10519 -2;13857 -2;11548 -1;14348 -1;11253 -1;11798 -1;14845 -2;15470 -2;15\
    211 -1;15655 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03155 B09792.122;08455 B09792.151;10519 B09792.141;10519 B09792.148;11548 B09792.142;11007 B09\
    792.127;13857 B09792.128;13857 B09792.129;14348 B09792.130;11253 B09792.152;14845 B09792.145;1\
    4845 B09792.150;15211 B09792.146;11798 B09792.135;15470 B09792.219;15470 B09792.137;15655 B097\
    92.138"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03153 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-256665) 16777216, degreeTerms% "03153 1;03154 -\
    1;09165 -1;11127 -1;12911 -2;14694 -2;14510 -1;15156 -1;11253 -1;11798 -1;14845 -2;15470 -2;15\
    211 -1;15655 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03154 B09792.122;09165 B09792.153;12911 B09792.143;12911 B09792.149;14510 B09792.144;11127 B09\
    792.131;14694 B09792.218;14694 B09792.133;15156 B09792.134;11253 B09792.152;14845 B09792.145;1\
    4845 B09792.150;15211 B09792.146;11798 B09792.135;15470 B09792.219;15470 B09792.137;15655 B097\
    92.138"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08344 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (64355) 16777216, degreeTerms% "08344 1;0834\
    9 -1;17699 -1;19144 -2;20858 -1;19233 -1;26218 -2;30367 -1;19267 -1;26317 -2;30586 -1;2089\
    9 -1;30670 -2;36919 -1;32527 -1;32712 -2;33835 -1;35025 -1;37140 -2;37518 -1;35067 -1;3732\
    9 -2;37577 -1;35799 -1;37666 -2;37796 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08349 B09792.154;17699 B09792.155;19144 B09792.156;19144 B09792.157;20858 B09792.158;19233 B09\
    792.159;26218 B09792.160;26218 B09792.161;30367 B09792.162;19267 B09792.163;26317 B09792.164;2\
    6317 B09792.165;30586 B09792.166;20899 B09792.167;30670 B09792.168;30670 B09792.169;36919 B097\
    92.170;32527 B09792.171;32712 B09792.172;32712 B09792.173;33835 B09792.174;35025 B09792.175;37\
    140 B09792.176;37140 B09792.177;37518 B09792.178;35067 B09792.179;37329 B09792.180;37329 B0979\
    2.181;37577 B09792.182;35799 B09792.183;37666 B09792.184;37666 B09792.185;37796 B09792.186"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08344 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-193955) 33554432, degreeTerms% "08344 1;08348 -\
    1;18471 -1;19144 -1;20365 -1;20858 -1;25785 -1;26218 -1;28923 -1;30367 -1;25866 -1;26317 -1;30\
    457 -1;30586 -1;30531 -1;30670 -1;36864 -1;36919 -1;28658 -1;32712 -1;29908 -1;33835 -1;37092 \
    -1;37140 -1;37496 -1;37518 -1;37251 -1;37329 -1;37546 -1;37577 -1;37615 -1;37666 -1;37731 -1;3\
    7796 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08348 B09792.221;18471 B09792.187;19144 B09792.156;20365 B09792.188;20858 B09792.158;25785 B09\
    792.189;26218 B09792.160;28923 B09792.190;30367 B09792.162;25866 B09792.191;26317 B09792.164;3\
    0457 B09792.192;30586 B09792.166;30531 B09792.193;30670 B09792.168;36864 B09792.194;36919 B097\
    92.170;28658 B09792.195;32712 B09792.172;29908 B09792.196;33835 B09792.174;37092 B09792.222;37\
    140 B09792.176;37496 B09792.223;37518 B09792.178;37251 B09792.199;37329 B09792.180;37546 B0979\
    2.200;37577 B09792.182;37615 B09792.201;37666 B09792.184;37731 B09792.202;37796 B09792.186"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-193955) 33554432, degreeTerms% "08344 1;08348 -\
    1;18471 -1;19144 -1;20365 -1;20858 -1;25785 -1;26218 -1;28923 -1;30367 -1;25866 -1;26317 -1;30\
    457 -1;30586 -1;30531 -1;30670 -1;36864 -1;36919 -1;28658 -1;32712 -1;29908 -1;33835 -1;37092 \
    -1;37140 -1;37496 -1;37518 -1;37251 -1;37329 -1;37546 -1;37577 -1;37615 -1;37666 -1;37731 -1;3\
    7796 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08344 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-142597) 67108864, degreeTerms% "08344 1;08347 -\
    1;18847 -1;19233 -1;25785 -2;26218 -2;28923 -1;30367 -1;20831 -1;20899 -1;30531 -2;30670 -2;36\
    864 -1;36919 -1;34917 -1;35025 -1;37092 -2;37140 -2;37496 -1;37518 -1;35700 -1;35799 -1;37615 \
    -2;37666 -2;37731 -1;37796 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08347 B09792.154;18847 B09792.211;19233 B09792.159;25785 B09792.189;26218 B09792.160;25785 B09\
    792.204;26218 B09792.161;28923 B09792.190;30367 B09792.162;20831 B09792.212;20899 B09792.167;3\
    0531 B09792.193;30670 B09792.168;30531 B09792.206;30670 B09792.169;36864 B09792.194;36919 B097\
    92.170;34917 B09792.213;35025 B09792.175;37092 B09792.222;37140 B09792.176;37092 B09792.208;37\
    140 B09792.177;37496 B09792.223;37518 B09792.178;35700 B09792.214;35799 B09792.183;37615 B0979\
    2.201;37666 B09792.184;37615 B09792.210;37666 B09792.185;37731 B09792.202;37796 B09792.186"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08344 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (1205403) 67108864, degreeTerms% "08344 1;08346 -\
    1;18866 -1;19267 -1;25866 -2;26317 -2;30457 -1;30586 -1;20831 -1;20899 -1;30531 -2;30670 -2;36\
    864 -1;36919 -1;34941 -1;35067 -1;37251 -2;37329 -2;37546 -1;37577 -1;35700 -1;35799 -1;37615 \
    -2;37666 -2;37731 -1;37796 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08346 B09792.154;18866 B09792.215;19267 B09792.163;25866 B09792.191;26317 B09792.164;25866 B09\
    792.205;26317 B09792.165;30457 B09792.192;30586 B09792.166;20831 B09792.212;20899 B09792.167;3\
    0531 B09792.193;30670 B09792.168;30531 B09792.206;30670 B09792.169;36864 B09792.194;36919 B097\
    92.170;34941 B09792.216;35067 B09792.179;37251 B09792.199;37329 B09792.180;37251 B09792.209;37\
    329 B09792.181;37546 B09792.200;37577 B09792.182;35700 B09792.214;35799 B09792.183;37615 B0979\
    2.201;37666 B09792.184;37615 B09792.210;37666 B09792.185;37731 B09792.202;37796 B09792.186"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08344 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1070209) 67108864, degreeTerms% "08344 1;08345 \
    -1;28077 -1;32527 -1;28658 -2;32712 -2;29908 -1;33835 -1;34917 -1;35025 -1;37092 -2;37140 -2;3\
    7496 -1;37518 -1;34941 -1;35067 -1;37251 -2;37329 -2;37546 -1;37577 -1;35700 -1;35799 -1;3761\
    5 -2;37666 -2;37731 -1;37796 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08345 B09792.154;28077 B09792.217;32527 B09792.171;28658 B09792.195;32712 B09792.172;28658 B09\
    792.207;32712 B09792.173;29908 B09792.196;33835 B09792.174;34917 B09792.213;35025 B09792.175;3\
    7092 B09792.222;37140 B09792.176;37092 B09792.208;37140 B09792.177;37496 B09792.223;37518 B097\
    92.178;34941 B09792.216;35067 B09792.179;37251 B09792.199;37329 B09792.180;37251 B09792.209;37\
    329 B09792.181;37546 B09792.200;37577 B09792.182;35700 B09792.214;35799 B09792.183;37615 B0979\
    2.201;37666 B09792.184;37615 B09792.210;37666 B09792.185;37731 B09792.202;37796 B09792.186"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03203 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-244497) 16777216, degreeTerms% "03203 1;03206 \
    -1;08356 -1;10451 -1;10633 -1;11522 -1;10982 -1;13878 -1;13989 -1;14365 -1;11088 -1;14701 -1;1\
    4733 -1;15187 -1;11781 -1;15433 -1;15439 -1;15673 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03206 B09792.122;08356 B09792.123;10451 B09792.124;10633 B09792.125;11522 B09792.126;10982 B09\
    792.127;13878 B09792.128;13989 B09792.129;14365 B09792.130;11088 B09792.131;14701 B09792.218;1\
    4733 B09792.133;15187 B09792.134;11781 B09792.135;15433 B09792.219;15439 B09792.137;15673 B097\
    92.138"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03203 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1014035) 67108864, degreeTerms% "03203 1;0\
    3215 -1;06707 -1;10451 -1;08104 -1;11522 -1;10505 -1;13878 -1;11566 -1;14365 -1;12925 -1;1\
    4701 -1;14523 -1;15187 -1;14796 -1;15433 -1;15235 -1;15673 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03215 B09792.122;06707 B09792.139;08104 B09792.140;10451 B09792.124;11522 B09792.126;10505 B09\
    792.141;11566 B09792.142;13878 B09792.128;14365 B09792.130;12925 B09792.143;14523 B09792.144;1\
    4701 B09792.218;15187 B09792.134;14796 B09792.224;15235 B09792.146;15433 B09792.219;15673 B097\
    92.138"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03203 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1083881) 67108864, degreeTerms% "03203 1;0\
    3210 -1;06790 -1;10633 -1;08104 -1;11522 -1;10673 -1;13989 -1;11566 -1;14365 -1;13020 -1;1\
    4733 -1;14523 -1;15187 -1;14821 -1;15439 -1;15235 -1;15673 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03210 B09792.122;06790 B09792.147;08104 B09792.140;10633 B09792.125;11522 B09792.126;10673 B09\
    792.148;11566 B09792.142;13989 B09792.129;14365 B09792.130;13020 B09792.149;14523 B09792.144;1\
    4733 B09792.133;15187 B09792.134;14821 B09792.225;15235 B09792.146;15439 B09792.137;15673 B097\
    92.138"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03203 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-5485) 2097152, degreeTerms% "03203 1;03205 -1;\
    08407 -1;10982 -1;10505 -1;13878 -1;10673 -1;13989 -1;11566 -1;14365 -1;11112 -1;11781 -1;1479\
    6 -1;15433 -1;14821 -1;15439 -1;15235 -1;15673 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03205 B09792.122;08407 B09792.151;10505 B09792.141;10673 B09792.148;11566 B09792.142;10982 B09\
    792.127;13878 B09792.128;13989 B09792.129;14365 B09792.130;11112 B09792.152;14796 B09792.224;1\
    4821 B09792.225;15235 B09792.146;11781 B09792.135;15433 B09792.219;15439 B09792.137;15673 B097\
    92.138"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03203 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-626375) 67108864, degreeTerms% "03203 1;03204 \
    -1;09152 -1;11088 -1;12925 -1;14701 -1;13020 -1;14733 -1;14523 -1;15187 -1;11112 -1;11781 -1;1\
    4796 -1;15433 -1;14821 -1;15439 -1;15235 -1;15673 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03204 B09792.122;09152 B09792.153;12925 B09792.143;13020 B09792.149;14523 B09792.144;11088 B09\
    792.131;14701 B09792.218;14733 B09792.133;15187 B09792.134;11112 B09792.152;14796 B09792.224;1\
    4821 B09792.225;15235 B09792.146;11781 B09792.135;15433 B09792.219;15439 B09792.137;15673 B097\
    92.138"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08350 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-2207377) 67108864, degreeTerms% "08350 1;0\
    8356 -1;17700 -1;19145 -1;19154 -1;20859 -1;19226 -1;26217 -1;26228 -1;30368 -1;19260 -1;2\
    6318 -1;26328 -1;30588 -1;20894 -1;30660 -1;30661 -1;36920 -1;32531 -1;32717 -1;32751 -1;3\
    3841 -1;35006 -1;37141 -1;37151 -1;37519 -1;35048 -1;37330 -1;37340 -1;37578 -1;35777 -1;3\
    7654 -1;37655 -1;37797 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08356 B09792.154;17700 B09792.155;19145 B09792.156;19154 B09792.157;20859 B09792.158;19226 B09\
    792.159;26217 B09792.160;26228 B09792.161;30368 B09792.162;19260 B09792.163;26318 B09792.164;2\
    6328 B09792.165;30588 B09792.166;20894 B09792.167;30660 B09792.168;30661 B09792.169;36920 B097\
    92.170;32531 B09792.171;32717 B09792.172;32751 B09792.173;33841 B09792.174;35006 B09792.175;37\
    141 B09792.176;37151 B09792.177;37519 B09792.178;35048 B09792.179;37330 B09792.180;37340 B0979\
    2.181;37578 B09792.182;35777 B09792.183;37654 B09792.184;37655 B09792.185;37797 B09792.186"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09872
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09888


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08350 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1708443) 67108864, degreeTerms% "08350 1;08\
    355 -1;18472 -1;19145 -1;20368 -1;20859 -1;25784 -1;26217 -1;28927 -1;30368 -1;25867 -1;26\
    318 -1;30458 -1;30588 -1;30520 -1;30660 -1;36865 -1;36920 -1;28663 -1;32717 -1;29913 -1;33\
    841 -1;37093 -1;37141 -1;37497 -1;37519 -1;37252 -1;37330 -1;37547 -1;37578 -1;37603 -1;37\
    654 -1;37732 -1;37797 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08355 B09792.154;18472 B09792.187;19145 B09792.156;20368 B09792.188;20859 B09792.158;25784 B09\
    792.189;26217 B09792.160;28927 B09792.190;30368 B09792.162;25867 B09792.191;26318 B09792.164;3\
    0458 B09792.192;30588 B09792.166;30520 B09792.193;30660 B09792.168;36865 B09792.194;36920 B097\
    92.170;28663 B09792.195;32717 B09792.172;29913 B09792.196;33841 B09792.174;37093 B09792.222;37\
    141 B09792.176;37497 B09792.223;37519 B09792.178;37252 B09792.199;37330 B09792.180;37547 B0979\
    2.200;37578 B09792.182;37603 B09792.201;37654 B09792.184;37732 B09792.202;37797 B09792.186"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08350 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1306471) 67108864, degreeTerms% "08350 1;08\
    354 -1;18498 -1;19154 -1;20368 -1;20859 -1;25794 -1;26228 -1;28927 -1;30368 -1;25876 -1;26\
    328 -1;30458 -1;30588 -1;30521 -1;30661 -1;36865 -1;36920 -1;28693 -1;32751 -1;29913 -1;33\
    841 -1;37098 -1;37151 -1;37497 -1;37519 -1;37262 -1;37340 -1;37547 -1;37578 -1;37604 -1;37\
    655 -1;37732 -1;37797 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08354 B09792.154;18498 B09792.203;19154 B09792.157;20368 B09792.188;20859 B09792.158;25794 B09\
    792.204;26228 B09792.161;28927 B09792.190;30368 B09792.162;25876 B09792.205;26328 B09792.165;3\
    0458 B09792.192;30588 B09792.166;30521 B09792.206;30661 B09792.169;36865 B09792.194;36920 B097\
    92.170;28693 B09792.207;32751 B09792.173;29913 B09792.196;33841 B09792.174;37098 B09792.208;37\
    151 B09792.177;37497 B09792.223;37519 B09792.178;37262 B09792.209;37340 B09792.181;37547 B0979\
    2.200;37578 B09792.182;37604 B09792.210;37655 B09792.185;37732 B09792.202;37797 B09792.186"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08350 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-824121) 67108864, degreeTerms% "08350 1;08353 -\
    1;18843 -1;19226 -1;25784 -1;26217 -1;25794 -1;26228 -1;28927 -1;30368 -1;20824 -1;20894 -1;30\
    520 -1;30660 -1;30521 -1;30661 -1;36865 -1;36920 -1;34907 -1;35006 -1;37093 -1;37141 -1;37098 \
    -1;37151 -1;37497 -1;37519 -1;35686 -1;35777 -1;37603 -1;37654 -1;37604 -1;37655 -1;37732 -1;3\
    7797 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08353 B09792.154;18843 B09792.211;19226 B09792.159;25784 B09792.189;26217 B09792.160;25794 B09\
    792.204;26228 B09792.161;28927 B09792.190;30368 B09792.162;20824 B09792.212;20894 B09792.167;3\
    0520 B09792.193;30660 B09792.168;30521 B09792.206;30661 B09792.169;36865 B09792.194;36920 B097\
    92.170;34907 B09792.213;35006 B09792.175;37093 B09792.222;37141 B09792.176;37098 B09792.208;37\
    151 B09792.177;37497 B09792.223;37519 B09792.178;35686 B09792.214;35777 B09792.183;37603 B0979\
    2.201;37654 B09792.184;37604 B09792.210;37655 B09792.185;37732 B09792.202;37797 B09792.186"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08350 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-646233) 33554432, degreeTerms% "08350 1;08352 -\
    1;18860 -1;19260 -1;25867 -1;26318 -1;25876 -1;26328 -1;30458 -1;30588 -1;20824 -1;20894 -1;30\
    520 -1;30660 -1;30521 -1;30661 -1;36865 -1;36920 -1;34929 -1;35048 -1;37252 -1;37330 -1;37262 \
    -1;37340 -1;37547 -1;37578 -1;35686 -1;35777 -1;37603 -1;37654 -1;37604 -1;37655 -1;37732 -1;3\
    7797 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08352 B09792.154;18860 B09792.215;19260 B09792.163;25867 B09792.191;26318 B09792.164;25876 B09\
    792.205;26328 B09792.165;30458 B09792.192;30588 B09792.166;20824 B09792.212;20894 B09792.167;3\
    0520 B09792.193;30660 B09792.168;30521 B09792.206;30661 B09792.169;36865 B09792.194;36920 B097\
    92.170;34929 B09792.216;35048 B09792.179;37252 B09792.199;37330 B09792.180;37262 B09792.209;37\
    340 B09792.181;37547 B09792.200;37578 B09792.182;35686 B09792.214;35777 B09792.183;37603 B0979\
    2.201;37654 B09792.184;37604 B09792.210;37655 B09792.185;37732 B09792.202;37797 B09792.186"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08350 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-255867) 33554432, degreeTerms% "08350 1;08351 -\
    1;28082 -1;32531 -1;28663 -1;32717 -1;28693 -1;32751 -1;29913 -1;33841 -1;34907 -1;35006 -1;37\
    093 -1;37141 -1;37098 -1;37151 -1;37497 -1;37519 -1;34929 -1;35048 -1;37252 -1;37330 -1;37262 \
    -1;37340 -1;37547 -1;37578 -1;35686 -1;35777 -1;37603 -1;37654 -1;37604 -1;37655 -1;37732 -1;3\
    7797 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08351 B09792.154;28082 B09792.217;32531 B09792.171;28663 B09792.195;32717 B09792.172;28693 B09\
    792.207;32751 B09792.173;29913 B09792.196;33841 B09792.174;34907 B09792.213;35006 B09792.175;3\
    7093 B09792.222;37141 B09792.176;37098 B09792.208;37151 B09792.177;37497 B09792.223;37519 B097\
    92.178;34929 B09792.216;35048 B09792.179;37252 B09792.199;37330 B09792.180;37262 B09792.209;37\
    340 B09792.181;37547 B09792.200;37578 B09792.182;35686 B09792.214;35777 B09792.183;37603 B0979\
    2.201;37654 B09792.184;37604 B09792.210;37655 B09792.185;37732 B09792.202;37797 B09792.186"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08357 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (499955) 33554432, degreeTerms% "08357 1;0836\
    3 -1;17701 -1;19147 -1;19156 -1;20860 -1;19235 -1;26220 -1;26239 -1;30369 -1;19269 -1;2632\
    0 -1;26330 -1;30589 -1;20900 -1;30671 -1;30680 -1;36921 -1;32530 -1;32716 -1;32750 -1;3384\
    0 -1;35019 -1;37142 -1;37152 -1;37520 -1;35061 -1;37331 -1;37341 -1;37579 -1;35792 -1;3766\
    7 -1;37676 -1;37798 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08363 B09792.154;17701 B09792.155;19147 B09792.156;19156 B09792.157;20860 B09792.158;19235 B09\
    792.159;26220 B09792.160;26239 B09792.161;30369 B09792.162;19269 B09792.163;26320 B09792.164;2\
    6330 B09792.165;30589 B09792.166;20900 B09792.167;30671 B09792.168;30680 B09792.169;36921 B097\
    92.170;32530 B09792.171;32716 B09792.172;32750 B09792.173;33840 B09792.174;35019 B09792.175;37\
    142 B09792.176;37152 B09792.177;37520 B09792.178;35061 B09792.179;37331 B09792.180;37341 B0979\
    2.181;37579 B09792.182;35792 B09792.183;37667 B09792.184;37676 B09792.185;37798 B09792.186"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08357 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-442361) 16777216, degreeTerms% "08357 1;08362 -\
    1;18473 -1;19147 -1;20369 -1;20860 -1;25786 -1;26220 -1;28928 -1;30369 -1;25868 -1;26320 -1;30\
    459 -1;30589 -1;30532 -1;30671 -1;36866 -1;36921 -1;28661 -1;32716 -1;29912 -1;33840 -1;37094 \
    -1;37142 -1;37498 -1;37520 -1;37253 -1;37331 -1;37548 -1;37579 -1;37616 -1;37667 -1;37733 -1;3\
    7798 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08362 B09792.154;18473 B09792.187;19147 B09792.156;20369 B09792.188;20860 B09792.158;25786 B09\
    792.189;26220 B09792.160;28928 B09792.190;30369 B09792.162;25868 B09792.191;26320 B09792.164;3\
    0459 B09792.192;30589 B09792.166;30532 B09792.193;30671 B09792.168;36866 B09792.194;36921 B097\
    92.170;28661 B09792.195;32716 B09792.172;29912 B09792.196;33840 B09792.174;37094 B09792.222;37\
    142 B09792.176;37498 B09792.223;37520 B09792.178;37253 B09792.199;37331 B09792.180;37548 B0979\
    2.200;37579 B09792.182;37616 B09792.201;37667 B09792.184;37733 B09792.202;37798 B09792.186"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08357 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (85457) 33554432, degreeTerms% "08357 1;0836\
    1 -1;18499 -1;19156 -1;20369 -1;20860 -1;25803 -1;26239 -1;28928 -1;30369 -1;25877 -1;2633\
    0 -1;30459 -1;30589 -1;30541 -1;30680 -1;36866 -1;36921 -1;28691 -1;32750 -1;29912 -1;3384\
    0 -1;37099 -1;37152 -1;37498 -1;37520 -1;37263 -1;37341 -1;37548 -1;37579 -1;37625 -1;3767\
    6 -1;37733 -1;37798 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08361 B09792.154;18499 B09792.203;19156 B09792.157;20369 B09792.188;20860 B09792.158;25803 B09\
    792.204;26239 B09792.161;28928 B09792.190;30369 B09792.162;25877 B09792.205;26330 B09792.165;3\
    0459 B09792.192;30589 B09792.166;30541 B09792.206;30680 B09792.169;36866 B09792.194;36921 B097\
    92.170;28691 B09792.207;32750 B09792.173;29912 B09792.196;33840 B09792.174;37099 B09792.208;37\
    152 B09792.177;37498 B09792.223;37520 B09792.178;37263 B09792.209;37341 B09792.181;37548 B0979\
    2.200;37579 B09792.182;37625 B09792.210;37676 B09792.185;37733 B09792.202;37798 B09792.186"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08357 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-2731967) 67108864, degreeTerms% "08357 1;08\
    360 -1;18848 -1;19235 -1;25786 -1;26220 -1;25803 -1;26239 -1;28928 -1;30369 -1;20832 -1;20\
    900 -1;30532 -1;30671 -1;30541 -1;30680 -1;36866 -1;36921 -1;34911 -1;35019 -1;37094 -1;37\
    142 -1;37099 -1;37152 -1;37498 -1;37520 -1;35693 -1;35792 -1;37616 -1;37667 -1;37625 -1;37\
    676 -1;37733 -1;37798 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08360 B09792.154;18848 B09792.211;19235 B09792.159;25786 B09792.189;26220 B09792.160;25803 B09\
    792.204;26239 B09792.161;28928 B09792.190;30369 B09792.162;20832 B09792.212;20900 B09792.167;3\
    0532 B09792.193;30671 B09792.168;30541 B09792.206;30680 B09792.169;36866 B09792.194;36921 B097\
    92.170;34911 B09792.213;35019 B09792.175;37094 B09792.222;37142 B09792.176;37099 B09792.208;37\
    152 B09792.177;37498 B09792.223;37520 B09792.178;35693 B09792.214;35792 B09792.183;37616 B0979\
    2.201;37667 B09792.184;37625 B09792.210;37676 B09792.185;37733 B09792.202;37798 B09792.186"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08357 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-3935321) 67108864, degreeTerms% "08357 1;08\
    359 -1;18867 -1;19269 -1;25868 -1;26320 -1;25877 -1;26330 -1;30459 -1;30589 -1;20832 -1;20\
    900 -1;30532 -1;30671 -1;30541 -1;30680 -1;36866 -1;36921 -1;34935 -1;35061 -1;37253 -1;37\
    331 -1;37263 -1;37341 -1;37548 -1;37579 -1;35693 -1;35792 -1;37616 -1;37667 -1;37625 -1;37\
    676 -1;37733 -1;37798 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08359 B09792.154;18867 B09792.215;19269 B09792.163;25868 B09792.191;26320 B09792.164;25877 B09\
    792.205;26330 B09792.165;30459 B09792.192;30589 B09792.166;20832 B09792.212;20900 B09792.167;3\
    0532 B09792.193;30671 B09792.168;30541 B09792.206;30680 B09792.169;36866 B09792.194;36921 B097\
    92.170;34935 B09792.216;35061 B09792.179;37253 B09792.199;37331 B09792.180;37263 B09792.209;37\
    341 B09792.181;37548 B09792.200;37579 B09792.182;35693 B09792.214;35792 B09792.183;37616 B0979\
    2.201;37667 B09792.184;37625 B09792.210;37676 B09792.185;37733 B09792.202;37798 B09792.186"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08357 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-43007) 1048576, degreeTerms% "08357 1;0835\
    8 -1;28080 -1;32530 -1;28661 -1;32716 -1;28691 -1;32750 -1;29912 -1;33840 -1;34911 -1;3501\
    9 -1;37094 -1;37142 -1;37099 -1;37152 -1;37498 -1;37520 -1;34935 -1;35061 -1;37253 -1;3733\
    1 -1;37263 -1;37341 -1;37548 -1;37579 -1;35693 -1;35792 -1;37616 -1;37667 -1;37625 -1;3767\
    6 -1;37733 -1;37798 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08358 B09792.154;28080 B09792.217;32530 B09792.171;28661 B09792.195;32716 B09792.172;28691 B09\
    792.207;32750 B09792.173;29912 B09792.196;33840 B09792.174;34911 B09792.213;35019 B09792.175;3\
    7094 B09792.222;37142 B09792.176;37099 B09792.208;37152 B09792.177;37498 B09792.223;37520 B097\
    92.178;34935 B09792.216;35061 B09792.179;37253 B09792.199;37331 B09792.180;37263 B09792.209;37\
    341 B09792.181;37548 B09792.200;37579 B09792.182;35693 B09792.214;35792 B09792.183;37616 B0979\
    2.201;37667 B09792.184;37625 B09792.210;37676 B09792.185;37733 B09792.202;37798 B09792.186"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03113 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (499035) 67108864, degreeTerms% "03113 1;03115 -\
    1;08370 -1;10423 -1;10647 -1;11491 -1;11020 -1;13836 -1;13975 -1;14336 -1;11162 -1;14707 -1;14\
    779 -1;15149 -1;11803 -1;15460 -1;15495 -1;15641 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03115 B09792.122;08370 B09792.151;10423 B09792.141;10647 B09792.148;11491 B09792.142;11020 B09\
    792.127;13836 B09792.128;13975 B09792.129;14336 B09792.130;11162 B09792.152;14707 B09792.145;1\
    4779 B09792.225;15149 B09792.226;11803 B09792.135;15460 B09792.136;15495 B09792.137;15641 B097\
    92.138"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03113 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (706765) 67108864, degreeTerms% "03113 1;03123 -\
    1;06665 -1;10423 -1;08075 -1;11491 -1;10421 -1;13836 -1;11490 -1;14336 -1;12883 -1;14707 -1;14\
    503 -1;15149 -1;14703 -1;15460 -1;15146 -1;15641 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03123 B09792.122;06665 B09792.139;08075 B09792.140;10421 B09792.124;11490 B09792.126;10423 B09\
    792.141;11491 B09792.142;13836 B09792.128;14336 B09792.130;12883 B09792.143;14503 B09792.144;1\
    4703 B09792.132;15146 B09792.134;14707 B09792.145;15149 B09792.226;15460 B09792.136;15641 B097\
    92.138"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03113 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (331507) 33554432, degreeTerms% "03113 1;03119 -\
    1;06776 -1;10647 -1;08075 -1;11491 -1;10645 -1;13975 -1;11490 -1;14336 -1;13013 -1;14779 -1;14\
    503 -1;15149 -1;14775 -1;15495 -1;15146 -1;15641 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03119 B09792.122;06776 B09792.147;08075 B09792.140;10645 B09792.125;11490 B09792.126;10647 B09\
    792.148;11491 B09792.142;13975 B09792.129;14336 B09792.130;13013 B09792.149;14503 B09792.144;1\
    4775 B09792.133;15146 B09792.134;14779 B09792.225;15149 B09792.226;15495 B09792.137;15641 B097\
    92.138"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03113 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (1131287) 67108864, degreeTerms% "03113 1;03116 \
    -1;08367 -1;11020 -1;10421 -1;13836 -1;10645 -1;13975 -1;11490 -1;14336 -1;11160 -1;11803 -1;1\
    4703 -1;15460 -1;14775 -1;15495 -1;15146 -1;15641 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03116 B09792.122;08367 B09792.123;10421 B09792.124;10645 B09792.125;11490 B09792.126;11020 B09\
    792.127;13836 B09792.128;13975 B09792.129;14336 B09792.130;11160 B09792.131;14703 B09792.132;1\
    4775 B09792.133;15146 B09792.134;11803 B09792.135;15460 B09792.136;15495 B09792.137;15641 B097\
    92.138"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03113 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-654003) 33554432, degreeTerms% "03113 1;03114 \
    -1;09171 -1;11162 -1;12883 -1;14707 -1;13013 -1;14779 -1;14503 -1;15149 -1;11160 -1;11803 -1;1\
    4703 -1;15460 -1;14775 -1;15495 -1;15146 -1;15641 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03114 B09792.122;09171 B09792.153;12883 B09792.143;13013 B09792.149;14503 B09792.144;11160 B09\
    792.131;14703 B09792.132;14775 B09792.133;15146 B09792.134;11162 B09792.152;14707 B09792.145;1\
    4779 B09792.225;15149 B09792.226;11803 B09792.135;15460 B09792.136;15495 B09792.137;15641 B097\
    92.138"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09888
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09904


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08364 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-832701) 16777216, degreeTerms% "08364 1;08370 -\
    1;17702 -1;19148 -1;19160 -1;20861 -1;19236 -1;26221 -1;26243 -1;30370 -1;19273 -1;26322 -1;26\
    336 -1;30592 -1;20901 -1;30672 -1;30682 -1;36926 -1;32525 -1;32710 -1;32747 -1;33833 -1;35027 \
    -1;37146 -1;37158 -1;37525 -1;35071 -1;37336 -1;37348 -1;37585 -1;35801 -1;37671 -1;37680 -1;3\
    7799 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08370 B09792.154;17702 B09792.155;19148 B09792.156;19160 B09792.157;20861 B09792.158;19236 B09\
    792.159;26221 B09792.160;26243 B09792.161;30370 B09792.162;19273 B09792.163;26322 B09792.164;2\
    6336 B09792.165;30592 B09792.166;20901 B09792.167;30672 B09792.168;30682 B09792.169;36926 B097\
    92.170;32525 B09792.171;32710 B09792.172;32747 B09792.173;33833 B09792.174;35027 B09792.175;37\
    146 B09792.176;37158 B09792.177;37525 B09792.178;35071 B09792.179;37336 B09792.180;37348 B0979\
    2.181;37585 B09792.182;35801 B09792.183;37671 B09792.184;37680 B09792.185;37799 B09792.186"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08364 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (1471213) 67108864, degreeTerms% "08364 1;08369 -\
    1;18468 -1;19148 -1;20363 -1;20861 -1;25787 -1;26221 -1;28920 -1;30370 -1;25870 -1;26322 -1;30\
    461 -1;30592 -1;30533 -1;30672 -1;36871 -1;36926 -1;28655 -1;32710 -1;29906 -1;33833 -1;37093 \
    -1;37146 -1;37497 -1;37525 -1;37258 -1;37336 -1;37554 -1;37585 -1;37620 -1;37671 -1;37734 -1;3\
    7799 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08369 B09792.154;18468 B09792.187;19148 B09792.156;20363 B09792.188;20861 B09792.158;25787 B09\
    792.189;26221 B09792.160;28920 B09792.190;30370 B09792.162;25870 B09792.191;26322 B09792.164;3\
    0461 B09792.192;30592 B09792.166;30533 B09792.193;30672 B09792.168;36871 B09792.194;36926 B097\
    92.170;28655 B09792.195;32710 B09792.172;29906 B09792.196;33833 B09792.174;37093 B09792.197;37\
    146 B09792.176;37497 B09792.198;37525 B09792.178;37258 B09792.199;37336 B09792.180;37554 B0979\
    2.200;37585 B09792.182;37620 B09792.201;37671 B09792.184;37734 B09792.202;37799 B09792.186"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08364 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-334437) 16777216, degreeTerms% "08364 1;08368 -\
    1;18500 -1;19160 -1;20363 -1;20861 -1;25807 -1;26243 -1;28920 -1;30370 -1;25883 -1;26336 -1;30\
    461 -1;30592 -1;30544 -1;30682 -1;36871 -1;36926 -1;28689 -1;32747 -1;29906 -1;33833 -1;37105 \
    -1;37158 -1;37497 -1;37525 -1;37270 -1;37348 -1;37554 -1;37585 -1;37629 -1;37680 -1;37734 -1;3\
    7799 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08368 B09792.154;18500 B09792.203;19160 B09792.157;20363 B09792.188;20861 B09792.158;25807 B09\
    792.204;26243 B09792.161;28920 B09792.190;30370 B09792.162;25883 B09792.205;26336 B09792.165;3\
    0461 B09792.192;30592 B09792.166;30544 B09792.206;30682 B09792.169;36871 B09792.194;36926 B097\
    92.170;28689 B09792.207;32747 B09792.173;29906 B09792.196;33833 B09792.174;37105 B09792.208;37\
    158 B09792.177;37497 B09792.198;37525 B09792.178;37270 B09792.209;37348 B09792.181;37554 B0979\
    2.200;37585 B09792.182;37629 B09792.210;37680 B09792.185;37734 B09792.202;37799 B09792.186"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08364 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1902667) 16777216, degreeTerms% "08364 1;08\
    367 -1;18849 -1;19236 -1;25787 -1;26221 -1;25807 -1;26243 -1;28920 -1;30370 -1;20833 -1;20\
    901 -1;30533 -1;30672 -1;30544 -1;30682 -1;36871 -1;36926 -1;34918 -1;35027 -1;37093 -1;37\
    146 -1;37105 -1;37158 -1;37497 -1;37525 -1;35702 -1;35801 -1;37620 -1;37671 -1;37629 -1;37\
    680 -1;37734 -1;37799 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08367 B09792.154;18849 B09792.211;19236 B09792.159;25787 B09792.189;26221 B09792.160;25807 B09\
    792.204;26243 B09792.161;28920 B09792.190;30370 B09792.162;20833 B09792.212;20901 B09792.167;3\
    0533 B09792.193;30672 B09792.168;30544 B09792.206;30682 B09792.169;36871 B09792.194;36926 B097\
    92.170;34918 B09792.213;35027 B09792.175;37093 B09792.197;37146 B09792.176;37105 B09792.208;37\
    158 B09792.177;37497 B09792.198;37525 B09792.178;35702 B09792.214;35801 B09792.183;37620 B0979\
    2.201;37671 B09792.184;37629 B09792.210;37680 B09792.185;37734 B09792.202;37799 B09792.186"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08364 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (2844943) 67108864, degreeTerms% "08364 1;08366 -\
    1;18871 -1;19273 -1;25870 -1;26322 -1;25883 -1;26336 -1;30461 -1;30592 -1;20833 -1;20901 -1;30\
    533 -1;30672 -1;30544 -1;30682 -1;36871 -1;36926 -1;34945 -1;35071 -1;37258 -1;37336 -1;37270 \
    -1;37348 -1;37554 -1;37585 -1;35702 -1;35801 -1;37620 -1;37671 -1;37629 -1;37680 -1;37734 -1;3\
    7799 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08366 B09792.154;18871 B09792.215;19273 B09792.163;25870 B09792.191;26322 B09792.164;25883 B09\
    792.205;26336 B09792.165;30461 B09792.192;30592 B09792.166;20833 B09792.212;20901 B09792.167;3\
    0533 B09792.193;30672 B09792.168;30544 B09792.206;30682 B09792.169;36871 B09792.194;36926 B097\
    92.170;34945 B09792.216;35071 B09792.179;37258 B09792.199;37336 B09792.180;37270 B09792.209;37\
    348 B09792.181;37554 B09792.200;37585 B09792.182;35702 B09792.214;35801 B09792.183;37620 B0979\
    2.201;37671 B09792.184;37629 B09792.210;37680 B09792.185;37734 B09792.202;37799 B09792.186"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08364 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (55033) 33554432, degreeTerms% "08364 1;0836\
    5 -1;28075 -1;32525 -1;28655 -1;32710 -1;28689 -1;32747 -1;29906 -1;33833 -1;34918 -1;3502\
    7 -1;37093 -1;37146 -1;37105 -1;37158 -1;37497 -1;37525 -1;34945 -1;35071 -1;37258 -1;3733\
    6 -1;37270 -1;37348 -1;37554 -1;37585 -1;35702 -1;35801 -1;37620 -1;37671 -1;37629 -1;3768\
    0 -1;37734 -1;37799 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08365 B09792.154;28075 B09792.217;32525 B09792.171;28655 B09792.195;32710 B09792.172;28689 B09\
    792.207;32747 B09792.173;29906 B09792.196;33833 B09792.174;34918 B09792.213;35027 B09792.175;3\
    7093 B09792.197;37146 B09792.176;37105 B09792.208;37158 B09792.177;37497 B09792.198;37525 B097\
    92.178;34945 B09792.216;35071 B09792.179;37258 B09792.199;37336 B09792.180;37270 B09792.209;37\
    348 B09792.181;37554 B09792.200;37585 B09792.182;35702 B09792.214;35801 B09792.183;37620 B0979\
    2.201;37671 B09792.184;37629 B09792.210;37680 B09792.185;37734 B09792.202;37799 B09792.186"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03132 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-753249) 33554432, degreeTerms% "03132 1;03135 -\
    1;08377 -1;10430 -1;10654 -1;11497 -1;11039 -1;13850 -1;13982 -1;14342 -1;11141 -1;14693 -1;14\
    765 -1;15142 -1;11814 -1;15467 -1;15505 -1;15648 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03135 B09792.122;08377 B09792.123;10430 B09792.124;10654 B09792.125;11497 B09792.126;11039 B09\
    792.127;13850 B09792.128;13982 B09792.129;14342 B09792.130;11141 B09792.131;14693 B09792.132;1\
    4765 B09792.133;15142 B09792.134;11814 B09792.135;15467 B09792.136;15505 B09792.137;15648 B097\
    92.138"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03132 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-846533) 33554432, degreeTerms% "03132 1;03144 -\
    1;06672 -1;10430 -1;08082 -1;11497 -1;10484 -1;13850 -1;11541 -1;14342 -1;12839 -1;14693 -1;14\
    499 -1;15142 -1;14735 -1;15467 -1;15205 -1;15648 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03144 B09792.122;06672 B09792.139;08082 B09792.140;10430 B09792.124;11497 B09792.126;10484 B09\
    792.141;11541 B09792.142;13850 B09792.128;14342 B09792.130;12839 B09792.143;14499 B09792.227;1\
    4693 B09792.132;15142 B09792.134;14735 B09792.145;15205 B09792.226;15467 B09792.136;15648 B097\
    92.138"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03132 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1443735) 67108864, degreeTerms% "03132 1;03139 \
    -1;06783 -1;10654 -1;08082 -1;11497 -1;10715 -1;13982 -1;11541 -1;14342 -1;12975 -1;14765 -1;1\
    4499 -1;15142 -1;14863 -1;15505 -1;15205 -1;15648 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03139 B09792.122;06783 B09792.147;08082 B09792.140;10654 B09792.125;11497 B09792.126;10715 B09\
    792.148;11541 B09792.142;13982 B09792.129;14342 B09792.130;12975 B09792.149;14499 B09792.227;1\
    4765 B09792.133;15142 B09792.134;14863 B09792.150;15205 B09792.226;15505 B09792.137;15648 B097\
    92.138"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03132 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-3815845) 67108864, degreeTerms% "03132 1;03134 \
    -1;08448 -1;11039 -1;10484 -1;13850 -1;10715 -1;13982 -1;11541 -1;14342 -1;11220 -1;11814 -1;1\
    4735 -1;15467 -1;14863 -1;15505 -1;15205 -1;15648 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03134 B09792.122;08448 B09792.151;10484 B09792.141;10715 B09792.148;11541 B09792.142;11039 B09\
    792.127;13850 B09792.128;13982 B09792.129;14342 B09792.130;11220 B09792.152;14735 B09792.145;1\
    4863 B09792.150;15205 B09792.226;11814 B09792.135;15467 B09792.136;15505 B09792.137;15648 B097\
    92.138"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03132 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-364301) 67108864, degreeTerms% "03132 1;03133 \
    -1;09116 -1;11141 -1;12839 -1;14693 -1;12975 -1;14765 -1;14499 -1;15142 -1;11220 -1;11814 -1;1\
    4735 -1;15467 -1;14863 -1;15505 -1;15205 -1;15648 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03133 B09792.122;09116 B09792.153;12839 B09792.143;12975 B09792.149;14499 B09792.227;11141 B09\
    792.131;14693 B09792.132;14765 B09792.133;15142 B09792.134;11220 B09792.152;14735 B09792.145;1\
    4863 B09792.150;15205 B09792.226;11814 B09792.135;15467 B09792.136;15505 B09792.137;15648 B097\
    92.138"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08371 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (2999661) 67108864, degreeTerms% "08371 1;08\
    377 -1;17703 -1;19149 -1;19161 -1;20862 -1;19239 -1;26222 -1;26245 -1;30371 -1;19270 -1;26\
    321 -1;26334 -1;30591 -1;20903 -1;30675 -1;30684 -1;36927 -1;32526 -1;32711 -1;32748 -1;33\
    834 -1;35029 -1;37147 -1;37159 -1;37526 -1;35069 -1;37335 -1;37347 -1;37584 -1;35804 -1;37\
    673 -1;37682 -1;37800 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08377 B09792.154;17703 B09792.155;19149 B09792.156;19161 B09792.157;20862 B09792.158;19239 B09\
    792.159;26222 B09792.160;26245 B09792.161;30371 B09792.162;19270 B09792.163;26321 B09792.164;2\
    6334 B09792.165;30591 B09792.166;20903 B09792.167;30675 B09792.168;30684 B09792.169;36927 B097\
    92.170;32526 B09792.171;32711 B09792.172;32748 B09792.173;33834 B09792.174;35029 B09792.175;37\
    147 B09792.176;37159 B09792.177;37526 B09792.178;35069 B09792.179;37335 B09792.180;37347 B0979\
    2.181;37584 B09792.182;35804 B09792.183;37673 B09792.184;37682 B09792.185;37800 B09792.186"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08371 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-141383) 67108864, degreeTerms% "08371 1;08\
    376 -1;18469 -1;19149 -1;20364 -1;20862 -1;25788 -1;26222 -1;28922 -1;30371 -1;25869 -1;26\
    321 -1;30460 -1;30591 -1;30536 -1;30675 -1;36872 -1;36927 -1;28657 -1;32711 -1;29907 -1;33\
    834 -1;37094 -1;37147 -1;37498 -1;37526 -1;37257 -1;37335 -1;37553 -1;37584 -1;37622 -1;37\
    673 -1;37735 -1;37800 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08376 B09792.154;18469 B09792.187;19149 B09792.156;20364 B09792.188;20862 B09792.158;25788 B09\
    792.189;26222 B09792.160;28922 B09792.190;30371 B09792.162;25869 B09792.191;26321 B09792.164;3\
    0460 B09792.192;30591 B09792.166;30536 B09792.193;30675 B09792.168;36872 B09792.194;36927 B097\
    92.170;28657 B09792.195;32711 B09792.172;29907 B09792.196;33834 B09792.174;37094 B09792.197;37\
    147 B09792.176;37498 B09792.198;37526 B09792.178;37257 B09792.199;37335 B09792.180;37553 B0979\
    2.200;37584 B09792.182;37622 B09792.201;37673 B09792.184;37735 B09792.202;37800 B09792.186"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08371 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-2123463) 67108864, degreeTerms% "08371 1;0\
    8375 -1;18501 -1;19161 -1;20364 -1;20862 -1;25809 -1;26245 -1;28922 -1;30371 -1;25881 -1;2\
    6334 -1;30460 -1;30591 -1;30547 -1;30684 -1;36872 -1;36927 -1;28690 -1;32748 -1;29907 -1;3\
    3834 -1;37106 -1;37159 -1;37498 -1;37526 -1;37269 -1;37347 -1;37553 -1;37584 -1;37631 -1;3\
    7682 -1;37735 -1;37800 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08375 B09792.154;18501 B09792.203;19161 B09792.157;20364 B09792.188;20862 B09792.158;25809 B09\
    792.204;26245 B09792.161;28922 B09792.190;30371 B09792.162;25881 B09792.205;26334 B09792.165;3\
    0460 B09792.192;30591 B09792.166;30547 B09792.206;30684 B09792.169;36872 B09792.194;36927 B097\
    92.170;28690 B09792.207;32748 B09792.173;29907 B09792.196;33834 B09792.174;37106 B09792.208;37\
    159 B09792.177;37498 B09792.198;37526 B09792.178;37269 B09792.209;37347 B09792.181;37553 B0979\
    2.200;37584 B09792.182;37631 B09792.210;37682 B09792.185;37735 B09792.202;37800 B09792.186"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08371 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-68403) 524288, degreeTerms% "08371 1;0837\
    4 -1;18852 -1;19239 -1;25788 -1;26222 -1;25809 -1;26245 -1;28922 -1;30371 -1;20836 -1;2090\
    3 -1;30536 -1;30675 -1;30547 -1;30684 -1;36872 -1;36927 -1;34920 -1;35029 -1;37094 -1;3714\
    7 -1;37106 -1;37159 -1;37498 -1;37526 -1;35705 -1;35804 -1;37622 -1;37673 -1;37631 -1;3768\
    2 -1;37735 -1;37800 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08374 B09792.154;18852 B09792.211;19239 B09792.159;25788 B09792.189;26222 B09792.160;25809 B09\
    792.204;26245 B09792.161;28922 B09792.190;30371 B09792.162;20836 B09792.212;20903 B09792.167;3\
    0536 B09792.193;30675 B09792.168;30547 B09792.206;30684 B09792.169;36872 B09792.194;36927 B097\
    92.170;34920 B09792.213;35029 B09792.175;37094 B09792.197;37147 B09792.176;37106 B09792.208;37\
    159 B09792.177;37498 B09792.198;37526 B09792.178;35705 B09792.214;35804 B09792.183;37622 B0979\
    2.201;37673 B09792.184;37631 B09792.210;37682 B09792.185;37735 B09792.202;37800 B09792.186"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08371 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (107433) 67108864, degreeTerms% "08371 1;08373 -\
    1;18868 -1;19270 -1;25869 -1;26321 -1;25881 -1;26334 -1;30460 -1;30591 -1;20836 -1;20903 -1;30\
    536 -1;30675 -1;30547 -1;30684 -1;36872 -1;36927 -1;34943 -1;35069 -1;37257 -1;37335 -1;37269 \
    -1;37347 -1;37553 -1;37584 -1;35705 -1;35804 -1;37622 -1;37673 -1;37631 -1;37682 -1;37735 -1;3\
    7800 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08373 B09792.154;18868 B09792.215;19270 B09792.163;25869 B09792.191;26321 B09792.164;25881 B09\
    792.205;26334 B09792.165;30460 B09792.192;30591 B09792.166;20836 B09792.212;20903 B09792.167;3\
    0536 B09792.193;30675 B09792.168;30547 B09792.206;30684 B09792.169;36872 B09792.194;36927 B097\
    92.170;34943 B09792.216;35069 B09792.179;37257 B09792.199;37335 B09792.180;37269 B09792.209;37\
    347 B09792.181;37553 B09792.200;37584 B09792.182;35705 B09792.214;35804 B09792.183;37622 B0979\
    2.201;37673 B09792.184;37631 B09792.210;37682 B09792.185;37735 B09792.202;37800 B09792.186"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09904
end
end

/- ENReplay.Batches.Degree.B0155 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows09920


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08371 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1980613) 33554432, degreeTerms% "08371 1;08\
    372 -1;28076 -1;32526 -1;28657 -1;32711 -1;28690 -1;32748 -1;29907 -1;33834 -1;34920 -1;35\
    029 -1;37094 -1;37147 -1;37106 -1;37159 -1;37498 -1;37526 -1;34943 -1;35069 -1;37257 -1;37\
    335 -1;37269 -1;37347 -1;37553 -1;37584 -1;35705 -1;35804 -1;37622 -1;37673 -1;37631 -1;37\
    682 -1;37735 -1;37800 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08372 B09792.154;28076 B09792.217;32526 B09792.171;28657 B09792.195;32711 B09792.172;28690 B09\
    792.207;32748 B09792.173;29907 B09792.196;33834 B09792.174;34920 B09792.213;35029 B09792.175;3\
    7094 B09792.197;37147 B09792.176;37106 B09792.208;37159 B09792.177;37498 B09792.198;37526 B097\
    92.178;34943 B09792.216;35069 B09792.179;37257 B09792.199;37335 B09792.180;37269 B09792.209;37\
    347 B09792.181;37553 B09792.200;37584 B09792.182;35705 B09792.214;35804 B09792.183;37622 B0979\
    2.201;37673 B09792.184;37631 B09792.210;37682 B09792.185;37735 B09792.202;37800 B09792.186"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03166 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-788693) 16777216, degreeTerms% "03166 1;03168 -\
    1;08384 -1;10465 -1;10500 -1;11509 -1;11025 -1;13864 -1;13863 -1;14353 -1;11169 -1;14718 -1;14\
    751 -1;15173 -1;11808 -1;15480 -1;15479 -1;15660 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03168 B09792.122;08384 B09792.228;10500 B09792.141;10465 B09792.148;11509 B09792.229;11025 B09\
    792.127;13863 B09792.128;13864 B09792.230;14353 B09792.130;11169 B09792.231;14751 B09792.224;1\
    4718 B09792.150;15173 B09792.232;11808 B09792.135;15479 B09792.219;15480 B09792.233;15660 B097\
    92.138"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03166 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2299073) 33554432, degreeTerms% "03166 1;03172 \
    -1;06693 -1;10465 -1;08092 -1;11509 -1;10498 -1;13864 -1;11508 -1;14353 -1;12918 -1;14718 -1;1\
    4517 -1;15173 -1;14747 -1;15480 -1;15170 -1;15660 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03172 B09792.122;06693 B09792.234;08092 B09792.140;10498 B09792.125;11508 B09792.126;10465 B09\
    792.148;11509 B09792.229;13864 B09792.230;14353 B09792.130;12918 B09792.235;14517 B09792.144;1\
    4747 B09792.133;15170 B09792.134;14718 B09792.150;15173 B09792.232;15480 B09792.233;15660 B097\
    92.138"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03166 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-781087) 33554432, degreeTerms% "03166 1;03173 -\
    1;06692 -1;10500 -1;08092 -1;11509 -1;10463 -1;13863 -1;11508 -1;14353 -1;12917 -1;14751 -1;14\
    517 -1;15173 -1;14714 -1;15479 -1;15170 -1;15660 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03173 B09792.236;06692 B09792.139;08092 B09792.140;10463 B09792.124;11508 B09792.126;10500 B09\
    792.141;11509 B09792.229;13863 B09792.128;14353 B09792.130;12917 B09792.143;14517 B09792.144;1\
    4714 B09792.132;15170 B09792.134;14751 B09792.224;15173 B09792.232;15479 B09792.219;15660 B097\
    92.138"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03166 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1341475) 33554432, degreeTerms% "03166 1;03169 \
    -1;08381 -1;11025 -1;10498 -1;13864 -1;10463 -1;13863 -1;11508 -1;14353 -1;11167 -1;11808 -1;1\
    4747 -1;15480 -1;14714 -1;15479 -1;15170 -1;15660 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03169 B09792.122;08381 B09792.123;10463 B09792.124;10498 B09792.125;11508 B09792.126;11025 B09\
    792.127;13863 B09792.128;13864 B09792.230;14353 B09792.130;11167 B09792.131;14714 B09792.132;1\
    4747 B09792.133;15170 B09792.134;11808 B09792.135;15479 B09792.219;15480 B09792.233;15660 B097\
    92.138"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03166 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1124071) 33554432, degreeTerms% "03166 1;03167 \
    -1;09176 -1;11169 -1;12918 -1;14718 -1;12917 -1;14751 -1;14517 -1;15173 -1;11167 -1;11808 -1;1\
    4747 -1;15480 -1;14714 -1;15479 -1;15170 -1;15660 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03167 B09792.122;09176 B09792.153;12917 B09792.143;12918 B09792.235;14517 B09792.144;11167 B09\
    792.131;14714 B09792.132;14747 B09792.133;15170 B09792.134;11169 B09792.231;14751 B09792.224;1\
    4718 B09792.150;15173 B09792.232;11808 B09792.135;15479 B09792.219;15480 B09792.233;15660 B097\
    92.138"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08378 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-990525) 33554432, degreeTerms% "08378 1;08384 -\
    1;17704 -1;19151 -1;19157 -1;20863 -1;19237 -1;26224 -1;26240 -1;30372 -1;19274 -1;26326 -1;26\
    332 -1;30595 -1;20902 -1;30674 -1;30681 -1;36928 -1;32528 -1;32713 -1;32731 -1;33837 -1;35028 \
    -1;37148 -1;37156 -1;37527 -1;35072 -1;37338 -1;37346 -1;37587 -1;35802 -1;37672 -1;37679 -1;3\
    7801 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08384 B09792.154;17704 B09792.155;19151 B09792.156;19157 B09792.157;20863 B09792.158;19237 B09\
    792.159;26224 B09792.160;26240 B09792.161;30372 B09792.162;19274 B09792.163;26326 B09792.164;2\
    6332 B09792.165;30595 B09792.166;20902 B09792.167;30674 B09792.168;30681 B09792.169;36928 B097\
    92.170;32528 B09792.171;32713 B09792.172;32731 B09792.173;33837 B09792.174;35028 B09792.175;37\
    148 B09792.176;37156 B09792.177;37527 B09792.178;35072 B09792.179;37338 B09792.180;37346 B0979\
    2.181;37587 B09792.182;35802 B09792.183;37672 B09792.184;37679 B09792.185;37801 B09792.186"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08378 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (780855) 67108864, degreeTerms% "08378 1;0838\
    3 -1;18474 -1;19151 -1;20366 -1;20863 -1;25790 -1;26224 -1;28924 -1;30372 -1;25874 -1;2632\
    6 -1;30463 -1;30595 -1;30535 -1;30674 -1;36873 -1;36928 -1;28659 -1;32713 -1;29910 -1;3383\
    7 -1;37095 -1;37148 -1;37500 -1;37527 -1;37260 -1;37338 -1;37556 -1;37587 -1;37621 -1;3767\
    2 -1;37736 -1;37801 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08383 B09792.154;18474 B09792.187;19151 B09792.156;20366 B09792.188;20863 B09792.158;25790 B09\
    792.189;26224 B09792.160;28924 B09792.190;30372 B09792.162;25874 B09792.191;26326 B09792.164;3\
    0463 B09792.192;30595 B09792.166;30535 B09792.193;30674 B09792.168;36873 B09792.194;36928 B097\
    92.170;28659 B09792.195;32713 B09792.172;29910 B09792.196;33837 B09792.174;37095 B09792.197;37\
    148 B09792.176;37500 B09792.198;37527 B09792.178;37260 B09792.199;37338 B09792.180;37556 B0979\
    2.200;37587 B09792.182;37621 B09792.201;37672 B09792.184;37736 B09792.202;37801 B09792.186"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08378 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (643133) 33554432, degreeTerms% "08378 1;0838\
    2 -1;18479 -1;19157 -1;20366 -1;20863 -1;25804 -1;26240 -1;28924 -1;30372 -1;25879 -1;2633\
    2 -1;30463 -1;30595 -1;30542 -1;30681 -1;36873 -1;36928 -1;28667 -1;32731 -1;29910 -1;3383\
    7 -1;37103 -1;37156 -1;37500 -1;37527 -1;37268 -1;37346 -1;37556 -1;37587 -1;37628 -1;3767\
    9 -1;37736 -1;37801 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08382 B09792.154;18479 B09792.203;19157 B09792.157;20366 B09792.188;20863 B09792.158;25804 B09\
    792.204;26240 B09792.161;28924 B09792.190;30372 B09792.162;25879 B09792.205;26332 B09792.165;3\
    0463 B09792.192;30595 B09792.166;30542 B09792.206;30681 B09792.169;36873 B09792.194;36928 B097\
    92.170;28667 B09792.207;32731 B09792.173;29910 B09792.196;33837 B09792.174;37103 B09792.208;37\
    156 B09792.177;37500 B09792.198;37527 B09792.178;37268 B09792.209;37346 B09792.181;37556 B0979\
    2.200;37587 B09792.182;37628 B09792.210;37679 B09792.185;37736 B09792.202;37801 B09792.186"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08378 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-6540531) 67108864, degreeTerms% "08378 1;08\
    381 -1;18850 -1;19237 -1;25790 -1;26224 -1;25804 -1;26240 -1;28924 -1;30372 -1;20834 -1;20\
    902 -1;30535 -1;30674 -1;30542 -1;30681 -1;36873 -1;36928 -1;34919 -1;35028 -1;37095 -1;37\
    148 -1;37103 -1;37156 -1;37500 -1;37527 -1;35703 -1;35802 -1;37621 -1;37672 -1;37628 -1;37\
    679 -1;37736 -1;37801 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08381 B09792.154;18850 B09792.211;19237 B09792.159;25790 B09792.189;26224 B09792.160;25804 B09\
    792.204;26240 B09792.161;28924 B09792.190;30372 B09792.162;20834 B09792.212;20902 B09792.167;3\
    0535 B09792.193;30674 B09792.168;30542 B09792.206;30681 B09792.169;36873 B09792.194;36928 B097\
    92.170;34919 B09792.213;35028 B09792.175;37095 B09792.197;37148 B09792.176;37103 B09792.208;37\
    156 B09792.177;37500 B09792.198;37527 B09792.178;35703 B09792.214;35802 B09792.183;37621 B0979\
    2.201;37672 B09792.184;37628 B09792.210;37679 B09792.185;37736 B09792.202;37801 B09792.186"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08378 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (1157691) 33554432, degreeTerms% "08378 1;08\
    380 -1;18872 -1;19274 -1;25874 -1;26326 -1;25879 -1;26332 -1;30463 -1;30595 -1;20834 -1;20\
    902 -1;30535 -1;30674 -1;30542 -1;30681 -1;36873 -1;36928 -1;34946 -1;35072 -1;37260 -1;37\
    338 -1;37268 -1;37346 -1;37556 -1;37587 -1;35703 -1;35802 -1;37621 -1;37672 -1;37628 -1;37\
    679 -1;37736 -1;37801 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08380 B09792.154;18872 B09792.215;19274 B09792.163;25874 B09792.191;26326 B09792.164;25879 B09\
    792.205;26332 B09792.165;30463 B09792.192;30595 B09792.166;20834 B09792.212;20902 B09792.167;3\
    0535 B09792.193;30674 B09792.168;30542 B09792.206;30681 B09792.169;36873 B09792.194;36928 B097\
    92.170;34946 B09792.216;35072 B09792.179;37260 B09792.199;37338 B09792.180;37268 B09792.209;37\
    346 B09792.181;37556 B09792.200;37587 B09792.182;35703 B09792.214;35802 B09792.183;37621 B0979\
    2.201;37672 B09792.184;37628 B09792.210;37679 B09792.185;37736 B09792.202;37801 B09792.186"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08378 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-866965) 67108864, degreeTerms% "08378 1;08\
    379 -1;28078 -1;32528 -1;28659 -1;32713 -1;28667 -1;32731 -1;29910 -1;33837 -1;34919 -1;35\
    028 -1;37095 -1;37148 -1;37103 -1;37156 -1;37500 -1;37527 -1;34946 -1;35072 -1;37260 -1;37\
    338 -1;37268 -1;37346 -1;37556 -1;37587 -1;35703 -1;35802 -1;37621 -1;37672 -1;37628 -1;37\
    679 -1;37736 -1;37801 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08379 B09792.154;28078 B09792.217;32528 B09792.171;28659 B09792.195;32713 B09792.172;28667 B09\
    792.207;32731 B09792.173;29910 B09792.196;33837 B09792.174;34919 B09792.213;35028 B09792.175;3\
    7095 B09792.197;37148 B09792.176;37103 B09792.208;37156 B09792.177;37500 B09792.198;37527 B097\
    92.178;34946 B09792.216;35072 B09792.179;37260 B09792.199;37338 B09792.180;37268 B09792.209;37\
    346 B09792.181;37556 B09792.200;37587 B09792.182;35703 B09792.214;35802 B09792.183;37621 B0979\
    2.201;37672 B09792.184;37628 B09792.210;37679 B09792.185;37736 B09792.202;37801 B09792.186"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03182 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-812965) 16777216, degreeTerms% "03182 1;03185 \
    -1;08391 -1;10472 -1;10549 -1;11515 -1;11046 -1;13871 -1;13943 -1;14358 -1;11148 -1;14712 -1;1\
    4744 -1;15166 -1;11821 -1;15484 -1;15499 -1;15666 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03185 B09792.122;08391 B09792.123;10472 B09792.124;10549 B09792.125;11515 B09792.126;11046 B09\
    792.127;13871 B09792.128;13943 B09792.129;14358 B09792.130;11148 B09792.131;14712 B09792.132;1\
    4744 B09792.237;15166 B09792.134;11821 B09792.135;15484 B09792.136;15499 B09792.238;15666 B097\
    92.138"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03182 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-2569517) 33554432, degreeTerms% "03182 1;0\
    3194 -1;06700 -1;10472 -1;08098 -1;11515 -1;10526 -1;13871 -1;11559 -1;14358 -1;12897 -1;1\
    4712 -1;14514 -1;15166 -1;14838 -1;15484 -1;15216 -1;15666 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03194 B09792.122;06700 B09792.139;08098 B09792.140;10472 B09792.124;11515 B09792.126;10526 B09\
    792.141;11559 B09792.142;13871 B09792.128;14358 B09792.130;12897 B09792.143;14514 B09792.239;1\
    4712 B09792.132;15166 B09792.134;14838 B09792.145;15216 B09792.232;15484 B09792.136;15666 B097\
    92.138"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03182 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-531455) 67108864, degreeTerms% "03182 1;03189 \
    -1;06726 -1;10549 -1;08098 -1;11515 -1;10568 -1;13943 -1;11559 -1;14358 -1;12864 -1;14744 -1;1\
    4514 -1;15166 -1;14767 -1;15499 -1;15216 -1;15666 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03189 B09792.122;06726 B09792.147;08098 B09792.140;10549 B09792.125;11515 B09792.126;10568 B09\
    792.148;11559 B09792.142;13943 B09792.129;14358 B09792.130;12864 B09792.149;14514 B09792.239;1\
    4744 B09792.237;15166 B09792.134;14767 B09792.150;15216 B09792.232;15499 B09792.238;15666 B097\
    92.138"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03182 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-5657273) 67108864, degreeTerms% "03182 1;0\
    3184 -1;08461 -1;11046 -1;10526 -1;13871 -1;10568 -1;13943 -1;11559 -1;14358 -1;11227 -1;1\
    1821 -1;14838 -1;15484 -1;14767 -1;15499 -1;15216 -1;15666 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03184 B09792.122;08461 B09792.151;10526 B09792.141;10568 B09792.148;11559 B09792.142;11046 B09\
    792.127;13871 B09792.128;13943 B09792.129;14358 B09792.130;11227 B09792.231;14838 B09792.145;1\
    4767 B09792.150;15216 B09792.232;11821 B09792.135;15484 B09792.136;15499 B09792.238;15666 B097\
    92.138"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09920
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09936


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03182 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-616631) 67108864, degreeTerms% "03182 1;03183 -\
    1;09123 -1;11148 -1;12897 -1;14712 -1;12864 -1;14744 -1;14514 -1;15166 -1;11227 -1;11821 -1;14\
    838 -1;15484 -1;14767 -1;15499 -1;15216 -1;15666 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03183 B09792.122;09123 B09792.240;12897 B09792.143;12864 B09792.149;14514 B09792.239;11148 B09\
    792.131;14712 B09792.132;14744 B09792.237;15166 B09792.134;11227 B09792.231;14838 B09792.145;1\
    4767 B09792.150;15216 B09792.232;11821 B09792.135;15484 B09792.136;15499 B09792.238;15666 B097\
    92.138"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08385 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (190031) 8388608, degreeTerms% "08385 1;0839\
    1 -1;17705 -1;19152 -1;19158 -1;20864 -1;19240 -1;26226 -1;26241 -1;30373 -1;19271 -1;2632\
    4 -1;26331 -1;30594 -1;20904 -1;30677 -1;30683 -1;36929 -1;32529 -1;32714 -1;32739 -1;3383\
    8 -1;35030 -1;37149 -1;37157 -1;37528 -1;35070 -1;37337 -1;37345 -1;37586 -1;35805 -1;3767\
    4 -1;37681 -1;37802 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08391 B09792.154;17705 B09792.155;19152 B09792.156;19158 B09792.157;20864 B09792.158;19240 B09\
    792.159;26226 B09792.160;26241 B09792.161;30373 B09792.162;19271 B09792.163;26324 B09792.164;2\
    6331 B09792.165;30594 B09792.166;20904 B09792.167;30677 B09792.168;30683 B09792.169;36929 B097\
    92.170;32529 B09792.171;32714 B09792.172;32739 B09792.173;33838 B09792.174;35030 B09792.175;37\
    149 B09792.176;37157 B09792.177;37528 B09792.178;35070 B09792.179;37337 B09792.180;37345 B0979\
    2.181;37586 B09792.182;35805 B09792.183;37674 B09792.184;37681 B09792.185;37802 B09792.186"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08385 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (19157) 16777216, degreeTerms% "08385 1;0839\
    0 -1;18475 -1;19152 -1;20367 -1;20864 -1;25792 -1;26226 -1;28926 -1;30373 -1;25872 -1;2632\
    4 -1;30462 -1;30594 -1;30538 -1;30677 -1;36874 -1;36929 -1;28660 -1;32714 -1;29911 -1;3383\
    8 -1;37096 -1;37149 -1;37501 -1;37528 -1;37259 -1;37337 -1;37555 -1;37586 -1;37623 -1;3767\
    4 -1;37737 -1;37802 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08390 B09792.154;18475 B09792.187;19152 B09792.156;20367 B09792.188;20864 B09792.158;25792 B09\
    792.189;26226 B09792.160;28926 B09792.190;30373 B09792.162;25872 B09792.191;26324 B09792.164;3\
    0462 B09792.192;30594 B09792.166;30538 B09792.193;30677 B09792.168;36874 B09792.194;36929 B097\
    92.170;28660 B09792.195;32714 B09792.172;29911 B09792.196;33838 B09792.174;37096 B09792.197;37\
    149 B09792.176;37501 B09792.198;37528 B09792.178;37259 B09792.199;37337 B09792.180;37555 B0979\
    2.200;37586 B09792.182;37623 B09792.201;37674 B09792.184;37737 B09792.202;37802 B09792.186"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08385 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (40597) 67108864, degreeTerms% "08385 1;0838\
    9 -1;18486 -1;19158 -1;20367 -1;20864 -1;25805 -1;26241 -1;28926 -1;30373 -1;25878 -1;2633\
    1 -1;30462 -1;30594 -1;30545 -1;30683 -1;36874 -1;36929 -1;28682 -1;32739 -1;29911 -1;3383\
    8 -1;37104 -1;37157 -1;37501 -1;37528 -1;37267 -1;37345 -1;37555 -1;37586 -1;37630 -1;3768\
    1 -1;37737 -1;37802 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08389 B09792.154;18486 B09792.203;19158 B09792.157;20367 B09792.188;20864 B09792.158;25805 B09\
    792.204;26241 B09792.161;28926 B09792.190;30373 B09792.162;25878 B09792.205;26331 B09792.165;3\
    0462 B09792.192;30594 B09792.166;30545 B09792.206;30683 B09792.169;36874 B09792.194;36929 B097\
    92.170;28682 B09792.207;32739 B09792.173;29911 B09792.196;33838 B09792.174;37104 B09792.208;37\
    157 B09792.177;37501 B09792.198;37528 B09792.178;37267 B09792.209;37345 B09792.181;37555 B0979\
    2.200;37586 B09792.182;37630 B09792.210;37681 B09792.185;37737 B09792.202;37802 B09792.186"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08385 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-6472425) 67108864, degreeTerms% "08385 1;08\
    388 -1;18853 -1;19240 -1;25792 -1;26226 -1;25805 -1;26241 -1;28926 -1;30373 -1;20837 -1;20\
    904 -1;30538 -1;30677 -1;30545 -1;30683 -1;36874 -1;36929 -1;34921 -1;35030 -1;37096 -1;37\
    149 -1;37104 -1;37157 -1;37501 -1;37528 -1;35706 -1;35805 -1;37623 -1;37674 -1;37630 -1;37\
    681 -1;37737 -1;37802 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08388 B09792.154;18853 B09792.211;19240 B09792.159;25792 B09792.189;26226 B09792.160;25805 B09\
    792.204;26241 B09792.161;28926 B09792.190;30373 B09792.162;20837 B09792.212;20904 B09792.167;3\
    0538 B09792.193;30677 B09792.168;30545 B09792.206;30683 B09792.169;36874 B09792.194;36929 B097\
    92.170;34921 B09792.213;35030 B09792.175;37096 B09792.197;37149 B09792.176;37104 B09792.208;37\
    157 B09792.177;37501 B09792.198;37528 B09792.178;35706 B09792.214;35805 B09792.183;37623 B0979\
    2.201;37674 B09792.184;37630 B09792.210;37681 B09792.185;37737 B09792.202;37802 B09792.186"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08385 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-976973) 33554432, degreeTerms% "08385 1;08387 -\
    1;18869 -1;19271 -1;25872 -1;26324 -1;25878 -1;26331 -1;30462 -1;30594 -1;20837 -1;20904 -1;30\
    538 -1;30677 -1;30545 -1;30683 -1;36874 -1;36929 -1;34944 -1;35070 -1;37259 -1;37337 -1;37267 \
    -1;37345 -1;37555 -1;37586 -1;35706 -1;35805 -1;37623 -1;37674 -1;37630 -1;37681 -1;37737 -1;3\
    7802 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08387 B09792.154;18869 B09792.215;19271 B09792.163;25872 B09792.191;26324 B09792.164;25878 B09\
    792.205;26331 B09792.165;30462 B09792.192;30594 B09792.166;20837 B09792.212;20904 B09792.167;3\
    0538 B09792.193;30677 B09792.168;30545 B09792.206;30683 B09792.169;36874 B09792.194;36929 B097\
    92.170;34944 B09792.216;35070 B09792.179;37259 B09792.199;37337 B09792.180;37267 B09792.209;37\
    345 B09792.181;37555 B09792.200;37586 B09792.182;35706 B09792.214;35805 B09792.183;37623 B0979\
    2.201;37674 B09792.184;37630 B09792.210;37681 B09792.185;37737 B09792.202;37802 B09792.186"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08385 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2429635) 67108864, degreeTerms% "08385 1;08\
    386 -1;28079 -1;32529 -1;28660 -1;32714 -1;28682 -1;32739 -1;29911 -1;33838 -1;34921 -1;35\
    030 -1;37096 -1;37149 -1;37104 -1;37157 -1;37501 -1;37528 -1;34944 -1;35070 -1;37259 -1;37\
    337 -1;37267 -1;37345 -1;37555 -1;37586 -1;35706 -1;35805 -1;37623 -1;37674 -1;37630 -1;37\
    681 -1;37737 -1;37802 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08386 B09792.154;28079 B09792.217;32529 B09792.171;28660 B09792.195;32714 B09792.172;28682 B09\
    792.207;32739 B09792.173;29911 B09792.196;33838 B09792.174;34921 B09792.213;35030 B09792.175;3\
    7096 B09792.197;37149 B09792.176;37104 B09792.208;37157 B09792.177;37501 B09792.198;37528 B097\
    92.178;34944 B09792.216;35070 B09792.179;37259 B09792.199;37337 B09792.180;37267 B09792.209;37\
    345 B09792.181;37555 B09792.200;37586 B09792.182;35706 B09792.214;35805 B09792.183;37623 B0979\
    2.201;37674 B09792.184;37630 B09792.210;37681 B09792.185;37737 B09792.202;37802 B09792.186"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (2, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03265 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2136859) 67108864, degreeTerms% "03265 1;03267 \
    -1;08397 -1;10661 -2;11599 -1;10975 -1;14028 -2;14392 -1;11081 -1;14786 -2;15254 -1;11775 -1;1\
    5426 -2;15696 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03267 B09792.122;08397 B09792.151;10661 B09792.141;10661 B09792.148;11599 B09792.142;10975 B09\
    792.127;14028 B09792.128;14028 B09792.129;14392 B09792.130;11081 B09792.152;14786 B09792.224;1\
    4786 B09792.225;15254 B09792.226;11775 B09792.135;15426 B09792.219;15426 B09792.137;15696 B097\
    92.138"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (2, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03265 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-12439) 1048576, degreeTerms% "03265 1;03271 -1;\
    06808 -1;10661 -1;08135 -1;11599 -1;10659 -1;14028 -1;11598 -1;14392 -1;13026 -1;14786 -1;1453\
    3 -1;15254 -1;14782 -1;15426 -1;15251 -1;15696 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03271 B09792.220;06808 B09792.139;08135 B09792.140;10659 B09792.124;11598 B09792.126;10661 B09\
    792.141;11599 B09792.142;14028 B09792.128;14392 B09792.130;13026 B09792.143;14533 B09792.144;1\
    4782 B09792.218;15251 B09792.134;14786 B09792.224;15254 B09792.226;15426 B09792.219;15696 B097\
    92.138"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-12439) 1048576, degreeTerms% "03265 1;03271 -1;\
    06808 -1;10661 -1;08135 -1;11599 -1;10659 -1;14028 -1;11598 -1;14392 -1;13026 -1;14786 -1;1453\
    3 -1;15254 -1;14782 -1;15426 -1;15251 -1;15696 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (2, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03265 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-116109) 33554432, degreeTerms% "03265 1;03268 \
    -1;08395 -1;10975 -1;10659 -2;14028 -2;11598 -1;14392 -1;11079 -1;11775 -1;14782 -2;15426 -2;1\
    5251 -1;15696 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03268 B09792.122;08395 B09792.123;10659 B09792.124;10659 B09792.125;11598 B09792.126;10975 B09\
    792.127;14028 B09792.128;14028 B09792.129;14392 B09792.130;11079 B09792.131;14782 B09792.218;1\
    4782 B09792.133;15251 B09792.134;11775 B09792.135;15426 B09792.219;15426 B09792.137;15696 B097\
    92.138"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (2, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03265 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-719075) 33554432, degreeTerms% "03265 1;03266 \
    -1;09145 -1;11081 -1;13026 -2;14786 -2;14533 -1;15254 -1;11079 -1;11775 -1;14782 -2;15426 -2;1\
    5251 -1;15696 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03266 B09792.122;09145 B09792.153;13026 B09792.143;13026 B09792.149;14533 B09792.144;11079 B09\
    792.131;14782 B09792.218;14782 B09792.133;15251 B09792.134;11081 B09792.152;14786 B09792.224;1\
    4786 B09792.225;15254 B09792.226;11775 B09792.135;15426 B09792.219;15426 B09792.137;15696 B097\
    92.138"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08392 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-64393) 16777216, degreeTerms% "08392 1;08397 -\
    1;17706 -1;19162 -2;20865 -1;19225 -1;26227 -2;30375 -1;19259 -1;26337 -2;30604 -1;20893 -1;30\
    659 -2;36930 -1;32549 -1;32771 -2;33874 -1;35003 -1;37160 -2;37529 -1;35045 -1;37349 -2;37588 \
    -1;35774 -1;37653 -2;37803 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08397 B09792.154;17706 B09792.155;19162 B09792.156;19162 B09792.157;20865 B09792.158;19225 B09\
    792.159;26227 B09792.160;26227 B09792.161;30375 B09792.162;19259 B09792.163;26337 B09792.164;2\
    6337 B09792.165;30604 B09792.166;20893 B09792.167;30659 B09792.168;30659 B09792.169;36930 B097\
    92.170;32549 B09792.171;32771 B09792.172;32771 B09792.173;33874 B09792.174;35003 B09792.175;37\
    160 B09792.176;37160 B09792.177;37529 B09792.178;35045 B09792.179;37349 B09792.180;37349 B0979\
    2.181;37588 B09792.182;35774 B09792.183;37653 B09792.184;37653 B09792.185;37803 B09792.186"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08392 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-65285) 8388608, degreeTerms% "08392 1;0839\
    6 -1;18502 -1;19162 -1;20382 -1;20865 -1;25793 -1;26227 -1;28951 -1;30375 -1;25884 -1;2633\
    7 -1;30465 -1;30604 -1;30519 -1;30659 -1;36875 -1;36930 -1;28708 -1;32771 -1;29939 -1;3387\
    4 -1;37107 -1;37160 -1;37502 -1;37529 -1;37271 -1;37349 -1;37557 -1;37588 -1;37602 -1;3765\
    3 -1;37738 -1;37803 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08396 B09792.221;18502 B09792.187;19162 B09792.156;20382 B09792.188;20865 B09792.158;25793 B09\
    792.189;26227 B09792.160;28951 B09792.190;30375 B09792.162;25884 B09792.191;26337 B09792.164;3\
    0465 B09792.192;30604 B09792.166;30519 B09792.193;30659 B09792.168;36875 B09792.194;36930 B097\
    92.170;28708 B09792.195;32771 B09792.172;29939 B09792.196;33874 B09792.174;37107 B09792.222;37\
    160 B09792.176;37502 B09792.223;37529 B09792.178;37271 B09792.199;37349 B09792.180;37557 B0979\
    2.200;37588 B09792.182;37602 B09792.201;37653 B09792.184;37738 B09792.202;37803 B09792.186"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-65285) 8388608, degreeTerms% "08392 1;0839\
    6 -1;18502 -1;19162 -1;20382 -1;20865 -1;25793 -1;26227 -1;28951 -1;30375 -1;25884 -1;2633\
    7 -1;30465 -1;30604 -1;30519 -1;30659 -1;36875 -1;36930 -1;28708 -1;32771 -1;29939 -1;3387\
    4 -1;37107 -1;37160 -1;37502 -1;37529 -1;37271 -1;37349 -1;37557 -1;37588 -1;37602 -1;3765\
    3 -1;37738 -1;37803 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08392 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-301387) 67108864, degreeTerms% "08392 1;08395 \
    -1;18842 -1;19225 -1;25793 -2;26227 -2;28951 -1;30375 -1;20823 -1;20893 -1;30519 -2;30659 -2;3\
    6875 -1;36930 -1;34905 -1;35003 -1;37107 -2;37160 -2;37502 -1;37529 -1;35684 -1;35774 -1;3760\
    2 -2;37653 -2;37738 -1;37803 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08395 B09792.154;18842 B09792.211;19225 B09792.159;25793 B09792.189;26227 B09792.160;25793 B09\
    792.204;26227 B09792.161;28951 B09792.190;30375 B09792.162;20823 B09792.212;20893 B09792.167;3\
    0519 B09792.193;30659 B09792.168;30519 B09792.206;30659 B09792.169;36875 B09792.194;36930 B097\
    92.170;34905 B09792.213;35003 B09792.175;37107 B09792.222;37160 B09792.176;37107 B09792.208;37\
    160 B09792.177;37502 B09792.223;37529 B09792.178;35684 B09792.214;35774 B09792.183;37602 B0979\
    2.201;37653 B09792.184;37602 B09792.210;37653 B09792.185;37738 B09792.202;37803 B09792.186"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09936
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09952


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08392 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (580911) 67108864, degreeTerms% "08392 1;0839\
    4 -1;18859 -1;19259 -1;25884 -2;26337 -2;30465 -1;30604 -1;20823 -1;20893 -1;30519 -2;3065\
    9 -2;36875 -1;36930 -1;34927 -1;35045 -1;37271 -2;37349 -2;37557 -1;37588 -1;35684 -1;3577\
    4 -1;37602 -2;37653 -2;37738 -1;37803 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08394 B09792.154;18859 B09792.215;19259 B09792.163;25884 B09792.191;26337 B09792.164;25884 B09\
    792.205;26337 B09792.165;30465 B09792.192;30604 B09792.166;20823 B09792.212;20893 B09792.167;3\
    0519 B09792.193;30659 B09792.168;30519 B09792.206;30659 B09792.169;36875 B09792.194;36930 B097\
    92.170;34927 B09792.216;35045 B09792.179;37271 B09792.199;37349 B09792.180;37271 B09792.209;37\
    349 B09792.181;37557 B09792.200;37588 B09792.182;35684 B09792.214;35774 B09792.183;37602 B0979\
    2.201;37653 B09792.184;37602 B09792.210;37653 B09792.185;37738 B09792.202;37803 B09792.186"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08392 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (318785) 16777216, degreeTerms% "08392 1;0839\
    3 -1;28100 -1;32549 -1;28708 -2;32771 -2;29939 -1;33874 -1;34905 -1;35003 -1;37107 -2;3716\
    0 -2;37502 -1;37529 -1;34927 -1;35045 -1;37271 -2;37349 -2;37557 -1;37588 -1;35684 -1;3577\
    4 -1;37602 -2;37653 -2;37738 -1;37803 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08393 B09792.154;28100 B09792.217;32549 B09792.171;28708 B09792.195;32771 B09792.172;28708 B09\
    792.207;32771 B09792.173;29939 B09792.196;33874 B09792.174;34905 B09792.213;35003 B09792.175;3\
    7107 B09792.222;37160 B09792.176;37107 B09792.208;37160 B09792.177;37502 B09792.223;37529 B097\
    92.178;34927 B09792.216;35045 B09792.179;37271 B09792.199;37349 B09792.180;37271 B09792.209;37\
    349 B09792.181;37557 B09792.200;37588 B09792.182;35684 B09792.214;35774 B09792.183;37602 B0979\
    2.201;37653 B09792.184;37602 B09792.210;37653 B09792.185;37738 B09792.202;37803 B09792.186"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08398 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (383259) 67108864, degreeTerms% "08398 1;0840\
    3 -1;17707 -1;19164 -2;20867 -1;19228 -1;26230 -2;30377 -1;19262 -1;26339 -2;30605 -1;2089\
    5 -1;30662 -2;36931 -1;32547 -1;32769 -2;33872 -1;35005 -1;37161 -2;37530 -1;35047 -1;3735\
    0 -2;37589 -1;35776 -1;37656 -2;37804 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08403 B09792.154;17707 B09792.155;19164 B09792.156;19164 B09792.157;20867 B09792.158;19228 B09\
    792.159;26230 B09792.160;26230 B09792.161;30377 B09792.162;19262 B09792.163;26339 B09792.164;2\
    6339 B09792.165;30605 B09792.166;20895 B09792.167;30662 B09792.168;30662 B09792.169;36931 B097\
    92.170;32547 B09792.171;32769 B09792.172;32769 B09792.173;33872 B09792.174;35005 B09792.175;37\
    161 B09792.176;37161 B09792.177;37530 B09792.178;35047 B09792.179;37350 B09792.180;37350 B0979\
    2.181;37589 B09792.182;35776 B09792.183;37656 B09792.184;37656 B09792.185;37804 B09792.186"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08398 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1348967) 67108864, degreeTerms% "08398 1;08\
    402 -1;18503 -1;19164 -1;20383 -1;20867 -1;25795 -1;26230 -1;28952 -1;30377 -1;25885 -1;26\
    339 -1;30466 -1;30605 -1;30522 -1;30662 -1;36876 -1;36931 -1;28705 -1;32769 -1;29937 -1;33\
    872 -1;37108 -1;37161 -1;37503 -1;37530 -1;37272 -1;37350 -1;37558 -1;37589 -1;37605 -1;37\
    656 -1;37739 -1;37804 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08402 B09792.221;18503 B09792.187;19164 B09792.156;20383 B09792.188;20867 B09792.158;25795 B09\
    792.189;26230 B09792.160;28952 B09792.190;30377 B09792.162;25885 B09792.191;26339 B09792.164;3\
    0466 B09792.192;30605 B09792.166;30522 B09792.193;30662 B09792.168;36876 B09792.194;36931 B097\
    92.170;28705 B09792.195;32769 B09792.172;29937 B09792.196;33872 B09792.174;37108 B09792.222;37\
    161 B09792.176;37503 B09792.223;37530 B09792.178;37272 B09792.199;37350 B09792.180;37558 B0979\
    2.200;37589 B09792.182;37605 B09792.201;37656 B09792.184;37739 B09792.202;37804 B09792.186"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1348967) 67108864, degreeTerms% "08398 1;08\
    402 -1;18503 -1;19164 -1;20383 -1;20867 -1;25795 -1;26230 -1;28952 -1;30377 -1;25885 -1;26\
    339 -1;30466 -1;30605 -1;30522 -1;30662 -1;36876 -1;36931 -1;28705 -1;32769 -1;29937 -1;33\
    872 -1;37108 -1;37161 -1;37503 -1;37530 -1;37272 -1;37350 -1;37558 -1;37589 -1;37605 -1;37\
    656 -1;37739 -1;37804 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08398 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (725263) 67108864, degreeTerms% "08398 1;0840\
    1 -1;18844 -1;19228 -1;25795 -2;26230 -2;28952 -1;30377 -1;20825 -1;20895 -1;30522 -2;3066\
    2 -2;36876 -1;36931 -1;34906 -1;35005 -1;37108 -2;37161 -2;37503 -1;37530 -1;35685 -1;3577\
    6 -1;37605 -2;37656 -2;37739 -1;37804 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08401 B09792.154;18844 B09792.211;19228 B09792.159;25795 B09792.189;26230 B09792.160;25795 B09\
    792.204;26230 B09792.161;28952 B09792.190;30377 B09792.162;20825 B09792.212;20895 B09792.167;3\
    0522 B09792.193;30662 B09792.168;30522 B09792.206;30662 B09792.169;36876 B09792.194;36931 B097\
    92.170;34906 B09792.213;35005 B09792.175;37108 B09792.222;37161 B09792.176;37108 B09792.208;37\
    161 B09792.177;37503 B09792.223;37530 B09792.178;35685 B09792.214;35776 B09792.183;37605 B0979\
    2.201;37656 B09792.184;37605 B09792.210;37656 B09792.185;37739 B09792.202;37804 B09792.186"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08398 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-349823) 16777216, degreeTerms% "08398 1;08400 -\
    1;18861 -1;19262 -1;25885 -2;26339 -2;30466 -1;30605 -1;20825 -1;20895 -1;30522 -2;30662 -2;36\
    876 -1;36931 -1;34928 -1;35047 -1;37272 -2;37350 -2;37558 -1;37589 -1;35685 -1;35776 -1;37605 \
    -2;37656 -2;37739 -1;37804 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08400 B09792.154;18861 B09792.215;19262 B09792.163;25885 B09792.191;26339 B09792.164;25885 B09\
    792.205;26339 B09792.165;30466 B09792.192;30605 B09792.166;20825 B09792.212;20895 B09792.167;3\
    0522 B09792.193;30662 B09792.168;30522 B09792.206;30662 B09792.169;36876 B09792.194;36931 B097\
    92.170;34928 B09792.216;35047 B09792.179;37272 B09792.199;37350 B09792.180;37272 B09792.209;37\
    350 B09792.181;37558 B09792.200;37589 B09792.182;35685 B09792.214;35776 B09792.183;37605 B0979\
    2.201;37656 B09792.184;37605 B09792.210;37656 B09792.185;37739 B09792.202;37804 B09792.186"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08398 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (1156215) 67108864, degreeTerms% "08398 1;08399 -\
    1;28097 -1;32547 -1;28705 -2;32769 -2;29937 -1;33872 -1;34906 -1;35005 -1;37108 -2;37161 -2;37\
    503 -1;37530 -1;34928 -1;35047 -1;37272 -2;37350 -2;37558 -1;37589 -1;35685 -1;35776 -1;37605 \
    -2;37656 -2;37739 -1;37804 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08399 B09792.154;28097 B09792.217;32547 B09792.171;28705 B09792.195;32769 B09792.172;28705 B09\
    792.207;32769 B09792.173;29937 B09792.196;33872 B09792.174;34906 B09792.213;35005 B09792.175;3\
    7108 B09792.222;37161 B09792.176;37108 B09792.208;37161 B09792.177;37503 B09792.223;37530 B097\
    92.178;34928 B09792.216;35047 B09792.179;37272 B09792.199;37350 B09792.180;37272 B09792.209;37\
    350 B09792.181;37558 B09792.200;37589 B09792.182;35685 B09792.214;35776 B09792.183;37605 B0979\
    2.201;37656 B09792.184;37605 B09792.210;37656 B09792.185;37739 B09792.202;37804 B09792.186"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03200 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (211969) 67108864, degreeTerms% "03200 1;0320\
    2 -1;08410 -1;10507 -1;10675 -1;11567 -1;10981 -1;13877 -1;13988 -1;14364 -1;11114 -1;1480\
    0 -1;14825 -1;15236 -1;11780 -1;15432 -1;15438 -1;15672 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03202 B09792.122;08410 B09792.151;10507 B09792.141;10675 B09792.148;11567 B09792.142;10981 B09\
    792.127;13877 B09792.128;13988 B09792.129;14364 B09792.130;11114 B09792.152;14800 B09792.224;1\
    4825 B09792.225;15236 B09792.146;11780 B09792.135;15432 B09792.219;15438 B09792.137;15672 B097\
    92.138"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03200 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-282347) 33554432, degreeTerms% "03200 1;03214 -\
    1;06706 -1;10507 -1;08103 -1;11567 -1;10449 -1;13877 -1;11521 -1;14364 -1;12924 -1;14800 -1;14\
    521 -1;15236 -1;14697 -1;15432 -1;15184 -1;15672 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03214 B09792.122;06706 B09792.139;08103 B09792.140;10449 B09792.124;11521 B09792.126;10507 B09\
    792.141;11567 B09792.142;13877 B09792.128;14364 B09792.130;12924 B09792.143;14521 B09792.144;1\
    4697 B09792.218;15184 B09792.134;14800 B09792.224;15236 B09792.146;15432 B09792.219;15672 B097\
    92.138"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03200 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-385595) 33554432, degreeTerms% "03200 1;03209 \
    -1;06789 -1;10675 -1;08103 -1;11567 -1;10631 -1;13988 -1;11521 -1;14364 -1;13019 -1;14825 -1;1\
    4521 -1;15236 -1;14729 -1;15438 -1;15184 -1;15672 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03209 B09792.122;06789 B09792.147;08103 B09792.140;10631 B09792.125;11521 B09792.126;10675 B09\
    792.148;11567 B09792.142;13988 B09792.129;14364 B09792.130;13019 B09792.149;14521 B09792.144;1\
    4729 B09792.133;15184 B09792.134;14825 B09792.225;15236 B09792.146;15438 B09792.137;15672 B097\
    92.138"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03200 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-122567) 33554432, degreeTerms% "03200 1;03205 \
    -1;08353 -1;10981 -1;10449 -1;13877 -1;10631 -1;13988 -1;11521 -1;14364 -1;11086 -1;11780 -1;1\
    4697 -1;15432 -1;14729 -1;15438 -1;15184 -1;15672 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03205 B09792.122;08353 B09792.123;10449 B09792.124;10631 B09792.125;11521 B09792.126;10981 B09\
    792.127;13877 B09792.128;13988 B09792.129;14364 B09792.130;11086 B09792.131;14697 B09792.218;1\
    4729 B09792.133;15184 B09792.134;11780 B09792.135;15432 B09792.219;15438 B09792.137;15672 B097\
    92.138"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03200 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1632503) 67108864, degreeTerms% "03200 1;0\
    3201 -1;09151 -1;11114 -1;12924 -1;14800 -1;13019 -1;14825 -1;14521 -1;15236 -1;11086 -1;1\
    1780 -1;14697 -1;15432 -1;14729 -1;15438 -1;15184 -1;15672 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03201 B09792.122;09151 B09792.153;12924 B09792.143;13019 B09792.149;14521 B09792.144;11086 B09\
    792.131;14697 B09792.218;14729 B09792.133;15184 B09792.134;11114 B09792.152;14800 B09792.224;1\
    4825 B09792.225;15236 B09792.146;11780 B09792.135;15432 B09792.219;15438 B09792.137;15672 B097\
    92.138"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08404 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-324853) 67108864, degreeTerms% "08404 1;08\
    410 -1;17708 -1;19165 -1;19168 -1;20868 -1;19229 -1;26231 -1;26234 -1;30378 -1;19265 -1;26\
    341 -1;26345 -1;30608 -1;20896 -1;30663 -1;30664 -1;36935 -1;32538 -1;32736 -1;32757 -1;33\
    859 -1;35008 -1;37165 -1;37167 -1;37533 -1;35051 -1;37355 -1;37357 -1;37593 -1;35779 -1;37\
    661 -1;37662 -1;37805 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08410 B09792.154;17708 B09792.155;19165 B09792.156;19168 B09792.157;20868 B09792.158;19229 B09\
    792.159;26231 B09792.160;26234 B09792.161;30378 B09792.162;19265 B09792.163;26341 B09792.164;2\
    6345 B09792.165;30608 B09792.166;20896 B09792.167;30663 B09792.168;30664 B09792.169;36935 B097\
    92.170;32538 B09792.171;32736 B09792.172;32757 B09792.173;33859 B09792.174;35008 B09792.175;37\
    165 B09792.176;37167 B09792.177;37533 B09792.178;35051 B09792.179;37355 B09792.180;37357 B0979\
    2.181;37593 B09792.182;35779 B09792.183;37661 B09792.184;37662 B09792.185;37805 B09792.186"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08404 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-31191) 4194304, degreeTerms% "08404 1;0840\
    9 -1;18480 -1;19165 -1;20374 -1;20868 -1;25796 -1;26231 -1;28936 -1;30378 -1;25887 -1;2634\
    1 -1;30468 -1;30608 -1;30523 -1;30663 -1;36880 -1;36935 -1;28672 -1;32736 -1;29929 -1;3385\
    9 -1;37111 -1;37165 -1;37506 -1;37533 -1;37277 -1;37355 -1;37562 -1;37593 -1;37610 -1;3766\
    1 -1;37740 -1;37805 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08409 B09792.154;18480 B09792.187;19165 B09792.156;20374 B09792.188;20868 B09792.158;25796 B09\
    792.189;26231 B09792.160;28936 B09792.190;30378 B09792.162;25887 B09792.191;26341 B09792.164;3\
    0468 B09792.192;30608 B09792.166;30523 B09792.193;30663 B09792.168;36880 B09792.194;36935 B097\
    92.170;28672 B09792.195;32736 B09792.172;29929 B09792.196;33859 B09792.174;37111 B09792.197;37\
    165 B09792.176;37506 B09792.198;37533 B09792.178;37277 B09792.199;37355 B09792.180;37562 B0979\
    2.200;37593 B09792.182;37610 B09792.201;37661 B09792.184;37740 B09792.202;37805 B09792.186"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08404 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-354239) 67108864, degreeTerms% "08404 1;08\
    408 -1;18504 -1;19168 -1;20374 -1;20868 -1;25799 -1;26234 -1;28936 -1;30378 -1;25891 -1;26\
    345 -1;30468 -1;30608 -1;30525 -1;30664 -1;36880 -1;36935 -1;28698 -1;32757 -1;29929 -1;33\
    859 -1;37113 -1;37167 -1;37506 -1;37533 -1;37279 -1;37357 -1;37562 -1;37593 -1;37611 -1;37\
    662 -1;37740 -1;37805 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08408 B09792.154;18504 B09792.203;19168 B09792.157;20374 B09792.188;20868 B09792.158;25799 B09\
    792.204;26234 B09792.161;28936 B09792.190;30378 B09792.162;25891 B09792.205;26345 B09792.165;3\
    0468 B09792.192;30608 B09792.166;30525 B09792.206;30664 B09792.169;36880 B09792.194;36935 B097\
    92.170;28698 B09792.207;32757 B09792.173;29929 B09792.196;33859 B09792.174;37113 B09792.208;37\
    167 B09792.177;37506 B09792.198;37533 B09792.178;37279 B09792.209;37357 B09792.181;37562 B0979\
    2.200;37593 B09792.182;37611 B09792.210;37662 B09792.185;37740 B09792.202;37805 B09792.186"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09952
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09968


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08404 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (316643) 67108864, degreeTerms% "08404 1;0840\
    7 -1;18843 -1;19229 -1;25796 -1;26231 -1;25799 -1;26234 -1;28936 -1;30378 -1;20826 -1;2089\
    6 -1;30523 -1;30663 -1;30525 -1;30664 -1;36880 -1;36935 -1;34907 -1;35008 -1;37111 -1;3716\
    5 -1;37113 -1;37167 -1;37506 -1;37533 -1;35688 -1;35779 -1;37610 -1;37661 -1;37611 -1;3766\
    2 -1;37740 -1;37805 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08407 B09792.154;18843 B09792.241;19229 B09792.159;25796 B09792.189;26231 B09792.160;25799 B09\
    792.204;26234 B09792.161;28936 B09792.190;30378 B09792.162;20826 B09792.212;20896 B09792.167;3\
    0523 B09792.193;30663 B09792.168;30525 B09792.206;30664 B09792.169;36880 B09792.194;36935 B097\
    92.170;34907 B09792.242;35008 B09792.175;37111 B09792.197;37165 B09792.176;37113 B09792.208;37\
    167 B09792.177;37506 B09792.198;37533 B09792.178;35688 B09792.214;35779 B09792.183;37610 B0979\
    2.201;37661 B09792.184;37611 B09792.210;37662 B09792.185;37740 B09792.202;37805 B09792.186"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08404 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-109127) 16777216, degreeTerms% "08404 1;08406 -\
    1;18864 -1;19265 -1;25887 -1;26341 -1;25891 -1;26345 -1;30468 -1;30608 -1;20826 -1;20896 -1;30\
    523 -1;30663 -1;30525 -1;30664 -1;36880 -1;36935 -1;34932 -1;35051 -1;37277 -1;37355 -1;37279 \
    -1;37357 -1;37562 -1;37593 -1;35688 -1;35779 -1;37610 -1;37661 -1;37611 -1;37662 -1;37740 -1;3\
    7805 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08406 B09792.154;18864 B09792.215;19265 B09792.163;25887 B09792.191;26341 B09792.164;25891 B09\
    792.205;26345 B09792.165;30468 B09792.192;30608 B09792.166;20826 B09792.212;20896 B09792.167;3\
    0523 B09792.193;30663 B09792.168;30525 B09792.206;30664 B09792.169;36880 B09792.194;36935 B097\
    92.170;34932 B09792.216;35051 B09792.179;37277 B09792.199;37355 B09792.180;37279 B09792.209;37\
    357 B09792.181;37562 B09792.200;37593 B09792.182;35688 B09792.214;35779 B09792.183;37610 B0979\
    2.201;37661 B09792.184;37611 B09792.210;37662 B09792.185;37740 B09792.202;37805 B09792.186"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08404 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1078817) 67108864, degreeTerms% "08404 1;08\
    405 -1;28089 -1;32538 -1;28672 -1;32736 -1;28698 -1;32757 -1;29929 -1;33859 -1;34907 -1;35\
    008 -1;37111 -1;37165 -1;37113 -1;37167 -1;37506 -1;37533 -1;34932 -1;35051 -1;37277 -1;37\
    355 -1;37279 -1;37357 -1;37562 -1;37593 -1;35688 -1;35779 -1;37610 -1;37661 -1;37611 -1;37\
    662 -1;37740 -1;37805 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08405 B09792.154;28089 B09792.217;32538 B09792.171;28672 B09792.195;32736 B09792.172;28698 B09\
    792.207;32757 B09792.173;29929 B09792.196;33859 B09792.174;34907 B09792.242;35008 B09792.175;3\
    7111 B09792.197;37165 B09792.176;37113 B09792.208;37167 B09792.177;37506 B09792.198;37533 B097\
    92.178;34932 B09792.216;35051 B09792.179;37277 B09792.199;37355 B09792.180;37279 B09792.209;37\
    357 B09792.181;37562 B09792.200;37593 B09792.182;35688 B09792.214;35779 B09792.183;37610 B0979\
    2.201;37661 B09792.184;37611 B09792.210;37662 B09792.185;37740 B09792.202;37805 B09792.186"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03249 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-902029) 16777216, degreeTerms% "03249 1;03251 -\
    1;08417 -1;10556 -1;10682 -1;11592 -1;10994 -1;13955 -1;14015 -1;14386 -1;11101 -1;14757 -1;14\
    811 -1;15230 -1;11786 -1;15445 -1;15450 -1;15690 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03251 B09792.122;08417 B09792.151;10556 B09792.141;10682 B09792.148;11592 B09792.142;10994 B09\
    792.127;13955 B09792.128;14015 B09792.129;14386 B09792.130;11101 B09792.152;14757 B09792.145;1\
    4811 B09792.225;15230 B09792.226;11786 B09792.135;15445 B09792.219;15450 B09792.137;15690 B097\
    92.138"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03249 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-355759) 33554432, degreeTerms% "03249 1;03259 -\
    1;06738 -1;10556 -1;08130 -1;11592 -1;10554 -1;13955 -1;11591 -1;14386 -1;12870 -1;14757 -1;14\
    528 -1;15230 -1;14753 -1;15445 -1;15227 -1;15690 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03259 B09792.122;06738 B09792.139;08130 B09792.140;10554 B09792.124;11591 B09792.126;10556 B09\
    792.141;11592 B09792.142;13955 B09792.128;14386 B09792.130;12870 B09792.143;14528 B09792.227;1\
    4753 B09792.132;15227 B09792.134;14757 B09792.145;15230 B09792.226;15445 B09792.219;15690 B097\
    92.138"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03249 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1678183) 67108864, degreeTerms% "03249 1;03255 \
    -1;06802 -1;10682 -1;08130 -1;11592 -1;10680 -1;14015 -1;11591 -1;14386 -1;12981 -1;14811 -1;1\
    4528 -1;15230 -1;14807 -1;15450 -1;15227 -1;15690 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03255 B09792.122;06802 B09792.147;08130 B09792.140;10680 B09792.125;11591 B09792.126;10682 B09\
    792.148;11592 B09792.142;14015 B09792.129;14386 B09792.130;12981 B09792.149;14528 B09792.227;1\
    4807 B09792.133;15227 B09792.134;14811 B09792.225;15230 B09792.226;15450 B09792.137;15690 B097\
    92.138"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03249 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-4955481) 67108864, degreeTerms% "03249 1;03252 \
    -1;08414 -1;10994 -1;10554 -1;13955 -1;10680 -1;14015 -1;11591 -1;14386 -1;11099 -1;11786 -1;1\
    4753 -1;15445 -1;14807 -1;15450 -1;15227 -1;15690 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03252 B09792.122;08414 B09792.123;10554 B09792.124;10680 B09792.125;11591 B09792.126;10994 B09\
    792.127;13955 B09792.128;14015 B09792.129;14386 B09792.130;11099 B09792.131;14753 B09792.132;1\
    4807 B09792.133;15227 B09792.134;11786 B09792.135;15445 B09792.219;15450 B09792.137;15690 B097\
    92.138"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03249 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-562047) 67108864, degreeTerms% "03249 1;03250 -\
    1;09109 -1;11101 -1;12870 -1;14757 -1;12981 -1;14811 -1;14528 -1;15230 -1;11099 -1;11786 -1;14\
    753 -1;15445 -1;14807 -1;15450 -1;15227 -1;15690 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03250 B09792.122;09109 B09792.153;12870 B09792.143;12981 B09792.149;14528 B09792.227;11099 B09\
    792.131;14753 B09792.132;14807 B09792.133;15227 B09792.134;11101 B09792.152;14757 B09792.145;1\
    4811 B09792.225;15230 B09792.226;11786 B09792.135;15445 B09792.219;15450 B09792.137;15690 B097\
    92.138"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08411 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-856803) 67108864, degreeTerms% "08411 1;08417 -\
    1;17709 -1;19166 -1;19169 -1;20870 -1;19231 -1;26232 -1;26236 -1;30380 -1;19263 -1;26340 -1;26\
    343 -1;30607 -1;20897 -1;30665 -1;30666 -1;36936 -1;32543 -1;32744 -1;32762 -1;33865 -1;35009 \
    -1;37166 -1;37168 -1;37534 -1;35050 -1;37354 -1;37356 -1;37592 -1;35781 -1;37663 -1;37664 -1;3\
    7806 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08417 B09792.154;17709 B09792.155;19166 B09792.156;19169 B09792.157;20870 B09792.158;19231 B09\
    792.159;26232 B09792.160;26236 B09792.161;30380 B09792.162;19263 B09792.163;26340 B09792.164;2\
    6343 B09792.165;30607 B09792.166;20897 B09792.167;30665 B09792.168;30666 B09792.169;36936 B097\
    92.170;32543 B09792.171;32744 B09792.172;32762 B09792.173;33865 B09792.174;35009 B09792.175;37\
    166 B09792.176;37168 B09792.177;37534 B09792.178;35050 B09792.179;37354 B09792.180;37356 B0979\
    2.181;37592 B09792.182;35781 B09792.183;37663 B09792.184;37664 B09792.185;37806 B09792.186"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08411 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-759653) 67108864, degreeTerms% "08411 1;08416 -\
    1;18487 -1;19166 -1;20380 -1;20870 -1;25797 -1;26232 -1;28948 -1;30380 -1;25886 -1;26340 -1;30\
    467 -1;30607 -1;30526 -1;30665 -1;36881 -1;36936 -1;28687 -1;32744 -1;29934 -1;33865 -1;37112 \
    -1;37166 -1;37507 -1;37534 -1;37276 -1;37354 -1;37561 -1;37592 -1;37612 -1;37663 -1;37741 -1;3\
    7806 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08416 B09792.154;18487 B09792.187;19166 B09792.156;20380 B09792.188;20870 B09792.158;25797 B09\
    792.189;26232 B09792.160;28948 B09792.190;30380 B09792.162;25886 B09792.191;26340 B09792.164;3\
    0467 B09792.192;30607 B09792.166;30526 B09792.193;30665 B09792.168;36881 B09792.194;36936 B097\
    92.170;28687 B09792.195;32744 B09792.172;29934 B09792.196;33865 B09792.174;37112 B09792.222;37\
    166 B09792.176;37507 B09792.223;37534 B09792.178;37276 B09792.199;37354 B09792.180;37561 B0979\
    2.200;37592 B09792.182;37612 B09792.201;37663 B09792.184;37741 B09792.202;37806 B09792.186"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08411 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-238719) 16777216, degreeTerms% "08411 1;08\
    415 -1;18505 -1;19169 -1;20380 -1;20870 -1;25801 -1;26236 -1;28948 -1;30380 -1;25889 -1;26\
    343 -1;30467 -1;30607 -1;30528 -1;30666 -1;36881 -1;36936 -1;28702 -1;32762 -1;29934 -1;33\
    865 -1;37114 -1;37168 -1;37507 -1;37534 -1;37278 -1;37356 -1;37561 -1;37592 -1;37613 -1;37\
    664 -1;37741 -1;37806 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08415 B09792.154;18505 B09792.203;19169 B09792.157;20380 B09792.188;20870 B09792.158;25801 B09\
    792.204;26236 B09792.161;28948 B09792.190;30380 B09792.162;25889 B09792.205;26343 B09792.165;3\
    0467 B09792.192;30607 B09792.166;30528 B09792.206;30666 B09792.169;36881 B09792.194;36936 B097\
    92.170;28702 B09792.207;32762 B09792.173;29934 B09792.196;33865 B09792.174;37114 B09792.208;37\
    168 B09792.177;37507 B09792.223;37534 B09792.178;37278 B09792.209;37356 B09792.181;37561 B0979\
    2.200;37592 B09792.182;37613 B09792.210;37664 B09792.185;37741 B09792.202;37806 B09792.186"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08411 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (1438195) 67108864, degreeTerms% "08411 1;08\
    414 -1;18845 -1;19231 -1;25797 -1;26232 -1;25801 -1;26236 -1;28948 -1;30380 -1;20828 -1;20\
    897 -1;30526 -1;30665 -1;30528 -1;30666 -1;36881 -1;36936 -1;34908 -1;35009 -1;37112 -1;37\
    166 -1;37114 -1;37168 -1;37507 -1;37534 -1;35690 -1;35781 -1;37612 -1;37663 -1;37613 -1;37\
    664 -1;37741 -1;37806 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08414 B09792.154;18845 B09792.211;19231 B09792.159;25797 B09792.189;26232 B09792.160;25801 B09\
    792.204;26236 B09792.161;28948 B09792.190;30380 B09792.162;20828 B09792.212;20897 B09792.167;3\
    0526 B09792.193;30665 B09792.168;30528 B09792.206;30666 B09792.169;36881 B09792.194;36936 B097\
    92.170;34908 B09792.213;35009 B09792.175;37112 B09792.222;37166 B09792.176;37114 B09792.208;37\
    168 B09792.177;37507 B09792.223;37534 B09792.178;35690 B09792.214;35781 B09792.183;37612 B0979\
    2.201;37663 B09792.184;37613 B09792.210;37664 B09792.185;37741 B09792.202;37806 B09792.186"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08411 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-939497) 33554432, degreeTerms% "08411 1;08\
    413 -1;18862 -1;19263 -1;25886 -1;26340 -1;25889 -1;26343 -1;30467 -1;30607 -1;20828 -1;20\
    897 -1;30526 -1;30665 -1;30528 -1;30666 -1;36881 -1;36936 -1;34931 -1;35050 -1;37276 -1;37\
    354 -1;37278 -1;37356 -1;37561 -1;37592 -1;35690 -1;35781 -1;37612 -1;37663 -1;37613 -1;37\
    664 -1;37741 -1;37806 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08413 B09792.154;18862 B09792.215;19263 B09792.163;25886 B09792.191;26340 B09792.164;25889 B09\
    792.205;26343 B09792.165;30467 B09792.192;30607 B09792.166;20828 B09792.212;20897 B09792.167;3\
    0526 B09792.193;30665 B09792.168;30528 B09792.206;30666 B09792.169;36881 B09792.194;36936 B097\
    92.170;34931 B09792.216;35050 B09792.179;37276 B09792.199;37354 B09792.180;37278 B09792.209;37\
    356 B09792.181;37561 B09792.200;37592 B09792.182;35690 B09792.214;35781 B09792.183;37612 B0979\
    2.201;37663 B09792.184;37613 B09792.210;37664 B09792.185;37741 B09792.202;37806 B09792.186"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08411 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (468413) 16777216, degreeTerms% "08411 1;08412 -\
    1;28094 -1;32543 -1;28687 -1;32744 -1;28702 -1;32762 -1;29934 -1;33865 -1;34908 -1;35009 -1;37\
    112 -1;37166 -1;37114 -1;37168 -1;37507 -1;37534 -1;34931 -1;35050 -1;37276 -1;37354 -1;37278 \
    -1;37356 -1;37561 -1;37592 -1;35690 -1;35781 -1;37612 -1;37663 -1;37613 -1;37664 -1;37741 -1;3\
    7806 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08412 B09792.154;28094 B09792.217;32543 B09792.171;28687 B09792.195;32744 B09792.172;28702 B09\
    792.207;32762 B09792.173;29934 B09792.196;33865 B09792.174;34908 B09792.213;35009 B09792.175;3\
    7112 B09792.222;37166 B09792.176;37114 B09792.208;37168 B09792.177;37507 B09792.223;37534 B097\
    92.178;34931 B09792.216;35050 B09792.179;37276 B09792.199;37354 B09792.180;37278 B09792.209;37\
    356 B09792.181;37561 B09792.200;37592 B09792.182;35690 B09792.214;35781 B09792.183;37612 B0979\
    2.201;37663 B09792.184;37613 B09792.210;37664 B09792.185;37741 B09792.202;37806 B09792.186"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08418 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-10117) 4194304, degreeTerms% "08418 1;0842\
    3 -1;17710 -1;19177 -2;20871 -1;19246 -1;26254 -2;30382 -1;19280 -1;26354 -2;30610 -1;2090\
    5 -1;30686 -2;36937 -1;32545 -1;32768 -2;33871 -1;35018 -1;37169 -2;37535 -1;35060 -1;3735\
    8 -2;37594 -1;35791 -1;37683 -2;37807 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08423 B09792.154;17710 B09792.155;19177 B09792.156;19177 B09792.157;20871 B09792.158;19246 B09\
    792.159;26254 B09792.160;26254 B09792.161;30382 B09792.162;19280 B09792.163;26354 B09792.164;2\
    6354 B09792.165;30610 B09792.166;20905 B09792.167;30686 B09792.168;30686 B09792.169;36937 B097\
    92.170;32545 B09792.171;32768 B09792.172;32768 B09792.173;33871 B09792.174;35018 B09792.175;37\
    169 B09792.176;37169 B09792.177;37535 B09792.178;35060 B09792.179;37358 B09792.180;37358 B0979\
    2.181;37594 B09792.182;35791 B09792.183;37683 B09792.184;37683 B09792.185;37807 B09792.186"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08418 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-476239) 67108864, degreeTerms% "08418 1;08\
    422 -1;18506 -1;19177 -1;20384 -1;20871 -1;25810 -1;26254 -1;28954 -1;30382 -1;25892 -1;26\
    354 -1;30470 -1;30610 -1;30549 -1;30686 -1;36882 -1;36937 -1;28703 -1;32768 -1;29936 -1;33\
    871 -1;37115 -1;37169 -1;37508 -1;37535 -1;37280 -1;37358 -1;37563 -1;37594 -1;37632 -1;37\
    683 -1;37742 -1;37807 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08422 B09792.221;18506 B09792.187;19177 B09792.156;20384 B09792.188;20871 B09792.158;25810 B09\
    792.189;26254 B09792.160;28954 B09792.190;30382 B09792.162;25892 B09792.191;26354 B09792.164;3\
    0470 B09792.192;30610 B09792.166;30549 B09792.193;30686 B09792.168;36882 B09792.194;36937 B097\
    92.170;28703 B09792.195;32768 B09792.172;29936 B09792.196;33871 B09792.174;37115 B09792.222;37\
    169 B09792.176;37508 B09792.223;37535 B09792.178;37280 B09792.199;37358 B09792.180;37563 B0979\
    2.200;37594 B09792.182;37632 B09792.201;37683 B09792.184;37742 B09792.202;37807 B09792.186"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09968
end
end
