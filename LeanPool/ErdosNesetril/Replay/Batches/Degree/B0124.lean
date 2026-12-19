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
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskMoves.Rows07488
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size6Mask00758
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P027
public import LeanPool.ErdosNesetril.Replay.Keys.P028
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P057

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section

/- ENReplay.Batches.Degree.B0124 -/
section
/- ENReplay.Batches.Degree.B0124 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows07936


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03318 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-207311) 16777216, degreeTerms% "03318 1;03319 -\
    1;12040 -1;13150 -1;13211 -1;14547 -1;13989 -2;14905 -2;14925 -2;15277 -2;15439 -1;15532 -1;15\
    544 -1;15721 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03319 B07872.104;12040 B07872.134;13150 B07872.125;13211 B07872.113;14547 B07872.114;13989 B07\
    872.132;14905 B07872.126;14925 B07872.115;15277 B07872.116;13989 B07872.135;14905 B07872.127;1\
    4925 B07872.117;15277 B07872.118;15439 B07872.133;15532 B07872.128;15544 B07872.119;15721 B078\
    72.120"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06824 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1134559) 33554432, degreeTerms% "06824 1;06829 \
    -1;16643 -1;17420 -1;18795 -2;19847 -2;23121 -1;23450 -1;22436 -1;24432 -1;26385 -2;27241 -2;3\
    0713 -1;31249 -1;25273 -1;25532 -1;28846 -2;29574 -2;31596 -1;31994 -1;32478 -1;33029 -1;3375\
    6 -2;34303 -2;34534 -1;34645 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06829 B07872.121;16643 B07872.136;17420 B07872.137;18795 B07872.138;19847 B07872.139;18795 B07\
    872.140;19847 B07872.141;23121 B07872.142;23450 B07872.143;22436 B07872.144;24432 B07872.145;2\
    6385 B07872.146;27241 B07872.147;26385 B07872.148;27241 B07872.149;30713 B07872.150;31249 B078\
    72.151;25273 B07872.152;25532 B07872.153;28846 B07872.154;29574 B07872.155;28846 B07872.156;29\
    574 B07872.157;31596 B07872.158;31994 B07872.159;32478 B07872.160;33029 B07872.161;33756 B0787\
    2.162;34303 B07872.163;33756 B07872.164;34303 B07872.165;34534 B07872.166;34645 B07872.167"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06824 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-230201) 67108864, degreeTerms% "06824 1;06828 -\
    1;17256 -1;17420 -1;19663 -2;19847 -2;23372 -1;23450 -1;24365 -1;24432 -1;27120 -2;27241 -2;31\
    187 -1;31249 -1;25454 -1;25532 -1;29417 -2;29574 -2;31932 -1;31994 -1;32960 -1;33029 -1;34198 \
    -2;34303 -2;34595 -1;34645 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06828 B07872.121;17256 B07872.168;17420 B07872.137;19663 B07872.169;19847 B07872.139;19663 B07\
    872.170;19847 B07872.141;23372 B07872.171;23450 B07872.143;24365 B07872.172;24432 B07872.145;2\
    7120 B07872.173;27241 B07872.147;27120 B07872.174;27241 B07872.149;31187 B07872.175;31249 B078\
    72.151;25454 B07872.176;25532 B07872.153;29417 B07872.177;29574 B07872.155;29417 B07872.178;29\
    574 B07872.157;31932 B07872.179;31994 B07872.159;32960 B07872.180;33029 B07872.161;34198 B0787\
    2.181;34303 B07872.163;34198 B07872.182;34303 B07872.165;34595 B07872.183;34645 B07872.167"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06824 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-36267) 4194304, degreeTerms% "06824 1;0682\
    7 -1;18569 -1;18795 -1;19663 -1;19847 -1;22845 -1;23121 -1;23372 -1;23450 -1;26228 -1;2638\
    5 -1;27120 -1;27241 -1;30661 -1;30713 -1;31187 -1;31249 -1;28713 -1;28846 -1;29417 -1;2957\
    4 -1;31544 -1;31596 -1;31932 -1;31994 -1;33665 -1;33756 -1;34198 -1;34303 -1;34462 -1;3453\
    4 -1;34595 -1;34645 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06827 B07872.184;18569 B07872.185;18795 B07872.138;19663 B07872.169;19847 B07872.139;22845 B07\
    872.186;23121 B07872.142;23372 B07872.171;23450 B07872.143;26228 B07872.187;26385 B07872.146;2\
    7120 B07872.173;27241 B07872.147;30661 B07872.188;30713 B07872.150;31187 B07872.175;31249 B078\
    72.151;28713 B07872.189;28846 B07872.154;29417 B07872.177;29574 B07872.155;31544 B07872.190;31\
    596 B07872.158;31932 B07872.179;31994 B07872.159;33665 B07872.191;33756 B07872.162;34198 B0787\
    2.181;34303 B07872.163;34462 B07872.192;34534 B07872.166;34595 B07872.183;34645 B07872.167"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-36267) 4194304, degreeTerms% "06824 1;0682\
    7 -1;18569 -1;18795 -1;19663 -1;19847 -1;22845 -1;23121 -1;23372 -1;23450 -1;26228 -1;2638\
    5 -1;27120 -1;27241 -1;30661 -1;30713 -1;31187 -1;31249 -1;28713 -1;28846 -1;29417 -1;2957\
    4 -1;31544 -1;31596 -1;31932 -1;31994 -1;33665 -1;33756 -1;34198 -1;34303 -1;34462 -1;3453\
    4 -1;34595 -1;34645 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06824 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-432541) 67108864, degreeTerms% "06824 1;06826 -\
    1;21990 -1;22436 -1;24365 -1;24432 -1;26228 -2;26385 -2;27120 -2;27241 -2;30661 -1;30713 -1;31\
    187 -1;31249 -1;32420 -1;32478 -1;32960 -1;33029 -1;33665 -2;33756 -2;34198 -2;34303 -2;34462 \
    -1;34534 -1;34595 -1;34645 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06826 B07872.121;21990 B07872.193;22436 B07872.144;24365 B07872.172;24432 B07872.145;26228 B07\
    872.187;26385 B07872.146;27120 B07872.173;27241 B07872.147;26228 B07872.194;26385 B07872.148;2\
    7120 B07872.174;27241 B07872.149;30661 B07872.188;30713 B07872.150;31187 B07872.175;31249 B078\
    72.151;32420 B07872.195;32478 B07872.160;32960 B07872.180;33029 B07872.161;33665 B07872.191;33\
    756 B07872.162;34198 B07872.181;34303 B07872.163;33665 B07872.196;33756 B07872.164;34198 B0787\
    2.182;34303 B07872.165;34462 B07872.192;34534 B07872.166;34595 B07872.183;34645 B07872.167"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06824 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-288429) 33554432, degreeTerms% "06824 1;06825 -\
    1;25089 -1;25273 -1;25454 -1;25532 -1;28713 -2;28846 -2;29417 -2;29574 -2;31544 -1;31596 -1;31\
    932 -1;31994 -1;32420 -1;32478 -1;32960 -1;33029 -1;33665 -2;33756 -2;34198 -2;34303 -2;34462 \
    -1;34534 -1;34595 -1;34645 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06825 B07872.121;25089 B07872.197;25273 B07872.152;25454 B07872.176;25532 B07872.153;28713 B07\
    872.189;28846 B07872.154;29417 B07872.177;29574 B07872.155;28713 B07872.198;28846 B07872.156;2\
    9417 B07872.178;29574 B07872.157;31544 B07872.190;31596 B07872.158;31932 B07872.179;31994 B078\
    72.159;32420 B07872.195;32478 B07872.160;32960 B07872.180;33029 B07872.161;33665 B07872.191;33\
    756 B07872.162;34198 B07872.181;34303 B07872.163;33665 B07872.196;33756 B07872.164;34198 B0787\
    2.182;34303 B07872.165;34462 B07872.192;34534 B07872.166;34595 B07872.183;34645 B07872.167"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06830 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (132009) 16777216, degreeTerms% "06830 1;0683\
    5 -1;16644 -1;17421 -1;18796 -2;19848 -2;23122 -1;23451 -1;22447 -1;24433 -1;26387 -2;2724\
    2 -2;30714 -1;31250 -1;25271 -1;25531 -1;28845 -2;29573 -2;31595 -1;31993 -1;32479 -1;3303\
    0 -1;33757 -2;34304 -2;34535 -1;34646 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06835 B07872.121;16644 B07872.136;17421 B07872.137;18796 B07872.138;19848 B07872.139;18796 B07\
    872.140;19848 B07872.141;23122 B07872.142;23451 B07872.143;22447 B07872.144;24433 B07872.145;2\
    6387 B07872.146;27242 B07872.147;26387 B07872.148;27242 B07872.149;30714 B07872.150;31250 B078\
    72.151;25271 B07872.152;25531 B07872.153;28845 B07872.154;29573 B07872.155;28845 B07872.156;29\
    573 B07872.157;31595 B07872.158;31993 B07872.159;32479 B07872.160;33030 B07872.161;33757 B0787\
    2.162;34304 B07872.163;33757 B07872.164;34304 B07872.165;34535 B07872.166;34646 B07872.167"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06830 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-30713) 8388608, degreeTerms% "06830 1;0683\
    4 -1;17257 -1;17421 -1;19664 -2;19848 -2;23373 -1;23451 -1;24367 -1;24433 -1;27122 -2;2724\
    2 -2;31188 -1;31250 -1;25453 -1;25531 -1;29416 -2;29573 -2;31931 -1;31993 -1;32961 -1;3303\
    0 -1;34199 -2;34304 -2;34596 -1;34646 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06834 B07872.121;17257 B07872.168;17421 B07872.137;19664 B07872.169;19848 B07872.139;19664 B07\
    872.170;19848 B07872.141;23373 B07872.171;23451 B07872.143;24367 B07872.172;24433 B07872.145;2\
    7122 B07872.173;27242 B07872.147;27122 B07872.174;27242 B07872.149;31188 B07872.175;31250 B078\
    72.151;25453 B07872.176;25531 B07872.153;29416 B07872.177;29573 B07872.155;29416 B07872.178;29\
    573 B07872.157;31931 B07872.179;31993 B07872.159;32961 B07872.180;33030 B07872.161;34199 B0787\
    2.181;34304 B07872.163;34199 B07872.182;34304 B07872.165;34596 B07872.183;34646 B07872.167"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06830 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-306147) 67108864, degreeTerms% "06830 1;06833 -\
    1;18570 -1;18796 -1;19664 -1;19848 -1;22846 -1;23122 -1;23373 -1;23451 -1;26230 -1;26387 -1;27\
    122 -1;27242 -1;30662 -1;30714 -1;31188 -1;31250 -1;28712 -1;28845 -1;29416 -1;29573 -1;31543 \
    -1;31595 -1;31931 -1;31993 -1;33666 -1;33757 -1;34199 -1;34304 -1;34463 -1;34535 -1;34596 -1;3\
    4646 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06833 B07872.184;18570 B07872.185;18796 B07872.138;19664 B07872.169;19848 B07872.139;22846 B07\
    872.186;23122 B07872.142;23373 B07872.171;23451 B07872.143;26230 B07872.187;26387 B07872.146;2\
    7122 B07872.173;27242 B07872.147;30662 B07872.188;30714 B07872.150;31188 B07872.175;31250 B078\
    72.151;28712 B07872.189;28845 B07872.154;29416 B07872.177;29573 B07872.155;31543 B07872.190;31\
    595 B07872.158;31931 B07872.179;31993 B07872.159;33666 B07872.191;33757 B07872.162;34199 B0787\
    2.181;34304 B07872.163;34463 B07872.192;34535 B07872.166;34596 B07872.183;34646 B07872.167"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-306147) 67108864, degreeTerms% "06830 1;06\
    833 -1;18570 -1;18796 -1;19664 -1;19848 -1;22846 -1;23122 -1;23373 -1;23451 -1;26230 -1;26\
    387 -1;27122 -1;27242 -1;30662 -1;30714 -1;31188 -1;31250 -1;28712 -1;28845 -1;29416 -1;29\
    573 -1;31543 -1;31595 -1;31931 -1;31993 -1;33666 -1;33757 -1;34199 -1;34304 -1;34463 -1;34\
    535 -1;34596 -1;34646 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06830 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (7967) 67108864, degreeTerms% "06830 1;0683\
    2 -1;21999 -1;22447 -1;24367 -1;24433 -1;26230 -2;26387 -2;27122 -2;27242 -2;30662 -1;3071\
    4 -1;31188 -1;31250 -1;32421 -1;32479 -1;32961 -1;33030 -1;33666 -2;33757 -2;34199 -2;3430\
    4 -2;34463 -1;34535 -1;34596 -1;34646 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06832 B07872.121;21999 B07872.193;22447 B07872.144;24367 B07872.172;24433 B07872.145;26230 B07\
    872.187;26387 B07872.146;27122 B07872.173;27242 B07872.147;26230 B07872.194;26387 B07872.148;2\
    7122 B07872.174;27242 B07872.149;30662 B07872.188;30714 B07872.150;31188 B07872.175;31250 B078\
    72.151;32421 B07872.195;32479 B07872.160;32961 B07872.180;33030 B07872.161;33666 B07872.191;33\
    757 B07872.162;34199 B07872.181;34304 B07872.163;33666 B07872.196;33757 B07872.164;34199 B0787\
    2.182;34304 B07872.165;34463 B07872.192;34535 B07872.166;34596 B07872.183;34646 B07872.167"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06830 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-474009) 67108864, degreeTerms% "06830 1;06831 \
    -1;25087 -1;25271 -1;25453 -1;25531 -1;28712 -2;28845 -2;29416 -2;29573 -2;31543 -1;31595 -1;3\
    1931 -1;31993 -1;32421 -1;32479 -1;32961 -1;33030 -1;33666 -2;33757 -2;34199 -2;34304 -2;3446\
    3 -1;34535 -1;34596 -1;34646 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06831 B07872.121;25087 B07872.197;25271 B07872.152;25453 B07872.176;25531 B07872.153;28712 B07\
    872.189;28845 B07872.154;29416 B07872.177;29573 B07872.155;28712 B07872.198;28845 B07872.156;2\
    9416 B07872.178;29573 B07872.157;31543 B07872.190;31595 B07872.158;31931 B07872.179;31993 B078\
    72.159;32421 B07872.195;32479 B07872.160;32961 B07872.180;33030 B07872.161;33666 B07872.191;33\
    757 B07872.162;34199 B07872.181;34304 B07872.163;33666 B07872.196;33757 B07872.164;34199 B0787\
    2.182;34304 B07872.165;34463 B07872.192;34535 B07872.166;34596 B07872.183;34646 B07872.167"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03296 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-35645) 4194304, degreeTerms% "03296 1;0330\
    0 -1;06842 -1;08145 -1;10765 -1;11615 -1;10772 -1;11622 -1;14082 -1;14407 -1;13226 -1;1454\
    6 -1;14919 -1;15269 -1;14933 -1;15276 -1;15539 -1;15714 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03300 B07872.104;06842 B07872.105;08145 B07872.106;10765 B07872.107;11615 B07872.108;10772 B07\
    872.109;11622 B07872.110;14082 B07872.111;14407 B07872.112;13226 B07872.113;14546 B07872.199;1\
    4919 B07872.115;15269 B07872.116;14933 B07872.117;15276 B07872.200;15539 B07872.119;15714 B078\
    72.120"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03296 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-21331) 67108864, degreeTerms% "03296 1;03305 -\
    1;06822 -1;08145 -1;10736 -1;11615 -1;10743 -1;11622 -1;14062 -1;14407 -1;13199 -1;14546 -1;14\
    890 -1;15269 -1;14911 -1;15276 -1;15525 -1;15714 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03305 B07872.104;06822 B07872.121;08145 B07872.106;10736 B07872.205;11615 B07872.108;10743 B07\
    872.123;11622 B07872.110;14062 B07872.124;14407 B07872.112;13199 B07872.125;14546 B07872.199;1\
    4890 B07872.206;15269 B07872.116;14911 B07872.127;15276 B07872.200;15525 B07872.128;15714 B078\
    72.120"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03296 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-27115) 67108864, degreeTerms% "03296 1;03299 -\
    1;08939 -1;10765 -1;10736 -1;11615 -1;13399 -1;14082 -1;14062 -1;14407 -1;13877 -1;14919 -1;14\
    890 -1;15269 -1;15432 -1;15539 -1;15525 -1;15714 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03299 B07872.104;08939 B07872.130;10736 B07872.205;10765 B07872.107;11615 B07872.108;13399 B07\
    872.131;14062 B07872.124;14082 B07872.111;14407 B07872.112;13877 B07872.132;14890 B07872.206;1\
    4919 B07872.115;15269 B07872.116;15432 B07872.133;15525 B07872.128;15539 B07872.119;15714 B078\
    72.120"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07936
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07952


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03296 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-56479) 16777216, degreeTerms% "03296 1;0329\
    8 -1;09038 -1;10772 -1;10743 -1;11622 -1;13399 -1;14082 -1;14062 -1;14407 -1;14034 -1;1493\
    3 -1;14911 -1;15276 -1;15432 -1;15539 -1;15525 -1;15714 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03298 B07872.104;09038 B07872.201;10743 B07872.123;10772 B07872.109;11622 B07872.110;13399 B07\
    872.131;14062 B07872.124;14082 B07872.111;14407 B07872.112;14034 B07872.135;14911 B07872.127;1\
    4933 B07872.117;15276 B07872.200;15432 B07872.133;15525 B07872.128;15539 B07872.119;15714 B078\
    72.120"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03296 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-28289) 67108864, degreeTerms% "03296 1;0329\
    7 -1;12093 -1;13226 -1;13199 -1;14546 -1;13877 -1;14919 -1;14890 -1;15269 -1;14034 -1;1493\
    3 -1;14911 -1;15276 -1;15432 -1;15539 -1;15525 -1;15714 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03297 B07872.104;12093 B07872.134;13199 B07872.125;13226 B07872.113;14546 B07872.199;13877 B07\
    872.132;14890 B07872.206;14919 B07872.115;15269 B07872.116;14034 B07872.135;14911 B07872.127;1\
    4933 B07872.117;15276 B07872.200;15432 B07872.133;15525 B07872.128;15539 B07872.119;15714 B078\
    72.120"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06836 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-70887) 33554432, degreeTerms% "06836 1;0684\
    2 -1;16645 -1;17422 -1;18797 -1;19849 -1;18798 -1;19850 -1;23123 -1;23452 -1;22450 -1;2443\
    4 -1;26388 -1;27243 -1;26390 -1;27244 -1;30715 -1;31252 -1;25274 -1;25534 -1;28847 -1;2957\
    6 -1;28848 -1;29577 -1;31597 -1;31996 -1;32482 -1;33034 -1;33761 -1;34309 -1;33762 -1;3431\
    0 -1;34539 -1;34651 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06842 B07872.121;16645 B07872.136;17422 B07872.137;18797 B07872.138;19849 B07872.139;18798 B07\
    872.140;19850 B07872.141;23123 B07872.142;23452 B07872.143;22450 B07872.144;24434 B07872.202;2\
    6388 B07872.146;27243 B07872.147;26390 B07872.148;27244 B07872.203;30715 B07872.150;31252 B078\
    72.151;25274 B07872.152;25534 B07872.153;28847 B07872.154;29576 B07872.155;28848 B07872.156;29\
    577 B07872.157;31597 B07872.158;31996 B07872.159;32482 B07872.160;33034 B07872.161;33761 B0787\
    2.162;34309 B07872.163;33762 B07872.164;34310 B07872.165;34539 B07872.166;34651 B07872.167"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06836 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-219469) 67108864, degreeTerms% "06836 1;06841 -\
    1;17255 -1;17422 -1;19665 -1;19849 -1;19666 -1;19850 -1;23374 -1;23452 -1;24369 -1;24434 -1;27\
    123 -1;27243 -1;27126 -1;27244 -1;31190 -1;31252 -1;25452 -1;25534 -1;29419 -1;29576 -1;29420 \
    -1;29577 -1;31934 -1;31996 -1;32965 -1;33034 -1;34204 -1;34309 -1;34205 -1;34310 -1;34601 -1;3\
    4651 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06841 B07872.121;17255 B07872.207;17422 B07872.137;19665 B07872.169;19849 B07872.139;19666 B07\
    872.170;19850 B07872.141;23374 B07872.171;23452 B07872.143;24369 B07872.172;24434 B07872.202;2\
    7123 B07872.173;27243 B07872.147;27126 B07872.174;27244 B07872.203;31190 B07872.175;31252 B078\
    72.151;25452 B07872.208;25534 B07872.153;29419 B07872.177;29576 B07872.155;29420 B07872.178;29\
    577 B07872.157;31934 B07872.179;31996 B07872.159;32965 B07872.180;33034 B07872.161;34204 B0787\
    2.181;34309 B07872.163;34205 B07872.182;34310 B07872.165;34601 B07872.183;34651 B07872.167"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06836 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (266661) 67108864, degreeTerms% "06836 1;0684\
    0 -1;18571 -1;18797 -1;19665 -1;19849 -1;22847 -1;23123 -1;23374 -1;23452 -1;26231 -1;2638\
    8 -1;27123 -1;27243 -1;30663 -1;30715 -1;31190 -1;31252 -1;28714 -1;28847 -1;29419 -1;2957\
    6 -1;31545 -1;31597 -1;31934 -1;31996 -1;33670 -1;33761 -1;34204 -1;34309 -1;34467 -1;3453\
    9 -1;34601 -1;34651 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06840 B07872.121;18571 B07872.185;18797 B07872.138;19665 B07872.169;19849 B07872.139;22847 B07\
    872.186;23123 B07872.142;23374 B07872.171;23452 B07872.143;26231 B07872.187;26388 B07872.146;2\
    7123 B07872.173;27243 B07872.147;30663 B07872.188;30715 B07872.150;31190 B07872.175;31252 B078\
    72.151;28714 B07872.189;28847 B07872.154;29419 B07872.177;29576 B07872.155;31545 B07872.190;31\
    597 B07872.158;31934 B07872.179;31996 B07872.159;33670 B07872.191;33761 B07872.162;34204 B0787\
    2.181;34309 B07872.163;34467 B07872.192;34539 B07872.166;34601 B07872.183;34651 B07872.167"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06836 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-200911) 16777216, degreeTerms% "06836 1;06839 -\
    1;18574 -1;18798 -1;19666 -1;19850 -1;22847 -1;23123 -1;23374 -1;23452 -1;26235 -1;26390 -1;27\
    126 -1;27244 -1;30663 -1;30715 -1;31190 -1;31252 -1;28715 -1;28848 -1;29420 -1;29577 -1;31545 \
    -1;31597 -1;31934 -1;31996 -1;33671 -1;33762 -1;34205 -1;34310 -1;34467 -1;34539 -1;34601 -1;3\
    4651 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06839 B07872.121;18574 B07872.204;18798 B07872.140;19666 B07872.170;19850 B07872.141;22847 B07\
    872.186;23123 B07872.142;23374 B07872.171;23452 B07872.143;26235 B07872.194;26390 B07872.148;2\
    7126 B07872.174;27244 B07872.203;30663 B07872.188;30715 B07872.150;31190 B07872.175;31252 B078\
    72.151;28715 B07872.198;28848 B07872.156;29420 B07872.178;29577 B07872.157;31545 B07872.190;31\
    597 B07872.158;31934 B07872.179;31996 B07872.159;33671 B07872.196;33762 B07872.164;34205 B0787\
    2.182;34310 B07872.165;34467 B07872.192;34539 B07872.166;34601 B07872.183;34651 B07872.167"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06836 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-558901) 33554432, degreeTerms% "06836 1;06838 -\
    1;22002 -1;22450 -1;24369 -1;24434 -1;26231 -1;26388 -1;27123 -1;27243 -1;26235 -1;26390 -1;27\
    126 -1;27244 -1;30663 -1;30715 -1;31190 -1;31252 -1;32424 -1;32482 -1;32965 -1;33034 -1;33670 \
    -1;33761 -1;34204 -1;34309 -1;33671 -1;33762 -1;34205 -1;34310 -1;34467 -1;34539 -1;34601 -1;3\
    4651 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06838 B07872.121;22002 B07872.193;22450 B07872.144;24369 B07872.172;24434 B07872.202;26231 B07\
    872.187;26388 B07872.146;27123 B07872.173;27243 B07872.147;26235 B07872.194;26390 B07872.148;2\
    7126 B07872.174;27244 B07872.203;30663 B07872.188;30715 B07872.150;31190 B07872.175;31252 B078\
    72.151;32424 B07872.195;32482 B07872.160;32965 B07872.180;33034 B07872.161;33670 B07872.191;33\
    761 B07872.162;34204 B07872.181;34309 B07872.163;33671 B07872.196;33762 B07872.164;34205 B0787\
    2.182;34310 B07872.165;34467 B07872.192;34539 B07872.166;34601 B07872.183;34651 B07872.167"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06836 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-313737) 33554432, degreeTerms% "06836 1;06837 -\
    1;25090 -1;25274 -1;25452 -1;25534 -1;28714 -1;28847 -1;29419 -1;29576 -1;28715 -1;28848 -1;29\
    420 -1;29577 -1;31545 -1;31597 -1;31934 -1;31996 -1;32424 -1;32482 -1;32965 -1;33034 -1;33670 \
    -1;33761 -1;34204 -1;34309 -1;33671 -1;33762 -1;34205 -1;34310 -1;34467 -1;34539 -1;34601 -1;3\
    4651 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06837 B07872.121;25090 B07872.197;25274 B07872.152;25452 B07872.208;25534 B07872.153;28714 B07\
    872.189;28847 B07872.154;29419 B07872.177;29576 B07872.155;28715 B07872.198;28848 B07872.156;2\
    9420 B07872.178;29577 B07872.157;31545 B07872.190;31597 B07872.158;31934 B07872.179;31996 B078\
    72.159;32424 B07872.195;32482 B07872.160;32965 B07872.180;33034 B07872.161;33670 B07872.191;33\
    761 B07872.162;34204 B07872.181;34309 B07872.163;33671 B07872.196;33762 B07872.164;34205 B0787\
    2.182;34310 B07872.165;34467 B07872.192;34539 B07872.166;34601 B07872.183;34651 B07872.167"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03314 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-310767) 33554432, degreeTerms% "03314 1;03317 -\
    1;06848 -1;08151 -1;10779 -2;11628 -2;14088 -1;14412 -1;13213 -1;14546 -1;14926 -2;15276 -2;15\
    545 -1;15720 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03317 B07872.104;06848 B07872.105;08151 B07872.106;10779 B07872.107;11628 B07872.108;10779 B07\
    872.109;11628 B07872.110;14088 B07872.111;14412 B07872.112;13213 B07872.113;14546 B07872.114;1\
    4926 B07872.115;15276 B07872.116;14926 B07872.117;15276 B07872.118;15545 B07872.119;15720 B078\
    72.120"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03314 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-409479) 67108864, degreeTerms% "03314 1;03321 -\
    1;06828 -1;08151 -1;10757 -2;11628 -2;14074 -1;14412 -1;13148 -1;14546 -1;14904 -2;15276 -2;15\
    531 -1;15720 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03321 B07872.104;06828 B07872.121;08151 B07872.106;10757 B07872.122;11628 B07872.108;10757 B07\
    872.123;11628 B07872.110;14074 B07872.124;14412 B07872.112;13148 B07872.125;14546 B07872.114;1\
    4904 B07872.126;15276 B07872.116;14904 B07872.127;15276 B07872.118;15531 B07872.128;15720 B078\
    72.120"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03314 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-557327) 67108864, degreeTerms% "03314 1;03316 \
    -1;09045 -1;10779 -1;10757 -1;11628 -1;13405 -1;14088 -1;14074 -1;14412 -1;13988 -1;14926 -1;1\
    4904 -1;15276 -1;15438 -1;15545 -1;15531 -1;15720 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03316 B07872.129;09045 B07872.130;10757 B07872.122;10779 B07872.107;11628 B07872.108;13405 B07\
    872.131;14074 B07872.124;14088 B07872.111;14412 B07872.112;13988 B07872.132;14904 B07872.126;1\
    4926 B07872.115;15276 B07872.116;15438 B07872.133;15531 B07872.128;15545 B07872.119;15720 B078\
    72.120"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-557327) 67108864, degreeTerms% "03314 1;03316 \
    -1;09045 -1;10779 -1;10757 -1;11628 -1;13405 -1;14088 -1;14074 -1;14412 -1;13988 -1;14926 -1;1\
    4904 -1;15276 -1;15438 -1;15545 -1;15531 -1;15720 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03314 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1096223) 67108864, degreeTerms% "03314 1;0\
    3315 -1;12039 -1;13213 -1;13148 -1;14546 -1;13988 -2;14926 -2;14904 -2;15276 -2;15438 -1;1\
    5545 -1;15531 -1;15720 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03315 B07872.104;12039 B07872.134;13148 B07872.125;13213 B07872.113;14546 B07872.114;13988 B07\
    872.132;14904 B07872.126;14926 B07872.115;15276 B07872.116;13988 B07872.135;14904 B07872.127;1\
    4926 B07872.117;15276 B07872.118;15438 B07872.133;15531 B07872.128;15545 B07872.119;15720 B078\
    72.120"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06843 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-823375) 67108864, degreeTerms% "06843 1;06848 \
    -1;16646 -1;17423 -1;18799 -2;19851 -2;23124 -1;23453 -1;22448 -1;24434 -1;26389 -2;27244 -2;3\
    0716 -1;31253 -1;25275 -1;25535 -1;28849 -2;29578 -2;31598 -1;31997 -1;32483 -1;33035 -1;3376\
    3 -2;34311 -2;34540 -1;34652 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06848 B07872.121;16646 B07872.136;17423 B07872.137;18799 B07872.138;19851 B07872.139;18799 B07\
    872.140;19851 B07872.141;23124 B07872.142;23453 B07872.143;22448 B07872.144;24434 B07872.145;2\
    6389 B07872.146;27244 B07872.147;26389 B07872.148;27244 B07872.149;30716 B07872.150;31253 B078\
    72.151;25275 B07872.152;25535 B07872.153;28849 B07872.154;29578 B07872.155;28849 B07872.156;29\
    578 B07872.157;31598 B07872.158;31997 B07872.159;32483 B07872.160;33035 B07872.161;33763 B0787\
    2.162;34311 B07872.163;33763 B07872.164;34311 B07872.165;34540 B07872.166;34652 B07872.167"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06843 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (143341) 67108864, degreeTerms% "06843 1;06847 -\
    1;17256 -1;17423 -1;19668 -2;19851 -2;23376 -1;23453 -1;24368 -1;24434 -1;27125 -2;27244 -2;31\
    191 -1;31253 -1;25454 -1;25535 -1;29421 -2;29578 -2;31935 -1;31997 -1;32966 -1;33035 -1;34206 \
    -2;34311 -2;34602 -1;34652 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06847 B07872.121;17256 B07872.207;17423 B07872.137;19668 B07872.169;19851 B07872.139;19668 B07\
    872.170;19851 B07872.141;23376 B07872.171;23453 B07872.143;24368 B07872.172;24434 B07872.145;2\
    7125 B07872.173;27244 B07872.147;27125 B07872.174;27244 B07872.149;31191 B07872.175;31253 B078\
    72.151;25454 B07872.208;25535 B07872.153;29421 B07872.177;29578 B07872.155;29421 B07872.178;29\
    578 B07872.157;31935 B07872.179;31997 B07872.159;32966 B07872.180;33035 B07872.161;34206 B0787\
    2.181;34311 B07872.163;34206 B07872.182;34311 B07872.165;34602 B07872.183;34652 B07872.167"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06843 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (120471) 67108864, degreeTerms% "06843 1;06846 -\
    1;18575 -1;18799 -1;19668 -1;19851 -1;22848 -1;23124 -1;23376 -1;23453 -1;26234 -1;26389 -1;27\
    125 -1;27244 -1;30664 -1;30716 -1;31191 -1;31253 -1;28716 -1;28849 -1;29421 -1;29578 -1;31546 \
    -1;31598 -1;31935 -1;31997 -1;33672 -1;33763 -1;34206 -1;34311 -1;34468 -1;34540 -1;34602 -1;3\
    4652 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06846 B07872.184;18575 B07872.185;18799 B07872.138;19668 B07872.169;19851 B07872.139;22848 B07\
    872.186;23124 B07872.142;23376 B07872.171;23453 B07872.143;26234 B07872.187;26389 B07872.146;2\
    7125 B07872.173;27244 B07872.147;30664 B07872.188;30716 B07872.150;31191 B07872.175;31253 B078\
    72.151;28716 B07872.189;28849 B07872.154;29421 B07872.177;29578 B07872.155;31546 B07872.190;31\
    598 B07872.158;31935 B07872.179;31997 B07872.159;33672 B07872.191;33763 B07872.162;34206 B0787\
    2.181;34311 B07872.163;34468 B07872.192;34540 B07872.166;34602 B07872.183;34652 B07872.167"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07952
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07968


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06843 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (120471) 67108864, degreeTerms% "06843 1;0684\
    6 -1;18575 -1;18799 -1;19668 -1;19851 -1;22848 -1;23124 -1;23376 -1;23453 -1;26234 -1;2638\
    9 -1;27125 -1;27244 -1;30664 -1;30716 -1;31191 -1;31253 -1;28716 -1;28849 -1;29421 -1;2957\
    8 -1;31546 -1;31598 -1;31935 -1;31997 -1;33672 -1;33763 -1;34206 -1;34311 -1;34468 -1;3454\
    0 -1;34602 -1;34652 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06846 B07872.184;18575 B07872.185;18799 B07872.138;19668 B07872.169;19851 B07872.139;22848 B07\
    872.186;23124 B07872.142;23376 B07872.171;23453 B07872.143;26234 B07872.187;26389 B07872.146;2\
    7125 B07872.173;27244 B07872.147;30664 B07872.188;30716 B07872.150;31191 B07872.175;31253 B078\
    72.151;28716 B07872.189;28849 B07872.154;29421 B07872.177;29578 B07872.155;31546 B07872.190;31\
    598 B07872.158;31935 B07872.179;31997 B07872.159;33672 B07872.191;33763 B07872.162;34206 B0787\
    2.181;34311 B07872.163;34468 B07872.192;34540 B07872.166;34602 B07872.183;34652 B07872.167"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06843 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (445987) 67108864, degreeTerms% "06843 1;0684\
    5 -1;22000 -1;22448 -1;24368 -1;24434 -1;26234 -2;26389 -2;27125 -2;27244 -2;30664 -1;3071\
    6 -1;31191 -1;31253 -1;32425 -1;32483 -1;32966 -1;33035 -1;33672 -2;33763 -2;34206 -2;3431\
    1 -2;34468 -1;34540 -1;34602 -1;34652 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06845 B07872.121;22000 B07872.193;22448 B07872.144;24368 B07872.172;24434 B07872.145;26234 B07\
    872.187;26389 B07872.146;27125 B07872.173;27244 B07872.147;26234 B07872.194;26389 B07872.148;2\
    7125 B07872.174;27244 B07872.149;30664 B07872.188;30716 B07872.150;31191 B07872.175;31253 B078\
    72.151;32425 B07872.195;32483 B07872.160;32966 B07872.180;33035 B07872.161;33672 B07872.191;33\
    763 B07872.162;34206 B07872.181;34311 B07872.163;33672 B07872.196;33763 B07872.164;34206 B0787\
    2.182;34311 B07872.165;34468 B07872.192;34540 B07872.166;34602 B07872.183;34652 B07872.167"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06843 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1068057) 67108864, degreeTerms% "06843 1;06844 \
    -1;25091 -1;25275 -1;25454 -1;25535 -1;28716 -2;28849 -2;29421 -2;29578 -2;31546 -1;31598 -1;3\
    1935 -1;31997 -1;32425 -1;32483 -1;32966 -1;33035 -1;33672 -2;33763 -2;34206 -2;34311 -2;3446\
    8 -1;34540 -1;34602 -1;34652 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06844 B07872.121;25091 B07872.197;25275 B07872.152;25454 B07872.208;25535 B07872.153;28716 B07\
    872.189;28849 B07872.154;29421 B07872.177;29578 B07872.155;28716 B07872.198;28849 B07872.156;2\
    9421 B07872.178;29578 B07872.157;31546 B07872.190;31598 B07872.158;31935 B07872.179;31997 B078\
    72.159;32425 B07872.195;32483 B07872.160;32966 B07872.180;33035 B07872.161;33672 B07872.191;33\
    763 B07872.162;34206 B07872.181;34311 B07872.163;33672 B07872.196;33763 B07872.164;34206 B0787\
    2.182;34311 B07872.165;34468 B07872.192;34540 B07872.166;34602 B07872.183;34652 B07872.167"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03330 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-29641) 2097152, degreeTerms% "03330 1;03333 -1;\
    06854 -1;08156 -1;10786 -2;11635 -2;14094 -1;14418 -1;13232 -1;14551 -1;14947 -2;15287 -2;1556\
    4 -1;15737 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03333 B07872.104;06854 B07872.105;08156 B07872.106;10786 B07872.107;11635 B07872.108;10786 B07\
    872.109;11635 B07872.110;14094 B07872.111;14418 B07872.112;13232 B07872.113;14551 B07872.199;1\
    4947 B07872.115;15287 B07872.116;14947 B07872.117;15287 B07872.118;15564 B07872.119;15737 B078\
    72.120"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03330 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-971207) 67108864, degreeTerms% "03330 1;03334 -\
    1;06853 -1;08156 -1;10785 -2;11635 -2;14093 -1;14418 -1;13230 -1;14551 -1;14946 -2;15287 -2;15\
    563 -1;15737 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03334 B07872.104;06853 B07872.121;08156 B07872.106;10785 B07872.122;11635 B07872.108;10785 B07\
    872.123;11635 B07872.110;14093 B07872.124;14418 B07872.112;13230 B07872.125;14551 B07872.199;1\
    4946 B07872.126;15287 B07872.116;14946 B07872.127;15287 B07872.118;15563 B07872.128;15737 B078\
    72.120"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03330 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-561435) 67108864, degreeTerms% "03330 1;03332 -\
    1;08986 -1;10786 -1;10785 -1;11635 -1;13409 -1;14094 -1;14093 -1;14418 -1;13923 -1;14947 -1;14\
    946 -1;15287 -1;15453 -1;15564 -1;15563 -1;15737 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03332 B07872.129;08986 B07872.130;10785 B07872.122;10786 B07872.107;11635 B07872.108;13409 B07\
    872.209;14093 B07872.124;14094 B07872.111;14418 B07872.112;13923 B07872.132;14946 B07872.126;1\
    4947 B07872.115;15287 B07872.116;15453 B07872.210;15563 B07872.128;15564 B07872.119;15737 B078\
    72.120"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-561435) 67108864, degreeTerms% "03330 1;03332 -\
    1;08986 -1;10786 -1;10785 -1;11635 -1;13409 -1;14094 -1;14093 -1;14418 -1;13923 -1;14947 -1;14\
    946 -1;15287 -1;15453 -1;15564 -1;15563 -1;15737 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03330 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-58601) 16777216, degreeTerms% "03330 1;0333\
    1 -1;12099 -1;13232 -1;13230 -1;14551 -1;13923 -2;14947 -2;14946 -2;15287 -2;15453 -1;1556\
    4 -1;15563 -1;15737 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03331 B07872.104;12099 B07872.134;13230 B07872.125;13232 B07872.113;14551 B07872.199;13923 B07\
    872.132;14946 B07872.126;14947 B07872.115;15287 B07872.116;13923 B07872.135;14946 B07872.127;1\
    4947 B07872.117;15287 B07872.118;15453 B07872.210;15563 B07872.128;15564 B07872.119;15737 B078\
    72.120"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06849 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (253323) 67108864, degreeTerms% "06849 1;0685\
    4 -1;16647 -1;17424 -1;18800 -2;19852 -2;23125 -1;23454 -1;22451 -1;24435 -1;26392 -2;2724\
    6 -2;30719 -1;31256 -1;25277 -1;25537 -1;28852 -2;29581 -2;31601 -1;32000 -1;32484 -1;3303\
    6 -1;33764 -2;34312 -2;34541 -1;34653 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06854 B07872.121;16647 B07872.136;17424 B07872.137;18800 B07872.138;19852 B07872.139;18800 B07\
    872.140;19852 B07872.141;23125 B07872.142;23454 B07872.143;22451 B07872.144;24435 B07872.202;2\
    6392 B07872.146;27246 B07872.147;26392 B07872.148;27246 B07872.149;30719 B07872.150;31256 B078\
    72.151;25277 B07872.152;25537 B07872.153;28852 B07872.154;29581 B07872.155;28852 B07872.156;29\
    581 B07872.157;31601 B07872.158;32000 B07872.159;32484 B07872.160;33036 B07872.161;33764 B0787\
    2.162;34312 B07872.163;33764 B07872.164;34312 B07872.165;34541 B07872.166;34653 B07872.167"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06849 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-359003) 67108864, degreeTerms% "06849 1;06853 -\
    1;17258 -1;17424 -1;19669 -2;19852 -2;23377 -1;23454 -1;24372 -1;24435 -1;27128 -2;27246 -2;31\
    194 -1;31256 -1;25456 -1;25537 -1;29424 -2;29581 -2;31938 -1;32000 -1;32967 -1;33036 -1;34207 \
    -2;34312 -2;34603 -1;34653 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06853 B07872.121;17258 B07872.168;17424 B07872.137;19669 B07872.169;19852 B07872.139;19669 B07\
    872.170;19852 B07872.141;23377 B07872.171;23454 B07872.143;24372 B07872.172;24435 B07872.202;2\
    7128 B07872.173;27246 B07872.147;27128 B07872.174;27246 B07872.149;31194 B07872.175;31256 B078\
    72.151;25456 B07872.176;25537 B07872.153;29424 B07872.177;29581 B07872.155;29424 B07872.178;29\
    581 B07872.157;31938 B07872.179;32000 B07872.159;32967 B07872.180;33036 B07872.161;34207 B0787\
    2.181;34312 B07872.163;34207 B07872.182;34312 B07872.165;34603 B07872.183;34653 B07872.167"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06849 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (72667) 16777216, degreeTerms% "06849 1;0685\
    2 -1;18572 -1;18800 -1;19669 -1;19852 -1;22849 -1;23125 -1;23377 -1;23454 -1;26233 -1;2639\
    2 -1;27128 -1;27246 -1;30667 -1;30719 -1;31194 -1;31256 -1;28719 -1;28852 -1;29424 -1;2958\
    1 -1;31549 -1;31601 -1;31938 -1;32000 -1;33673 -1;33764 -1;34207 -1;34312 -1;34469 -1;3454\
    1 -1;34603 -1;34653 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06852 B07872.184;18572 B07872.185;18800 B07872.138;19669 B07872.169;19852 B07872.139;22849 B07\
    872.186;23125 B07872.142;23377 B07872.171;23454 B07872.143;26233 B07872.187;26392 B07872.146;2\
    7128 B07872.173;27246 B07872.147;30667 B07872.188;30719 B07872.150;31194 B07872.175;31256 B078\
    72.151;28719 B07872.189;28852 B07872.154;29424 B07872.177;29581 B07872.155;31549 B07872.190;31\
    601 B07872.158;31938 B07872.179;32000 B07872.159;33673 B07872.191;33764 B07872.162;34207 B0787\
    2.181;34312 B07872.163;34469 B07872.192;34541 B07872.166;34603 B07872.183;34653 B07872.167"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (72667) 16777216, degreeTerms% "06849 1;0685\
    2 -1;18572 -1;18800 -1;19669 -1;19852 -1;22849 -1;23125 -1;23377 -1;23454 -1;26233 -1;2639\
    2 -1;27128 -1;27246 -1;30667 -1;30719 -1;31194 -1;31256 -1;28719 -1;28852 -1;29424 -1;2958\
    1 -1;31549 -1;31601 -1;31938 -1;32000 -1;33673 -1;33764 -1;34207 -1;34312 -1;34469 -1;3454\
    1 -1;34603 -1;34653 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06849 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (22413) 67108864, degreeTerms% "06849 1;0685\
    1 -1;22003 -1;22451 -1;24372 -1;24435 -1;26233 -2;26392 -2;27128 -2;27246 -2;30667 -1;3071\
    9 -1;31194 -1;31256 -1;32426 -1;32484 -1;32967 -1;33036 -1;33673 -2;33764 -2;34207 -2;3431\
    2 -2;34469 -1;34541 -1;34603 -1;34653 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06851 B07872.121;22003 B07872.193;22451 B07872.144;24372 B07872.172;24435 B07872.202;26233 B07\
    872.187;26392 B07872.146;27128 B07872.173;27246 B07872.147;26233 B07872.194;26392 B07872.148;2\
    7128 B07872.174;27246 B07872.149;30667 B07872.188;30719 B07872.150;31194 B07872.175;31256 B078\
    72.151;32426 B07872.195;32484 B07872.160;32967 B07872.180;33036 B07872.161;33673 B07872.191;33\
    764 B07872.162;34207 B07872.181;34312 B07872.163;33673 B07872.196;33764 B07872.164;34207 B0787\
    2.182;34312 B07872.165;34469 B07872.192;34541 B07872.166;34603 B07872.183;34653 B07872.167"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06849 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1665455) 67108864, degreeTerms% "06849 1;0\
    6850 -1;25093 -1;25277 -1;25456 -1;25537 -1;28719 -2;28852 -2;29424 -2;29581 -2;31549 -1;3\
    1601 -1;31938 -1;32000 -1;32426 -1;32484 -1;32967 -1;33036 -1;33673 -2;33764 -2;34207 -2;3\
    4312 -2;34469 -1;34541 -1;34603 -1;34653 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06850 B07872.121;25093 B07872.197;25277 B07872.152;25456 B07872.176;25537 B07872.153;28719 B07\
    872.189;28852 B07872.154;29424 B07872.177;29581 B07872.155;28719 B07872.198;28852 B07872.156;2\
    9424 B07872.178;29581 B07872.157;31549 B07872.190;31601 B07872.158;31938 B07872.179;32000 B078\
    72.159;32426 B07872.195;32484 B07872.160;32967 B07872.180;33036 B07872.161;33673 B07872.191;33\
    764 B07872.162;34207 B07872.181;34312 B07872.163;33673 B07872.196;33764 B07872.164;34207 B0787\
    2.182;34312 B07872.165;34469 B07872.192;34541 B07872.166;34603 B07872.183;34653 B07872.167"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03350 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-361817) 33554432, degreeTerms% "03350 1;03355 \
    -1;06861 -1;08162 -1;10732 -1;11641 -1;10798 -1;11686 -1;14108 -1;14424 -1;13239 -1;14557 -1;1\
    4886 -1;15294 -1;15020 -1;15365 -1;15570 -1;15743 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03355 B07872.104;06861 B07872.121;08162 B07872.106;10732 B07872.205;11641 B07872.108;10798 B07\
    872.123;11686 B07872.110;14108 B07872.124;14424 B07872.112;13239 B07872.125;14557 B07872.199;1\
    4886 B07872.206;15294 B07872.116;15020 B07872.127;15365 B07872.200;15570 B07872.128;15743 B078\
    72.120"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03350 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-191) 16384, degreeTerms% "03350 1;03354 -1;069\
    71 -1;08162 -1;10875 -1;11641 -1;10896 -1;11686 -1;14246 -1;14424 -1;13367 -1;14557 -1;15048 -\
    1;15294 -1;15107 -1;15365 -1;15637 -1;15743 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03354 B07872.104;06971 B07872.105;08162 B07872.106;10875 B07872.211;11641 B07872.108;10896 B07\
    872.109;11686 B07872.110;14246 B07872.111;14424 B07872.112;13367 B07872.113;14557 B07872.199;1\
    5048 B07872.212;15294 B07872.116;15107 B07872.117;15365 B07872.200;15637 B07872.119;15743 B078\
    72.120"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07968
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07984


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03350 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-45743) 4194304, degreeTerms% "03350 1;03353 -1;\
    08913 -1;10732 -1;10875 -1;11641 -1;13419 -1;14108 -1;14246 -1;14424 -1;13830 -1;14886 -1;1504\
    8 -1;15294 -1;15457 -1;15570 -1;15637 -1;15743 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03353 B07872.104;08913 B07872.130;10732 B07872.205;10875 B07872.211;11641 B07872.108;13419 B07\
    872.209;14108 B07872.124;14246 B07872.111;14424 B07872.112;13830 B07872.132;14886 B07872.206;1\
    5048 B07872.212;15294 B07872.116;15457 B07872.210;15570 B07872.128;15637 B07872.119;15743 B078\
    72.120"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03350 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-740013) 67108864, degreeTerms% "03350 1;03352 -\
    1;09053 -1;10798 -1;10896 -1;11686 -1;13419 -1;14108 -1;14246 -1;14424 -1;14042 -1;15020 -1;15\
    107 -1;15365 -1;15457 -1;15570 -1;15637 -1;15743 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03352 B07872.104;09053 B07872.201;10798 B07872.123;10896 B07872.109;11686 B07872.110;13419 B07\
    872.209;14108 B07872.124;14246 B07872.111;14424 B07872.112;14042 B07872.135;15020 B07872.127;1\
    5107 B07872.117;15365 B07872.200;15457 B07872.210;15570 B07872.128;15637 B07872.119;15743 B078\
    72.120"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03350 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-83299) 8388608, degreeTerms% "03350 1;03351 -1;\
    12106 -1;13239 -1;13367 -1;14557 -1;13830 -1;14886 -1;15048 -1;15294 -1;14042 -1;15020 -1;1510\
    7 -1;15365 -1;15457 -1;15570 -1;15637 -1;15743 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03351 B07872.104;12106 B07872.134;13239 B07872.125;13367 B07872.113;14557 B07872.199;13830 B07\
    872.132;14886 B07872.206;15048 B07872.212;15294 B07872.116;14042 B07872.135;15020 B07872.127;1\
    5107 B07872.117;15365 B07872.200;15457 B07872.210;15570 B07872.128;15637 B07872.119;15743 B078\
    72.120"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06855 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1773263) 67108864, degreeTerms% "06855 1;06\
    861 -1;16648 -1;17425 -1;18791 -1;19853 -1;18802 -1;19861 -1;23127 -1;23455 -1;22452 -1;24\
    436 -1;26382 -1;27247 -1;26404 -1;27259 -1;30720 -1;31257 -1;25286 -1;25547 -1;28864 -1;29\
    594 -1;28874 -1;29605 -1;31602 -1;32001 -1;32485 -1;33037 -1;33765 -1;34313 -1;33776 -1;34\
    325 -1;34542 -1;34654 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06861 B07872.121;16648 B07872.136;17425 B07872.137;18791 B07872.213;19853 B07872.139;18802 B07\
    872.140;19861 B07872.141;23127 B07872.142;23455 B07872.143;22452 B07872.144;24436 B07872.202;2\
    6382 B07872.214;27247 B07872.147;26404 B07872.148;27259 B07872.203;30720 B07872.150;31257 B078\
    72.151;25286 B07872.152;25547 B07872.153;28864 B07872.154;29594 B07872.155;28874 B07872.156;29\
    605 B07872.157;31602 B07872.158;32001 B07872.159;32485 B07872.160;33037 B07872.161;33765 B0787\
    2.162;34313 B07872.163;33776 B07872.164;34325 B07872.165;34542 B07872.166;34654 B07872.167"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06855 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1730803) 67108864, degreeTerms% "06855 1;06\
    860 -1;17259 -1;17425 -1;19671 -1;19853 -1;19681 -1;19861 -1;23379 -1;23455 -1;24381 -1;24\
    436 -1;27130 -1;27247 -1;27151 -1;27259 -1;31195 -1;31257 -1;25457 -1;25547 -1;29425 -1;29\
    594 -1;29436 -1;29605 -1;31939 -1;32001 -1;32968 -1;33037 -1;34208 -1;34313 -1;34220 -1;34\
    325 -1;34604 -1;34654 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06860 B07872.121;17259 B07872.168;17425 B07872.137;19671 B07872.169;19853 B07872.139;19681 B07\
    872.170;19861 B07872.141;23379 B07872.171;23455 B07872.143;24381 B07872.172;24436 B07872.202;2\
    7130 B07872.173;27247 B07872.147;27151 B07872.174;27259 B07872.203;31195 B07872.175;31257 B078\
    72.151;25457 B07872.176;25547 B07872.153;29425 B07872.177;29594 B07872.155;29436 B07872.178;29\
    605 B07872.157;31939 B07872.179;32001 B07872.159;32968 B07872.180;33037 B07872.161;34208 B0787\
    2.181;34313 B07872.163;34220 B07872.182;34325 B07872.165;34604 B07872.183;34654 B07872.167"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06855 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1570479) 67108864, degreeTerms% "06855 1;06\
    859 -1;18557 -1;18791 -1;19671 -1;19853 -1;22851 -1;23127 -1;23379 -1;23455 -1;26216 -1;26\
    382 -1;27130 -1;27247 -1;30668 -1;30720 -1;31195 -1;31257 -1;28720 -1;28864 -1;29425 -1;29\
    594 -1;31550 -1;31602 -1;31939 -1;32001 -1;33674 -1;33765 -1;34208 -1;34313 -1;34470 -1;34\
    542 -1;34604 -1;34654 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06859 B07872.121;18557 B07872.185;18791 B07872.213;19671 B07872.169;19853 B07872.139;22851 B07\
    872.186;23127 B07872.142;23379 B07872.171;23455 B07872.143;26216 B07872.187;26382 B07872.214;2\
    7130 B07872.173;27247 B07872.147;30668 B07872.188;30720 B07872.150;31195 B07872.175;31257 B078\
    72.151;28720 B07872.189;28864 B07872.154;29425 B07872.177;29594 B07872.155;31550 B07872.190;31\
    602 B07872.158;31939 B07872.179;32001 B07872.159;33674 B07872.191;33765 B07872.162;34208 B0787\
    2.181;34313 B07872.163;34470 B07872.192;34542 B07872.166;34604 B07872.183;34654 B07872.167"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06855 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2091725) 67108864, degreeTerms% "06855 1;06\
    858 -1;18576 -1;18802 -1;19681 -1;19861 -1;22851 -1;23127 -1;23379 -1;23455 -1;26246 -1;26\
    404 -1;27151 -1;27259 -1;30668 -1;30720 -1;31195 -1;31257 -1;28730 -1;28874 -1;29436 -1;29\
    605 -1;31550 -1;31602 -1;31939 -1;32001 -1;33685 -1;33776 -1;34220 -1;34325 -1;34470 -1;34\
    542 -1;34604 -1;34654 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06858 B07872.121;18576 B07872.204;18802 B07872.140;19681 B07872.170;19861 B07872.141;22851 B07\
    872.186;23127 B07872.142;23379 B07872.171;23455 B07872.143;26246 B07872.194;26404 B07872.148;2\
    7151 B07872.174;27259 B07872.203;30668 B07872.188;30720 B07872.150;31195 B07872.175;31257 B078\
    72.151;28730 B07872.198;28874 B07872.156;29436 B07872.178;29605 B07872.157;31550 B07872.190;31\
    602 B07872.158;31939 B07872.179;32001 B07872.159;33685 B07872.196;33776 B07872.164;34220 B0787\
    2.182;34325 B07872.165;34470 B07872.192;34542 B07872.166;34604 B07872.183;34654 B07872.167"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06855 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2398013) 67108864, degreeTerms% "06855 1;06\
    857 -1;22004 -1;22452 -1;24381 -1;24436 -1;26216 -1;26382 -1;27130 -1;27247 -1;26246 -1;26\
    404 -1;27151 -1;27259 -1;30668 -1;30720 -1;31195 -1;31257 -1;32427 -1;32485 -1;32968 -1;33\
    037 -1;33674 -1;33765 -1;34208 -1;34313 -1;33685 -1;33776 -1;34220 -1;34325 -1;34470 -1;34\
    542 -1;34604 -1;34654 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06857 B07872.121;22004 B07872.193;22452 B07872.144;24381 B07872.172;24436 B07872.202;26216 B07\
    872.187;26382 B07872.214;27130 B07872.173;27247 B07872.147;26246 B07872.194;26404 B07872.148;2\
    7151 B07872.174;27259 B07872.203;30668 B07872.188;30720 B07872.150;31195 B07872.175;31257 B078\
    72.151;32427 B07872.195;32485 B07872.160;32968 B07872.180;33037 B07872.161;33674 B07872.191;33\
    765 B07872.162;34208 B07872.181;34313 B07872.163;33685 B07872.196;33776 B07872.164;34220 B0787\
    2.182;34325 B07872.165;34470 B07872.192;34542 B07872.166;34604 B07872.183;34654 B07872.167"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06855 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1366155) 67108864, degreeTerms% "06855 1;06\
    856 -1;25101 -1;25286 -1;25457 -1;25547 -1;28720 -1;28864 -1;29425 -1;29594 -1;28730 -1;28\
    874 -1;29436 -1;29605 -1;31550 -1;31602 -1;31939 -1;32001 -1;32427 -1;32485 -1;32968 -1;33\
    037 -1;33674 -1;33765 -1;34208 -1;34313 -1;33685 -1;33776 -1;34220 -1;34325 -1;34470 -1;34\
    542 -1;34604 -1;34654 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06856 B07872.121;25101 B07872.197;25286 B07872.152;25457 B07872.176;25547 B07872.153;28720 B07\
    872.189;28864 B07872.154;29425 B07872.177;29594 B07872.155;28730 B07872.198;28874 B07872.156;2\
    9436 B07872.178;29605 B07872.157;31550 B07872.190;31602 B07872.158;31939 B07872.179;32001 B078\
    72.159;32427 B07872.195;32485 B07872.160;32968 B07872.180;33037 B07872.161;33674 B07872.191;33\
    765 B07872.162;34208 B07872.181;34313 B07872.163;33685 B07872.196;33776 B07872.164;34220 B0787\
    2.182;34325 B07872.165;34470 B07872.192;34542 B07872.166;34604 B07872.183;34654 B07872.167"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03367 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-544137) 33554432, degreeTerms% "03367 1;03371 -\
    1;06867 -1;08167 -1;10744 -2;11648 -2;14114 -1;14430 -1;13245 -1;14567 -1;14912 -2;15313 -2;15\
    575 -1;15748 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03371 B07872.104;06867 B07872.121;08167 B07872.106;10744 B07872.205;11648 B07872.108;10744 B07\
    872.215;11648 B07872.110;14114 B07872.124;14430 B07872.112;13245 B07872.125;14567 B07872.199;1\
    4912 B07872.206;15313 B07872.116;14912 B07872.216;15313 B07872.118;15575 B07872.128;15748 B078\
    72.120"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03367 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-163337) 33554432, degreeTerms% "03367 1;03370 \
    -1;06977 -1;08167 -1;10882 -2;11648 -2;14252 -1;14430 -1;13373 -1;14567 -1;15062 -2;15313 -2;1\
    5643 -1;15748 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03370 B07872.104;06977 B07872.105;08167 B07872.106;10882 B07872.107;11648 B07872.108;10882 B07\
    872.109;11648 B07872.110;14252 B07872.111;14430 B07872.112;13373 B07872.113;14567 B07872.199;1\
    5062 B07872.115;15313 B07872.116;15062 B07872.117;15313 B07872.118;15643 B07872.119;15748 B078\
    72.120"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03367 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-495087) 67108864, degreeTerms% "03367 1;03369 \
    -1;08947 -1;10744 -1;10882 -1;11648 -1;13425 -1;14114 -1;14252 -1;14430 -1;13885 -1;14912 -1;1\
    5062 -1;15313 -1;15463 -1;15575 -1;15643 -1;15748 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03369 B07872.129;08947 B07872.130;10744 B07872.205;10882 B07872.107;11648 B07872.108;13425 B07\
    872.131;14114 B07872.124;14252 B07872.111;14430 B07872.112;13885 B07872.132;14912 B07872.206;1\
    5062 B07872.115;15313 B07872.116;15463 B07872.133;15575 B07872.128;15643 B07872.119;15748 B078\
    72.120"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-495087) 67108864, degreeTerms% "03367 1;03369 \
    -1;08947 -1;10744 -1;10882 -1;11648 -1;13425 -1;14114 -1;14252 -1;14430 -1;13885 -1;14912 -1;1\
    5062 -1;15313 -1;15463 -1;15575 -1;15643 -1;15748 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03367 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-7049) 1048576, degreeTerms% "03367 1;03368 -1;\
    12112 -1;13245 -1;13373 -1;14567 -1;13885 -2;14912 -2;15062 -2;15313 -2;15463 -1;15575 -1;1564\
    3 -1;15748 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03368 B07872.104;12112 B07872.134;13245 B07872.125;13373 B07872.113;14567 B07872.199;13885 B07\
    872.132;14912 B07872.206;15062 B07872.115;15313 B07872.116;13885 B07872.135;14912 B07872.216;1\
    5062 B07872.117;15313 B07872.118;15463 B07872.133;15575 B07872.128;15643 B07872.119;15748 B078\
    72.120"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06862 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1298799) 67108864, degreeTerms% "06862 1;0\
    6867 -1;16649 -1;17426 -1;18793 -2;19854 -2;23128 -1;23456 -1;22453 -1;24438 -1;26386 -2;2\
    7250 -2;30721 -1;31258 -1;25287 -1;25548 -1;28865 -2;29595 -2;31603 -1;32002 -1;32486 -1;3\
    3038 -1;33766 -2;34314 -2;34543 -1;34655 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06867 B07872.121;16649 B07872.136;17426 B07872.137;18793 B07872.213;19854 B07872.139;18793 B07\
    872.217;19854 B07872.141;23128 B07872.142;23456 B07872.143;22453 B07872.144;24438 B07872.202;2\
    6386 B07872.214;27250 B07872.147;26386 B07872.218;27250 B07872.149;30721 B07872.150;31258 B078\
    72.151;25287 B07872.152;25548 B07872.153;28865 B07872.154;29595 B07872.155;28865 B07872.156;29\
    595 B07872.157;31603 B07872.158;32002 B07872.159;32486 B07872.160;33038 B07872.161;33766 B0787\
    2.162;34314 B07872.163;33766 B07872.164;34314 B07872.165;34543 B07872.166;34655 B07872.167"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06862 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-298389) 33554432, degreeTerms% "06862 1;06866 \
    -1;17260 -1;17426 -1;19672 -2;19854 -2;23380 -1;23456 -1;24382 -1;24438 -1;27132 -2;27250 -2;3\
    1196 -1;31258 -1;25458 -1;25548 -1;29426 -2;29595 -2;31940 -1;32002 -1;32969 -1;33038 -1;3420\
    9 -2;34314 -2;34605 -1;34655 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06866 B07872.121;17260 B07872.168;17426 B07872.137;19672 B07872.169;19854 B07872.139;19672 B07\
    872.170;19854 B07872.141;23380 B07872.171;23456 B07872.143;24382 B07872.172;24438 B07872.202;2\
    7132 B07872.173;27250 B07872.147;27132 B07872.174;27250 B07872.149;31196 B07872.175;31258 B078\
    72.151;25458 B07872.176;25548 B07872.153;29426 B07872.177;29595 B07872.155;29426 B07872.178;29\
    595 B07872.157;31940 B07872.179;32002 B07872.159;32969 B07872.180;33038 B07872.161;34209 B0787\
    2.181;34314 B07872.163;34209 B07872.182;34314 B07872.165;34605 B07872.183;34655 B07872.167"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07984
end
end

/- ENReplay.Batches.Degree.B0125 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows08000


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06862 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-89363) 67108864, degreeTerms% "06862 1;0686\
    5 -1;18559 -1;18793 -1;19672 -1;19854 -1;22852 -1;23128 -1;23380 -1;23456 -1;26219 -1;2638\
    6 -1;27132 -1;27250 -1;30669 -1;30721 -1;31196 -1;31258 -1;28721 -1;28865 -1;29426 -1;2959\
    5 -1;31551 -1;31603 -1;31940 -1;32002 -1;33675 -1;33766 -1;34209 -1;34314 -1;34471 -1;3454\
    3 -1;34605 -1;34655 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06865 B07872.184;18559 B07872.185;18793 B07872.213;19672 B07872.169;19854 B07872.139;22852 B07\
    872.186;23128 B07872.142;23380 B07872.171;23456 B07872.143;26219 B07872.187;26386 B07872.214;2\
    7132 B07872.173;27250 B07872.147;30669 B07872.188;30721 B07872.150;31196 B07872.175;31258 B078\
    72.151;28721 B07872.189;28865 B07872.154;29426 B07872.177;29595 B07872.155;31551 B07872.190;31\
    603 B07872.158;31940 B07872.179;32002 B07872.159;33675 B07872.191;33766 B07872.162;34209 B0787\
    2.181;34314 B07872.163;34471 B07872.192;34543 B07872.166;34605 B07872.183;34655 B07872.167"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-89363) 67108864, degreeTerms% "06862 1;0686\
    5 -1;18559 -1;18793 -1;19672 -1;19854 -1;22852 -1;23128 -1;23380 -1;23456 -1;26219 -1;2638\
    6 -1;27132 -1;27250 -1;30669 -1;30721 -1;31196 -1;31258 -1;28721 -1;28865 -1;29426 -1;2959\
    5 -1;31551 -1;31603 -1;31940 -1;32002 -1;33675 -1;33766 -1;34209 -1;34314 -1;34471 -1;3454\
    3 -1;34605 -1;34655 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06862 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-279225) 67108864, degreeTerms% "06862 1;06864 -\
    1;22005 -1;22453 -1;24382 -1;24438 -1;26219 -2;26386 -2;27132 -2;27250 -2;30669 -1;30721 -1;31\
    196 -1;31258 -1;32428 -1;32486 -1;32969 -1;33038 -1;33675 -2;33766 -2;34209 -2;34314 -2;34471 \
    -1;34543 -1;34605 -1;34655 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06864 B07872.121;22005 B07872.193;22453 B07872.144;24382 B07872.172;24438 B07872.202;26219 B07\
    872.187;26386 B07872.214;27132 B07872.173;27250 B07872.147;26219 B07872.194;26386 B07872.218;2\
    7132 B07872.174;27250 B07872.149;30669 B07872.188;30721 B07872.150;31196 B07872.175;31258 B078\
    72.151;32428 B07872.195;32486 B07872.160;32969 B07872.180;33038 B07872.161;33675 B07872.191;33\
    766 B07872.162;34209 B07872.181;34314 B07872.163;33675 B07872.196;33766 B07872.164;34209 B0787\
    2.182;34314 B07872.165;34471 B07872.192;34543 B07872.166;34605 B07872.183;34655 B07872.167"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06862 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-238659) 16777216, degreeTerms% "06862 1;06863 -\
    1;25102 -1;25287 -1;25458 -1;25548 -1;28721 -2;28865 -2;29426 -2;29595 -2;31551 -1;31603 -1;31\
    940 -1;32002 -1;32428 -1;32486 -1;32969 -1;33038 -1;33675 -2;33766 -2;34209 -2;34314 -2;34471 \
    -1;34543 -1;34605 -1;34655 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06863 B07872.121;25102 B07872.197;25287 B07872.152;25458 B07872.176;25548 B07872.153;28721 B07\
    872.189;28865 B07872.154;29426 B07872.177;29595 B07872.155;28721 B07872.198;28865 B07872.156;2\
    9426 B07872.178;29595 B07872.157;31551 B07872.190;31603 B07872.158;31940 B07872.179;32002 B078\
    72.159;32428 B07872.195;32486 B07872.160;32969 B07872.180;33038 B07872.161;33675 B07872.191;33\
    766 B07872.162;34209 B07872.181;34314 B07872.163;33675 B07872.196;33766 B07872.164;34209 B0787\
    2.182;34314 B07872.165;34471 B07872.192;34543 B07872.166;34605 B07872.183;34655 B07872.167"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03387 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-2573643) 67108864, degreeTerms% "03387 1;03392 \
    -1;06874 -1;08174 -1;10751 -1;11654 -1;10805 -1;11699 -1;14128 -1;14436 -1;13157 -1;14562 -1;1\
    4898 -1;15306 -1;14973 -1;15370 -1;15581 -1;15754 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03392 B07872.104;06874 B07872.121;08174 B07872.106;10751 B07872.205;11654 B07872.108;10805 B07\
    872.215;11699 B07872.110;14128 B07872.124;14436 B07872.112;13157 B07872.125;14562 B07872.114;1\
    4898 B07872.206;15306 B07872.116;14973 B07872.216;15370 B07872.118;15581 B07872.128;15754 B078\
    72.120"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03387 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-10645) 4194304, degreeTerms% "03387 1;03391 -1;\
    06984 -1;08174 -1;10889 -1;11654 -1;10903 -1;11699 -1;14259 -1;14436 -1;13335 -1;14562 -1;1505\
    5 -1;15306 -1;15081 -1;15370 -1;15650 -1;15754 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03391 B07872.104;06984 B07872.105;08174 B07872.106;10889 B07872.107;11654 B07872.108;10903 B07\
    872.109;11699 B07872.110;14259 B07872.111;14436 B07872.112;13335 B07872.113;14562 B07872.114;1\
    5055 B07872.115;15306 B07872.116;15081 B07872.117;15370 B07872.118;15650 B07872.119;15754 B078\
    72.120"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03387 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-255697) 33554432, degreeTerms% "03387 1;03390 -\
    1;08954 -1;10751 -1;10889 -1;11654 -1;13432 -1;14128 -1;14259 -1;14436 -1;13857 -1;14898 -1;15\
    055 -1;15306 -1;15470 -1;15581 -1;15650 -1;15754 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03390 B07872.104;08954 B07872.130;10751 B07872.205;10889 B07872.107;11654 B07872.108;13432 B07\
    872.131;14128 B07872.124;14259 B07872.111;14436 B07872.112;13857 B07872.132;14898 B07872.206;1\
    5055 B07872.115;15306 B07872.116;15470 B07872.133;15581 B07872.128;15650 B07872.119;15754 B078\
    72.120"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03387 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-75007) 8388608, degreeTerms% "03387 1;03389 -1;\
    09060 -1;10805 -1;10903 -1;11699 -1;13432 -1;14128 -1;14259 -1;14436 -1;13996 -1;14973 -1;1508\
    1 -1;15370 -1;15470 -1;15581 -1;15650 -1;15754 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03389 B07872.104;09060 B07872.201;10805 B07872.215;10903 B07872.109;11699 B07872.110;13432 B07\
    872.131;14128 B07872.124;14259 B07872.111;14436 B07872.112;13996 B07872.135;14973 B07872.216;1\
    5081 B07872.117;15370 B07872.118;15470 B07872.133;15581 B07872.128;15650 B07872.119;15754 B078\
    72.120"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03387 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1008063) 67108864, degreeTerms% "03387 1;03388 \
    -1;12047 -1;13157 -1;13335 -1;14562 -1;13857 -1;14898 -1;15055 -1;15306 -1;13996 -1;14973 -1;1\
    5081 -1;15370 -1;15470 -1;15581 -1;15650 -1;15754 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03388 B07872.104;12047 B07872.134;13157 B07872.125;13335 B07872.113;14562 B07872.114;13857 B07\
    872.132;14898 B07872.206;15055 B07872.115;15306 B07872.116;13996 B07872.135;14973 B07872.216;1\
    5081 B07872.117;15370 B07872.118;15470 B07872.133;15581 B07872.128;15650 B07872.119;15754 B078\
    72.120"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06868 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-515941) 67108864, degreeTerms% "06868 1;06874 -\
    1;16650 -1;17427 -1;18794 -1;19855 -1;18803 -1;19863 -1;23130 -1;23457 -1;22437 -1;24437 -1;26\
    384 -1;27249 -1;26396 -1;27260 -1;30722 -1;31259 -1;25288 -1;25550 -1;28867 -1;29597 -1;28876 \
    -1;29607 -1;31604 -1;32003 -1;32487 -1;33039 -1;33767 -1;34315 -1;33777 -1;34326 -1;34544 -1;3\
    4656 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06874 B07872.121;16650 B07872.136;17427 B07872.137;18794 B07872.213;19855 B07872.139;18803 B07\
    872.217;19863 B07872.141;23130 B07872.142;23457 B07872.143;22437 B07872.144;24437 B07872.145;2\
    6384 B07872.214;27249 B07872.147;26396 B07872.218;27260 B07872.149;30722 B07872.150;31259 B078\
    72.151;25288 B07872.152;25550 B07872.153;28867 B07872.154;29597 B07872.155;28876 B07872.156;29\
    607 B07872.157;31604 B07872.219;32003 B07872.220;32487 B07872.160;33039 B07872.161;33767 B0787\
    2.162;34315 B07872.163;33777 B07872.164;34326 B07872.165;34544 B07872.166;34656 B07872.167"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06868 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-802943) 67108864, degreeTerms% "06868 1;06\
    873 -1;17261 -1;17427 -1;19673 -1;19855 -1;19682 -1;19863 -1;23381 -1;23457 -1;24374 -1;24\
    437 -1;27131 -1;27249 -1;27142 -1;27260 -1;31197 -1;31259 -1;25460 -1;25550 -1;29428 -1;29\
    597 -1;29438 -1;29607 -1;31942 -1;32003 -1;32970 -1;33039 -1;34210 -1;34315 -1;34221 -1;34\
    326 -1;34606 -1;34656 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06873 B07872.121;17261 B07872.168;17427 B07872.137;19673 B07872.169;19855 B07872.139;19682 B07\
    872.170;19863 B07872.141;23381 B07872.171;23457 B07872.143;24374 B07872.172;24437 B07872.145;2\
    7131 B07872.173;27249 B07872.147;27142 B07872.174;27260 B07872.149;31197 B07872.175;31259 B078\
    72.151;25460 B07872.176;25550 B07872.153;29428 B07872.177;29597 B07872.155;29438 B07872.178;29\
    607 B07872.157;31942 B07872.179;32003 B07872.220;32970 B07872.180;33039 B07872.161;34210 B0787\
    2.181;34315 B07872.163;34221 B07872.182;34326 B07872.165;34606 B07872.183;34656 B07872.167"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06868 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-239657) 67108864, degreeTerms% "06868 1;06\
    872 -1;18560 -1;18794 -1;19673 -1;19855 -1;22853 -1;23130 -1;23381 -1;23457 -1;26218 -1;26\
    384 -1;27131 -1;27249 -1;30670 -1;30722 -1;31197 -1;31259 -1;28723 -1;28867 -1;29428 -1;29\
    597 -1;31553 -1;31604 -1;31942 -1;32003 -1;33676 -1;33767 -1;34210 -1;34315 -1;34472 -1;34\
    544 -1;34606 -1;34656 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06872 B07872.121;18560 B07872.185;18794 B07872.213;19673 B07872.169;19855 B07872.139;22853 B07\
    872.186;23130 B07872.142;23381 B07872.171;23457 B07872.143;26218 B07872.187;26384 B07872.214;2\
    7131 B07872.173;27249 B07872.147;30670 B07872.188;30722 B07872.150;31197 B07872.175;31259 B078\
    72.151;28723 B07872.189;28867 B07872.154;29428 B07872.177;29597 B07872.155;31553 B07872.190;31\
    604 B07872.219;31942 B07872.179;32003 B07872.220;33676 B07872.191;33767 B07872.162;34210 B0787\
    2.181;34315 B07872.163;34472 B07872.192;34544 B07872.166;34606 B07872.183;34656 B07872.167"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06868 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (50867) 16777216, degreeTerms% "06868 1;0687\
    1 -1;18577 -1;18803 -1;19682 -1;19863 -1;22853 -1;23130 -1;23381 -1;23457 -1;26238 -1;2639\
    6 -1;27142 -1;27260 -1;30670 -1;30722 -1;31197 -1;31259 -1;28732 -1;28876 -1;29438 -1;2960\
    7 -1;31553 -1;31604 -1;31942 -1;32003 -1;33686 -1;33777 -1;34221 -1;34326 -1;34472 -1;3454\
    4 -1;34606 -1;34656 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06871 B07872.121;18577 B07872.204;18803 B07872.217;19682 B07872.170;19863 B07872.141;22853 B07\
    872.186;23130 B07872.142;23381 B07872.171;23457 B07872.143;26238 B07872.194;26396 B07872.218;2\
    7142 B07872.174;27260 B07872.149;30670 B07872.188;30722 B07872.150;31197 B07872.175;31259 B078\
    72.151;28732 B07872.198;28876 B07872.156;29438 B07872.178;29607 B07872.157;31553 B07872.190;31\
    604 B07872.219;31942 B07872.179;32003 B07872.220;33686 B07872.196;33777 B07872.164;34221 B0787\
    2.182;34326 B07872.165;34472 B07872.192;34544 B07872.166;34606 B07872.183;34656 B07872.167"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06868 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-24295) 67108864, degreeTerms% "06868 1;06870 -\
    1;21991 -1;22437 -1;24374 -1;24437 -1;26218 -1;26384 -1;27131 -1;27249 -1;26238 -1;26396 -1;27\
    142 -1;27260 -1;30670 -1;30722 -1;31197 -1;31259 -1;32429 -1;32487 -1;32970 -1;33039 -1;33676 \
    -1;33767 -1;34210 -1;34315 -1;33686 -1;33777 -1;34221 -1;34326 -1;34472 -1;34544 -1;34606 -1;3\
    4656 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06870 B07872.121;21991 B07872.193;22437 B07872.144;24374 B07872.172;24437 B07872.145;26218 B07\
    872.187;26384 B07872.214;27131 B07872.173;27249 B07872.147;26238 B07872.194;26396 B07872.218;2\
    7142 B07872.174;27260 B07872.149;30670 B07872.188;30722 B07872.150;31197 B07872.175;31259 B078\
    72.151;32429 B07872.195;32487 B07872.160;32970 B07872.180;33039 B07872.161;33676 B07872.191;33\
    767 B07872.162;34210 B07872.181;34315 B07872.163;33686 B07872.196;33777 B07872.164;34221 B0787\
    2.182;34326 B07872.165;34472 B07872.192;34544 B07872.166;34606 B07872.183;34656 B07872.167"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06868 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (496353) 67108864, degreeTerms% "06868 1;06869 -\
    1;25103 -1;25288 -1;25460 -1;25550 -1;28723 -1;28867 -1;29428 -1;29597 -1;28732 -1;28876 -1;29\
    438 -1;29607 -1;31553 -1;31604 -1;31942 -1;32003 -1;32429 -1;32487 -1;32970 -1;33039 -1;33676 \
    -1;33767 -1;34210 -1;34315 -1;33686 -1;33777 -1;34221 -1;34326 -1;34472 -1;34544 -1;34606 -1;3\
    4656 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06869 B07872.121;25103 B07872.197;25288 B07872.152;25460 B07872.176;25550 B07872.153;28723 B07\
    872.189;28867 B07872.154;29428 B07872.177;29597 B07872.155;28732 B07872.198;28876 B07872.156;2\
    9438 B07872.178;29607 B07872.157;31553 B07872.190;31604 B07872.219;31942 B07872.179;32003 B078\
    72.220;32429 B07872.195;32487 B07872.160;32970 B07872.180;33039 B07872.161;33676 B07872.191;33\
    767 B07872.162;34210 B07872.181;34315 B07872.163;33686 B07872.196;33777 B07872.164;34221 B0787\
    2.182;34326 B07872.165;34472 B07872.192;34544 B07872.166;34606 B07872.183;34656 B07872.167"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06875 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-633107) 33554432, degreeTerms% "06875 1;06\
    881 -1;16651 -1;17428 -1;18796 -1;19856 -1;18804 -1;19864 -1;23131 -1;23458 -1;22455 -1;24\
    439 -1;26387 -1;27251 -1;26405 -1;27261 -1;30723 -1;31260 -1;25279 -1;25549 -1;28866 -1;29\
    596 -1;28875 -1;29606 -1;31604 -1;32003 -1;32488 -1;33040 -1;33768 -1;34316 -1;33778 -1;34\
    327 -1;34545 -1;34657 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06881 B07872.121;16651 B07872.136;17428 B07872.137;18796 B07872.213;19856 B07872.139;18804 B07\
    872.140;19864 B07872.141;23131 B07872.142;23458 B07872.143;22455 B07872.144;24439 B07872.202;2\
    6387 B07872.214;27251 B07872.147;26405 B07872.148;27261 B07872.203;30723 B07872.150;31260 B078\
    72.151;25279 B07872.152;25549 B07872.153;28866 B07872.154;29596 B07872.155;28875 B07872.156;29\
    606 B07872.157;31604 B07872.158;32003 B07872.159;32488 B07872.160;33040 B07872.161;33768 B0787\
    2.162;34316 B07872.163;33778 B07872.164;34327 B07872.165;34545 B07872.166;34657 B07872.167"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08000
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08016


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06875 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (238507) 67108864, degreeTerms% "06875 1;0688\
    0 -1;17262 -1;17428 -1;19674 -1;19856 -1;19683 -1;19864 -1;23382 -1;23458 -1;24383 -1;2443\
    9 -1;27133 -1;27251 -1;27152 -1;27261 -1;31198 -1;31260 -1;25459 -1;25549 -1;29427 -1;2959\
    6 -1;29437 -1;29606 -1;31941 -1;32003 -1;32971 -1;33040 -1;34211 -1;34316 -1;34222 -1;3432\
    7 -1;34607 -1;34657 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06880 B07872.121;17262 B07872.168;17428 B07872.137;19674 B07872.169;19856 B07872.139;19683 B07\
    872.170;19864 B07872.141;23382 B07872.171;23458 B07872.143;24383 B07872.172;24439 B07872.202;2\
    7133 B07872.173;27251 B07872.147;27152 B07872.174;27261 B07872.203;31198 B07872.175;31260 B078\
    72.151;25459 B07872.176;25549 B07872.153;29427 B07872.177;29596 B07872.155;29437 B07872.178;29\
    606 B07872.157;31941 B07872.179;32003 B07872.159;32971 B07872.180;33040 B07872.161;34211 B0787\
    2.181;34316 B07872.163;34222 B07872.182;34327 B07872.165;34607 B07872.183;34657 B07872.167"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06875 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-75149) 33554432, degreeTerms% "06875 1;0687\
    9 -1;18561 -1;18796 -1;19674 -1;19856 -1;22854 -1;23131 -1;23382 -1;23458 -1;26220 -1;2638\
    7 -1;27133 -1;27251 -1;30671 -1;30723 -1;31198 -1;31260 -1;28722 -1;28866 -1;29427 -1;2959\
    6 -1;31552 -1;31604 -1;31941 -1;32003 -1;33677 -1;33768 -1;34211 -1;34316 -1;34473 -1;3454\
    5 -1;34607 -1;34657 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06879 B07872.121;18561 B07872.185;18796 B07872.213;19674 B07872.169;19856 B07872.139;22854 B07\
    872.186;23131 B07872.142;23382 B07872.171;23458 B07872.143;26220 B07872.187;26387 B07872.214;2\
    7133 B07872.173;27251 B07872.147;30671 B07872.188;30723 B07872.150;31198 B07872.175;31260 B078\
    72.151;28722 B07872.189;28866 B07872.154;29427 B07872.177;29596 B07872.155;31552 B07872.190;31\
    604 B07872.158;31941 B07872.179;32003 B07872.159;33677 B07872.191;33768 B07872.162;34211 B0787\
    2.181;34316 B07872.163;34473 B07872.192;34545 B07872.166;34607 B07872.183;34657 B07872.167"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06875 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-226815) 67108864, degreeTerms% "06875 1;06878 -\
    1;18578 -1;18804 -1;19683 -1;19864 -1;22854 -1;23131 -1;23382 -1;23458 -1;26247 -1;26405 -1;27\
    152 -1;27261 -1;30671 -1;30723 -1;31198 -1;31260 -1;28731 -1;28875 -1;29437 -1;29606 -1;31552 \
    -1;31604 -1;31941 -1;32003 -1;33687 -1;33778 -1;34222 -1;34327 -1;34473 -1;34545 -1;34607 -1;3\
    4657 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06878 B07872.121;18578 B07872.204;18804 B07872.140;19683 B07872.170;19864 B07872.141;22854 B07\
    872.186;23131 B07872.142;23382 B07872.171;23458 B07872.143;26247 B07872.194;26405 B07872.148;2\
    7152 B07872.174;27261 B07872.203;30671 B07872.188;30723 B07872.150;31198 B07872.175;31260 B078\
    72.151;28731 B07872.198;28875 B07872.156;29437 B07872.178;29606 B07872.157;31552 B07872.190;31\
    604 B07872.158;31941 B07872.179;32003 B07872.159;33687 B07872.196;33778 B07872.164;34222 B0787\
    2.182;34327 B07872.165;34473 B07872.192;34545 B07872.166;34607 B07872.183;34657 B07872.167"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06875 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-230627) 33554432, degreeTerms% "06875 1;06877 -\
    1;22006 -1;22455 -1;24383 -1;24439 -1;26220 -1;26387 -1;27133 -1;27251 -1;26247 -1;26405 -1;27\
    152 -1;27261 -1;30671 -1;30723 -1;31198 -1;31260 -1;32430 -1;32488 -1;32971 -1;33040 -1;33677 \
    -1;33768 -1;34211 -1;34316 -1;33687 -1;33778 -1;34222 -1;34327 -1;34473 -1;34545 -1;34607 -1;3\
    4657 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06877 B07872.121;22006 B07872.193;22455 B07872.144;24383 B07872.172;24439 B07872.202;26220 B07\
    872.187;26387 B07872.214;27133 B07872.173;27251 B07872.147;26247 B07872.194;26405 B07872.148;2\
    7152 B07872.174;27261 B07872.203;30671 B07872.188;30723 B07872.150;31198 B07872.175;31260 B078\
    72.151;32430 B07872.195;32488 B07872.160;32971 B07872.180;33040 B07872.161;33677 B07872.191;33\
    768 B07872.162;34211 B07872.181;34316 B07872.163;33687 B07872.196;33778 B07872.164;34222 B0787\
    2.182;34327 B07872.165;34473 B07872.192;34545 B07872.166;34607 B07872.183;34657 B07872.167"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06875 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (604461) 67108864, degreeTerms% "06875 1;0687\
    6 -1;25095 -1;25279 -1;25459 -1;25549 -1;28722 -1;28866 -1;29427 -1;29596 -1;28731 -1;2887\
    5 -1;29437 -1;29606 -1;31552 -1;31604 -1;31941 -1;32003 -1;32430 -1;32488 -1;32971 -1;3304\
    0 -1;33677 -1;33768 -1;34211 -1;34316 -1;33687 -1;33778 -1;34222 -1;34327 -1;34473 -1;3454\
    5 -1;34607 -1;34657 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06876 B07872.121;25095 B07872.197;25279 B07872.152;25459 B07872.176;25549 B07872.153;28722 B07\
    872.189;28866 B07872.154;29427 B07872.177;29596 B07872.155;28731 B07872.198;28875 B07872.156;2\
    9437 B07872.178;29606 B07872.157;31552 B07872.190;31604 B07872.158;31941 B07872.179;32003 B078\
    72.159;32430 B07872.195;32488 B07872.160;32971 B07872.180;33040 B07872.161;33677 B07872.191;33\
    768 B07872.162;34211 B07872.181;34316 B07872.163;33687 B07872.196;33778 B07872.164;34222 B0787\
    2.182;34327 B07872.165;34473 B07872.192;34545 B07872.166;34607 B07872.183;34657 B07872.167"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03403 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-553307) 33554432, degreeTerms% "03403 1;03407 -\
    1;06888 -1;08179 -1;10765 -1;11659 -1;10817 -1;11705 -1;14135 -1;14441 -1;13273 -1;14572 -1;14\
    919 -1;15319 -1;15039 -1;15376 -1;15588 -1;15760 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03407 B07872.104;06888 B07872.105;08179 B07872.106;10765 B07872.211;11659 B07872.108;10817 B07\
    872.109;11705 B07872.110;14135 B07872.111;14441 B07872.112;13273 B07872.113;14572 B07872.199;1\
    4919 B07872.212;15319 B07872.116;15039 B07872.117;15376 B07872.200;15588 B07872.119;15760 B078\
    72.120"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03403 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-128561) 33554432, degreeTerms% "03403 1;03408 -\
    1;06887 -1;08179 -1;10763 -1;11659 -1;10816 -1;11705 -1;14134 -1;14441 -1;13271 -1;14572 -1;14\
    917 -1;15319 -1;15038 -1;15376 -1;15587 -1;15760 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03408 B07872.104;06887 B07872.121;08179 B07872.106;10763 B07872.205;11659 B07872.108;10816 B07\
    872.123;11705 B07872.110;14134 B07872.124;14441 B07872.112;13271 B07872.125;14572 B07872.199;1\
    4917 B07872.206;15319 B07872.116;15038 B07872.127;15376 B07872.200;15587 B07872.128;15760 B078\
    72.120"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03403 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-376945) 67108864, degreeTerms% "03403 1;03406 -\
    1;08919 -1;10765 -1;10763 -1;11659 -1;13423 -1;14135 -1;14134 -1;14441 -1;13836 -1;14919 -1;14\
    917 -1;15319 -1;15460 -1;15588 -1;15587 -1;15760 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03406 B07872.104;08919 B07872.130;10763 B07872.205;10765 B07872.211;11659 B07872.108;13423 B07\
    872.209;14134 B07872.124;14135 B07872.111;14441 B07872.112;13836 B07872.132;14917 B07872.206;1\
    4919 B07872.212;15319 B07872.116;15460 B07872.210;15587 B07872.128;15588 B07872.119;15760 B078\
    72.120"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03403 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-19705) 16777216, degreeTerms% "03403 1;0340\
    5 -1;09066 -1;10817 -1;10816 -1;11705 -1;13423 -1;14135 -1;14134 -1;14441 -1;14048 -1;1503\
    9 -1;15038 -1;15376 -1;15460 -1;15588 -1;15587 -1;15760 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03405 B07872.104;09066 B07872.201;10816 B07872.123;10817 B07872.109;11705 B07872.110;13423 B07\
    872.209;14134 B07872.124;14135 B07872.111;14441 B07872.112;14048 B07872.135;15038 B07872.127;1\
    5039 B07872.117;15376 B07872.200;15460 B07872.210;15587 B07872.128;15588 B07872.119;15760 B078\
    72.120"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03403 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-237599) 67108864, degreeTerms% "03403 1;03404 -\
    1;12118 -1;13273 -1;13271 -1;14572 -1;13836 -1;14919 -1;14917 -1;15319 -1;14048 -1;15039 -1;15\
    038 -1;15376 -1;15460 -1;15588 -1;15587 -1;15760 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03404 B07872.104;12118 B07872.134;13271 B07872.125;13273 B07872.113;14572 B07872.199;13836 B07\
    872.132;14917 B07872.206;14919 B07872.212;15319 B07872.116;14048 B07872.135;15038 B07872.127;1\
    5039 B07872.117;15376 B07872.200;15460 B07872.210;15587 B07872.128;15588 B07872.119;15760 B078\
    72.120"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06882 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-224327) 67108864, degreeTerms% "06882 1;06\
    888 -1;16652 -1;17429 -1;18797 -1;19857 -1;18806 -1;19866 -1;23132 -1;23459 -1;22458 -1;24\
    440 -1;26388 -1;27252 -1;26408 -1;27264 -1;30724 -1;31262 -1;25289 -1;25552 -1;28868 -1;29\
    599 -1;28878 -1;29610 -1;31605 -1;32005 -1;32491 -1;33044 -1;33772 -1;34321 -1;33783 -1;34\
    333 -1;34550 -1;34662 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06888 B07872.121;16652 B07872.136;17429 B07872.137;18797 B07872.213;19857 B07872.139;18806 B07\
    872.140;19866 B07872.141;23132 B07872.142;23459 B07872.143;22458 B07872.144;24440 B07872.202;2\
    6388 B07872.214;27252 B07872.147;26408 B07872.148;27264 B07872.203;30724 B07872.150;31262 B078\
    72.151;25289 B07872.152;25552 B07872.153;28868 B07872.154;29599 B07872.155;28878 B07872.156;29\
    610 B07872.157;31605 B07872.158;32005 B07872.159;32491 B07872.160;33044 B07872.161;33772 B0787\
    2.162;34321 B07872.163;33783 B07872.164;34333 B07872.165;34550 B07872.166;34662 B07872.167"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06882 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1492211) 67108864, degreeTerms% "06882 1;0\
    6887 -1;17263 -1;17429 -1;19675 -1;19857 -1;19685 -1;19866 -1;23383 -1;23459 -1;24385 -1;2\
    4440 -1;27134 -1;27252 -1;27156 -1;27264 -1;31200 -1;31262 -1;25462 -1;25552 -1;29430 -1;2\
    9599 -1;29441 -1;29610 -1;31944 -1;32005 -1;32975 -1;33044 -1;34216 -1;34321 -1;34228 -1;3\
    4333 -1;34612 -1;34662 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06887 B07872.121;17263 B07872.168;17429 B07872.137;19675 B07872.169;19857 B07872.139;19685 B07\
    872.170;19866 B07872.141;23383 B07872.171;23459 B07872.143;24385 B07872.172;24440 B07872.202;2\
    7134 B07872.173;27252 B07872.147;27156 B07872.174;27264 B07872.203;31200 B07872.175;31262 B078\
    72.151;25462 B07872.176;25552 B07872.153;29430 B07872.177;29599 B07872.155;29441 B07872.178;29\
    610 B07872.157;31944 B07872.179;32005 B07872.159;32975 B07872.180;33044 B07872.161;34216 B0787\
    2.181;34321 B07872.163;34228 B07872.182;34333 B07872.165;34612 B07872.183;34662 B07872.167"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06882 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-140475) 33554432, degreeTerms% "06882 1;06\
    886 -1;18562 -1;18797 -1;19675 -1;19857 -1;22855 -1;23132 -1;23383 -1;23459 -1;26221 -1;26\
    388 -1;27134 -1;27252 -1;30672 -1;30724 -1;31200 -1;31262 -1;28724 -1;28868 -1;29430 -1;29\
    599 -1;31554 -1;31605 -1;31944 -1;32005 -1;33681 -1;33772 -1;34216 -1;34321 -1;34478 -1;34\
    550 -1;34612 -1;34662 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06886 B07872.121;18562 B07872.185;18797 B07872.213;19675 B07872.169;19857 B07872.139;22855 B07\
    872.186;23132 B07872.142;23383 B07872.171;23459 B07872.143;26221 B07872.187;26388 B07872.214;2\
    7134 B07872.173;27252 B07872.147;30672 B07872.188;30724 B07872.150;31200 B07872.175;31262 B078\
    72.151;28724 B07872.189;28868 B07872.154;29430 B07872.177;29599 B07872.155;31554 B07872.190;31\
    605 B07872.158;31944 B07872.179;32005 B07872.159;33681 B07872.191;33772 B07872.162;34216 B0787\
    2.181;34321 B07872.163;34478 B07872.192;34550 B07872.166;34612 B07872.183;34662 B07872.167"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06882 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-78139) 16777216, degreeTerms% "06882 1;06885 -\
    1;18582 -1;18806 -1;19685 -1;19866 -1;22855 -1;23132 -1;23383 -1;23459 -1;26252 -1;26408 -1;27\
    156 -1;27264 -1;30672 -1;30724 -1;31200 -1;31262 -1;28734 -1;28878 -1;29441 -1;29610 -1;31554 \
    -1;31605 -1;31944 -1;32005 -1;33692 -1;33783 -1;34228 -1;34333 -1;34478 -1;34550 -1;34612 -1;3\
    4662 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06885 B07872.121;18582 B07872.204;18806 B07872.140;19685 B07872.170;19866 B07872.141;22855 B07\
    872.186;23132 B07872.142;23383 B07872.171;23459 B07872.143;26252 B07872.194;26408 B07872.148;2\
    7156 B07872.174;27264 B07872.203;30672 B07872.188;30724 B07872.150;31200 B07872.175;31262 B078\
    72.151;28734 B07872.198;28878 B07872.156;29441 B07872.178;29610 B07872.157;31554 B07872.190;31\
    605 B07872.158;31944 B07872.179;32005 B07872.159;33692 B07872.196;33783 B07872.164;34228 B0787\
    2.182;34333 B07872.165;34478 B07872.192;34550 B07872.166;34612 B07872.183;34662 B07872.167"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06882 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (92681) 16777216, degreeTerms% "06882 1;0688\
    4 -1;22009 -1;22458 -1;24385 -1;24440 -1;26221 -1;26388 -1;27134 -1;27252 -1;26252 -1;2640\
    8 -1;27156 -1;27264 -1;30672 -1;30724 -1;31200 -1;31262 -1;32433 -1;32491 -1;32975 -1;3304\
    4 -1;33681 -1;33772 -1;34216 -1;34321 -1;33692 -1;33783 -1;34228 -1;34333 -1;34478 -1;3455\
    0 -1;34612 -1;34662 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06884 B07872.121;22009 B07872.193;22458 B07872.144;24385 B07872.172;24440 B07872.202;26221 B07\
    872.187;26388 B07872.214;27134 B07872.173;27252 B07872.147;26252 B07872.194;26408 B07872.148;2\
    7156 B07872.174;27264 B07872.203;30672 B07872.188;30724 B07872.150;31200 B07872.175;31262 B078\
    72.151;32433 B07872.195;32491 B07872.160;32975 B07872.180;33044 B07872.161;33681 B07872.191;33\
    772 B07872.162;34216 B07872.181;34321 B07872.163;33692 B07872.196;33783 B07872.164;34228 B0787\
    2.182;34333 B07872.165;34478 B07872.192;34550 B07872.166;34612 B07872.183;34662 B07872.167"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06882 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-25263) 4194304, degreeTerms% "06882 1;0688\
    3 -1;25104 -1;25289 -1;25462 -1;25552 -1;28724 -1;28868 -1;29430 -1;29599 -1;28734 -1;2887\
    8 -1;29441 -1;29610 -1;31554 -1;31605 -1;31944 -1;32005 -1;32433 -1;32491 -1;32975 -1;3304\
    4 -1;33681 -1;33772 -1;34216 -1;34321 -1;33692 -1;33783 -1;34228 -1;34333 -1;34478 -1;3455\
    0 -1;34612 -1;34662 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06883 B07872.121;25104 B07872.197;25289 B07872.152;25462 B07872.176;25552 B07872.153;28724 B07\
    872.189;28868 B07872.154;29430 B07872.177;29599 B07872.155;28734 B07872.198;28878 B07872.156;2\
    9441 B07872.178;29610 B07872.157;31554 B07872.190;31605 B07872.158;31944 B07872.179;32005 B078\
    72.159;32433 B07872.195;32491 B07872.160;32975 B07872.180;33044 B07872.161;33681 B07872.191;33\
    772 B07872.162;34216 B07872.181;34321 B07872.163;33692 B07872.196;33783 B07872.164;34228 B0787\
    2.182;34333 B07872.165;34478 B07872.192;34550 B07872.166;34612 B07872.183;34662 B07872.167"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08016
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08032


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03416 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-426943) 16777216, degreeTerms% "03416 1;03420 -\
    1;06895 -1;08183 -1;10786 -1;11666 -1;10810 -1;11665 -1;14142 -1;14446 -1;13280 -1;14580 -1;14\
    947 -1;15337 -1;15025 -1;15336 -1;15595 -1;15765 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03420 B07872.104;06895 B07872.221;08183 B07872.106;10810 B07872.107;11665 B07872.108;10786 B07\
    872.222;11666 B07872.223;14142 B07872.224;14446 B07872.112;13280 B07872.225;14580 B07872.199;1\
    5025 B07872.115;15336 B07872.116;14947 B07872.226;15337 B07872.227;15595 B07872.228;15765 B078\
    72.120"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03416 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-16091) 8388608, degreeTerms% "03416 1;03421 -1;\
    06894 -1;08183 -1;10809 -1;11666 -1;10784 -1;11665 -1;14141 -1;14446 -1;13278 -1;14580 -1;1502\
    4 -1;15337 -1;14945 -1;15336 -1;15594 -1;15765 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03421 B07872.104;06894 B07872.121;08183 B07872.106;10784 B07872.205;11665 B07872.108;10809 B07\
    872.215;11666 B07872.223;14141 B07872.124;14446 B07872.112;13278 B07872.125;14580 B07872.199;1\
    4945 B07872.206;15336 B07872.116;15024 B07872.216;15337 B07872.227;15594 B07872.128;15765 B078\
    72.120"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03416 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-3477471) 67108864, degreeTerms% "03416 1;03418 \
    -1;08961 -1;10786 -1;10809 -1;11666 -1;13435 -1;14142 -1;14141 -1;14446 -1;13892 -1;14947 -1;1\
    5024 -1;15337 -1;15473 -1;15595 -1;15594 -1;15765 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03418 B07872.104;08961 B07872.229;10809 B07872.215;10786 B07872.222;11666 B07872.223;13435 B07\
    872.209;14141 B07872.124;14142 B07872.224;14446 B07872.112;13892 B07872.230;15024 B07872.216;1\
    4947 B07872.226;15337 B07872.227;15473 B07872.210;15594 B07872.128;15595 B07872.228;15765 B078\
    72.120"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03416 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-79119) 8388608, degreeTerms% "03416 1;03419 -1;\
    08960 -1;10810 -1;10784 -1;11665 -1;13435 -1;14142 -1;14141 -1;14446 -1;13891 -1;15025 -1;1494\
    5 -1;15336 -1;15473 -1;15595 -1;15594 -1;15765 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03419 B07872.104;08960 B07872.130;10784 B07872.205;10810 B07872.107;11665 B07872.108;13435 B07\
    872.209;14141 B07872.124;14142 B07872.224;14446 B07872.112;13891 B07872.132;14945 B07872.206;1\
    5025 B07872.115;15336 B07872.116;15473 B07872.210;15594 B07872.128;15595 B07872.228;15765 B078\
    72.120"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03416 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-810293) 67108864, degreeTerms% "03416 1;03417 -\
    1;12123 -1;13280 -1;13278 -1;14580 -1;13892 -1;14947 -1;15024 -1;15337 -1;13891 -1;15025 -1;14\
    945 -1;15336 -1;15473 -1;15595 -1;15594 -1;15765 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03417 B07872.104;12123 B07872.134;13278 B07872.125;13280 B07872.225;14580 B07872.199;13891 B07\
    872.132;14945 B07872.206;15025 B07872.115;15336 B07872.116;13892 B07872.230;15024 B07872.216;1\
    4947 B07872.226;15337 B07872.227;15473 B07872.210;15594 B07872.128;15595 B07872.228;15765 B078\
    72.120"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06889 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-728109) 67108864, degreeTerms% "06889 1;06895 -\
    1;16653 -1;17430 -1;18800 -1;19858 -1;18805 -1;19865 -1;23133 -1;23460 -1;22459 -1;24442 -1;26\
    392 -1;27255 -1;26406 -1;27263 -1;30725 -1;31263 -1;25290 -1;25553 -1;28869 -1;29600 -1;28877 \
    -1;29609 -1;31606 -1;32006 -1;32492 -1;33045 -1;33773 -1;34322 -1;33782 -1;34332 -1;34551 -1;3\
    4663 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06895 B07872.121;16653 B07872.136;17430 B07872.137;18800 B07872.213;19858 B07872.139;18805 B07\
    872.140;19865 B07872.141;23133 B07872.142;23460 B07872.143;22459 B07872.144;24442 B07872.202;2\
    6392 B07872.214;27255 B07872.147;26406 B07872.148;27263 B07872.203;30725 B07872.150;31263 B078\
    72.151;25290 B07872.152;25553 B07872.153;28869 B07872.154;29600 B07872.155;28877 B07872.156;29\
    609 B07872.157;31606 B07872.158;32006 B07872.159;32492 B07872.160;33045 B07872.161;33773 B0787\
    2.162;34322 B07872.163;33782 B07872.164;34332 B07872.165;34551 B07872.166;34663 B07872.167"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06889 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-775553) 67108864, degreeTerms% "06889 1;06894 -\
    1;17264 -1;17430 -1;19676 -1;19858 -1;19684 -1;19865 -1;23384 -1;23460 -1;24386 -1;24442 -1;27\
    137 -1;27255 -1;27153 -1;27263 -1;31201 -1;31263 -1;25463 -1;25553 -1;29431 -1;29600 -1;29440 \
    -1;29609 -1;31945 -1;32006 -1;32976 -1;33045 -1;34217 -1;34322 -1;34227 -1;34332 -1;34613 -1;3\
    4663 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06894 B07872.121;17264 B07872.168;17430 B07872.137;19676 B07872.169;19858 B07872.139;19684 B07\
    872.170;19865 B07872.141;23384 B07872.171;23460 B07872.143;24386 B07872.172;24442 B07872.202;2\
    7137 B07872.173;27255 B07872.147;27153 B07872.174;27263 B07872.203;31201 B07872.175;31263 B078\
    72.151;25463 B07872.176;25553 B07872.153;29431 B07872.177;29600 B07872.155;29440 B07872.178;29\
    609 B07872.157;31945 B07872.179;32006 B07872.159;32976 B07872.180;33045 B07872.161;34217 B0787\
    2.181;34322 B07872.163;34227 B07872.182;34332 B07872.165;34613 B07872.183;34663 B07872.167"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06889 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-33827) 4194304, degreeTerms% "06889 1;0689\
    3 -1;18565 -1;18800 -1;19676 -1;19858 -1;22856 -1;23133 -1;23384 -1;23460 -1;26225 -1;2639\
    2 -1;27137 -1;27255 -1;30673 -1;30725 -1;31201 -1;31263 -1;28725 -1;28869 -1;29431 -1;2960\
    0 -1;31555 -1;31606 -1;31945 -1;32006 -1;33682 -1;33773 -1;34217 -1;34322 -1;34479 -1;3455\
    1 -1;34613 -1;34663 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06893 B07872.121;18565 B07872.185;18800 B07872.213;19676 B07872.169;19858 B07872.139;22856 B07\
    872.186;23133 B07872.142;23384 B07872.171;23460 B07872.143;26225 B07872.187;26392 B07872.214;2\
    7137 B07872.173;27255 B07872.147;30673 B07872.188;30725 B07872.150;31201 B07872.175;31263 B078\
    72.151;28725 B07872.189;28869 B07872.154;29431 B07872.177;29600 B07872.155;31555 B07872.190;31\
    606 B07872.158;31945 B07872.179;32006 B07872.159;33682 B07872.191;33773 B07872.162;34217 B0787\
    2.181;34322 B07872.163;34479 B07872.192;34551 B07872.166;34613 B07872.183;34663 B07872.167"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06889 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-837713) 67108864, degreeTerms% "06889 1;06892 -\
    1;18579 -1;18805 -1;19684 -1;19865 -1;22856 -1;23133 -1;23384 -1;23460 -1;26248 -1;26406 -1;27\
    153 -1;27263 -1;30673 -1;30725 -1;31201 -1;31263 -1;28733 -1;28877 -1;29440 -1;29609 -1;31555 \
    -1;31606 -1;31945 -1;32006 -1;33691 -1;33782 -1;34227 -1;34332 -1;34479 -1;34551 -1;34613 -1;3\
    4663 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06892 B07872.121;18579 B07872.204;18805 B07872.140;19684 B07872.170;19865 B07872.141;22856 B07\
    872.186;23133 B07872.142;23384 B07872.171;23460 B07872.143;26248 B07872.194;26406 B07872.148;2\
    7153 B07872.174;27263 B07872.203;30673 B07872.188;30725 B07872.150;31201 B07872.175;31263 B078\
    72.151;28733 B07872.198;28877 B07872.156;29440 B07872.178;29609 B07872.157;31555 B07872.190;31\
    606 B07872.158;31945 B07872.179;32006 B07872.159;33691 B07872.196;33782 B07872.164;34227 B0787\
    2.182;34332 B07872.165;34479 B07872.192;34551 B07872.166;34613 B07872.183;34663 B07872.167"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06889 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1022253) 67108864, degreeTerms% "06889 1;06\
    891 -1;22010 -1;22459 -1;24386 -1;24442 -1;26225 -1;26392 -1;27137 -1;27255 -1;26248 -1;26\
    406 -1;27153 -1;27263 -1;30673 -1;30725 -1;31201 -1;31263 -1;32434 -1;32492 -1;32976 -1;33\
    045 -1;33682 -1;33773 -1;34217 -1;34322 -1;33691 -1;33782 -1;34227 -1;34332 -1;34479 -1;34\
    551 -1;34613 -1;34663 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06891 B07872.121;22010 B07872.193;22459 B07872.144;24386 B07872.172;24442 B07872.202;26225 B07\
    872.187;26392 B07872.214;27137 B07872.173;27255 B07872.147;26248 B07872.194;26406 B07872.148;2\
    7153 B07872.174;27263 B07872.203;30673 B07872.188;30725 B07872.150;31201 B07872.175;31263 B078\
    72.151;32434 B07872.195;32492 B07872.160;32976 B07872.180;33045 B07872.161;33682 B07872.191;33\
    773 B07872.162;34217 B07872.181;34322 B07872.163;33691 B07872.196;33782 B07872.164;34227 B0787\
    2.182;34332 B07872.165;34479 B07872.192;34551 B07872.166;34613 B07872.183;34663 B07872.167"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06889 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-845569) 67108864, degreeTerms% "06889 1;06\
    890 -1;25105 -1;25290 -1;25463 -1;25553 -1;28725 -1;28869 -1;29431 -1;29600 -1;28733 -1;28\
    877 -1;29440 -1;29609 -1;31555 -1;31606 -1;31945 -1;32006 -1;32434 -1;32492 -1;32976 -1;33\
    045 -1;33682 -1;33773 -1;34217 -1;34322 -1;33691 -1;33782 -1;34227 -1;34332 -1;34479 -1;34\
    551 -1;34613 -1;34663 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06890 B07872.121;25105 B07872.197;25290 B07872.152;25463 B07872.176;25553 B07872.153;28725 B07\
    872.189;28869 B07872.154;29431 B07872.177;29600 B07872.155;28733 B07872.198;28877 B07872.156;2\
    9440 B07872.178;29609 B07872.157;31555 B07872.190;31606 B07872.158;31945 B07872.179;32006 B078\
    72.159;32434 B07872.195;32492 B07872.160;32976 B07872.180;33045 B07872.161;33682 B07872.191;33\
    773 B07872.162;34217 B07872.181;34322 B07872.163;33691 B07872.196;33782 B07872.164;34227 B0787\
    2.182;34332 B07872.165;34479 B07872.192;34551 B07872.166;34613 B07872.183;34663 B07872.167"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03437 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-3922887) 67108864, degreeTerms% "03437 1;0\
    3442 -1;06902 -1;08190 -1;10793 -1;11672 -1;10824 -1;11717 -1;14149 -1;14452 -1;13259 -1;1\
    4576 -1;14940 -1;15330 -1;15032 -1;15380 -1;15602 -1;15772 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03442 B07872.104;06902 B07872.121;08190 B07872.106;10793 B07872.205;11672 B07872.108;10824 B07\
    872.123;11717 B07872.110;14149 B07872.124;14452 B07872.112;13259 B07872.125;14576 B07872.231;1\
    4940 B07872.206;15330 B07872.116;15032 B07872.127;15380 B07872.227;15602 B07872.128;15772 B078\
    72.120"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03437 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-250991) 67108864, degreeTerms% "03437 1;03441 \
    -1;06927 -1;08190 -1;10841 -1;11672 -1;10862 -1;11717 -1;14220 -1;14452 -1;13180 -1;14576 -1;1\
    4978 -1;15330 -1;15006 -1;15380 -1;15619 -1;15772 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03441 B07872.104;06927 B07872.105;08190 B07872.106;10841 B07872.211;11672 B07872.108;10862 B07\
    872.222;11717 B07872.110;14220 B07872.111;14452 B07872.112;13180 B07872.113;14576 B07872.231;1\
    4978 B07872.212;15330 B07872.116;15006 B07872.226;15380 B07872.227;15619 B07872.119;15772 B078\
    72.120"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03437 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-3248317) 33554432, degreeTerms% "03437 1;0\
    3440 -1;08968 -1;10793 -1;10841 -1;11672 -1;13442 -1;14149 -1;14220 -1;14452 -1;13864 -1;1\
    4940 -1;14978 -1;15330 -1;15480 -1;15602 -1;15619 -1;15772 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03440 B07872.104;08968 B07872.130;10793 B07872.205;10841 B07872.211;11672 B07872.108;13442 B07\
    872.131;14149 B07872.124;14220 B07872.111;14452 B07872.112;13864 B07872.132;14940 B07872.206;1\
    4978 B07872.212;15330 B07872.116;15480 B07872.133;15602 B07872.128;15619 B07872.119;15772 B078\
    72.120"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03437 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1427819) 67108864, degreeTerms% "03437 1;0\
    3439 -1;09073 -1;10824 -1;10862 -1;11717 -1;13442 -1;14149 -1;14220 -1;14452 -1;14002 -1;1\
    5032 -1;15006 -1;15380 -1;15480 -1;15602 -1;15619 -1;15772 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03439 B07872.104;09073 B07872.201;10824 B07872.123;10862 B07872.222;11717 B07872.110;13442 B07\
    872.131;14149 B07872.124;14220 B07872.111;14452 B07872.112;14002 B07872.230;15032 B07872.127;1\
    5006 B07872.226;15380 B07872.227;15480 B07872.133;15602 B07872.128;15619 B07872.119;15772 B078\
    72.120"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03437 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-592549) 67108864, degreeTerms% "03437 1;03438 \
    -1;12053 -1;13259 -1;13180 -1;14576 -1;13864 -1;14940 -1;14978 -1;15330 -1;14002 -1;15032 -1;1\
    5006 -1;15380 -1;15480 -1;15602 -1;15619 -1;15772 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03438 B07872.104;12053 B07872.232;13259 B07872.125;13180 B07872.113;14576 B07872.231;13864 B07\
    872.132;14940 B07872.206;14978 B07872.212;15330 B07872.116;14002 B07872.230;15032 B07872.127;1\
    5006 B07872.226;15380 B07872.227;15480 B07872.133;15602 B07872.128;15619 B07872.119;15772 B078\
    72.120"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08032
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08048


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06896 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-294065) 67108864, degreeTerms% "06896 1;06902 -\
    1;16654 -1;17431 -1;18801 -1;19859 -1;18807 -1;19868 -1;23134 -1;23461 -1;22456 -1;24441 -1;26\
    391 -1;27254 -1;26407 -1;27265 -1;30726 -1;31264 -1;25291 -1;25554 -1;28870 -1;29601 -1;28879 \
    -1;29611 -1;31607 -1;32007 -1;32493 -1;33046 -1;33774 -1;34323 -1;33784 -1;34334 -1;34552 -1;3\
    4664 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06902 B07872.121;16654 B07872.136;17431 B07872.137;18801 B07872.213;19859 B07872.139;18807 B07\
    872.140;19868 B07872.141;23134 B07872.142;23461 B07872.143;22456 B07872.144;24441 B07872.202;2\
    6391 B07872.214;27254 B07872.147;26407 B07872.148;27265 B07872.203;30726 B07872.150;31264 B078\
    72.151;25291 B07872.152;25554 B07872.153;28870 B07872.154;29601 B07872.155;28879 B07872.156;29\
    611 B07872.157;31607 B07872.158;32007 B07872.159;32493 B07872.160;33046 B07872.161;33774 B0787\
    2.162;34323 B07872.163;33784 B07872.164;34334 B07872.165;34552 B07872.166;34664 B07872.167"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06896 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-55499) 16777216, degreeTerms% "06896 1;0690\
    1 -1;17265 -1;17431 -1;19678 -1;19859 -1;19687 -1;19868 -1;23386 -1;23461 -1;24384 -1;2444\
    1 -1;27136 -1;27254 -1;27155 -1;27265 -1;31202 -1;31264 -1;25464 -1;25554 -1;29432 -1;2960\
    1 -1;29442 -1;29611 -1;31946 -1;32007 -1;32977 -1;33046 -1;34218 -1;34323 -1;34229 -1;3433\
    4 -1;34614 -1;34664 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06901 B07872.121;17265 B07872.168;17431 B07872.137;19678 B07872.169;19859 B07872.139;19687 B07\
    872.170;19868 B07872.141;23386 B07872.171;23461 B07872.143;24384 B07872.172;24441 B07872.202;2\
    7136 B07872.173;27254 B07872.147;27155 B07872.174;27265 B07872.203;31202 B07872.175;31264 B078\
    72.151;25464 B07872.176;25554 B07872.153;29432 B07872.177;29601 B07872.155;29442 B07872.178;29\
    611 B07872.157;31946 B07872.179;32007 B07872.159;32977 B07872.180;33046 B07872.161;34218 B0787\
    2.181;34323 B07872.163;34229 B07872.182;34334 B07872.165;34614 B07872.183;34664 B07872.167"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06896 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-12761) 67108864, degreeTerms% "06896 1;0690\
    0 -1;18566 -1;18801 -1;19678 -1;19859 -1;22857 -1;23134 -1;23386 -1;23461 -1;26224 -1;2639\
    1 -1;27136 -1;27254 -1;30674 -1;30726 -1;31202 -1;31264 -1;28726 -1;28870 -1;29432 -1;2960\
    1 -1;31556 -1;31607 -1;31946 -1;32007 -1;33683 -1;33774 -1;34218 -1;34323 -1;34480 -1;3455\
    2 -1;34614 -1;34664 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06900 B07872.121;18566 B07872.185;18801 B07872.213;19678 B07872.169;19859 B07872.139;22857 B07\
    872.186;23134 B07872.142;23386 B07872.171;23461 B07872.143;26224 B07872.187;26391 B07872.214;2\
    7136 B07872.173;27254 B07872.147;30674 B07872.188;30726 B07872.150;31202 B07872.175;31264 B078\
    72.151;28726 B07872.189;28870 B07872.154;29432 B07872.177;29601 B07872.155;31556 B07872.190;31\
    607 B07872.158;31946 B07872.179;32007 B07872.159;33683 B07872.191;33774 B07872.162;34218 B0787\
    2.181;34323 B07872.163;34480 B07872.192;34552 B07872.166;34614 B07872.183;34664 B07872.167"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06896 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (382753) 33554432, degreeTerms% "06896 1;0689\
    9 -1;18583 -1;18807 -1;19687 -1;19868 -1;22857 -1;23134 -1;23386 -1;23461 -1;26251 -1;2640\
    7 -1;27155 -1;27265 -1;30674 -1;30726 -1;31202 -1;31264 -1;28735 -1;28879 -1;29442 -1;2961\
    1 -1;31556 -1;31607 -1;31946 -1;32007 -1;33693 -1;33784 -1;34229 -1;34334 -1;34480 -1;3455\
    2 -1;34614 -1;34664 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06899 B07872.121;18583 B07872.204;18807 B07872.140;19687 B07872.170;19868 B07872.141;22857 B07\
    872.186;23134 B07872.142;23386 B07872.171;23461 B07872.143;26251 B07872.194;26407 B07872.148;2\
    7155 B07872.174;27265 B07872.203;30674 B07872.188;30726 B07872.150;31202 B07872.175;31264 B078\
    72.151;28735 B07872.198;28879 B07872.156;29442 B07872.178;29611 B07872.157;31556 B07872.190;31\
    607 B07872.158;31946 B07872.179;32007 B07872.159;33693 B07872.196;33784 B07872.164;34229 B0787\
    2.182;34334 B07872.165;34480 B07872.192;34552 B07872.166;34614 B07872.183;34664 B07872.167"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06896 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-398823) 67108864, degreeTerms% "06896 1;06898 -\
    1;22007 -1;22456 -1;24384 -1;24441 -1;26224 -1;26391 -1;27136 -1;27254 -1;26251 -1;26407 -1;27\
    155 -1;27265 -1;30674 -1;30726 -1;31202 -1;31264 -1;32435 -1;32493 -1;32977 -1;33046 -1;33683 \
    -1;33774 -1;34218 -1;34323 -1;33693 -1;33784 -1;34229 -1;34334 -1;34480 -1;34552 -1;34614 -1;3\
    4664 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06898 B07872.121;22007 B07872.193;22456 B07872.144;24384 B07872.172;24441 B07872.202;26224 B07\
    872.187;26391 B07872.214;27136 B07872.173;27254 B07872.147;26251 B07872.194;26407 B07872.148;2\
    7155 B07872.174;27265 B07872.203;30674 B07872.188;30726 B07872.150;31202 B07872.175;31264 B078\
    72.151;32435 B07872.195;32493 B07872.160;32977 B07872.180;33046 B07872.161;33683 B07872.191;33\
    774 B07872.162;34218 B07872.181;34323 B07872.163;33693 B07872.196;33784 B07872.164;34229 B0787\
    2.182;34334 B07872.165;34480 B07872.192;34552 B07872.166;34614 B07872.183;34664 B07872.167"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06896 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (83245) 16777216, degreeTerms% "06896 1;0689\
    7 -1;25106 -1;25291 -1;25464 -1;25554 -1;28726 -1;28870 -1;29432 -1;29601 -1;28735 -1;2887\
    9 -1;29442 -1;29611 -1;31556 -1;31607 -1;31946 -1;32007 -1;32435 -1;32493 -1;32977 -1;3304\
    6 -1;33683 -1;33774 -1;34218 -1;34323 -1;33693 -1;33784 -1;34229 -1;34334 -1;34480 -1;3455\
    2 -1;34614 -1;34664 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06897 B07872.121;25106 B07872.197;25291 B07872.152;25464 B07872.176;25554 B07872.153;28726 B07\
    872.189;28870 B07872.154;29432 B07872.177;29601 B07872.155;28735 B07872.198;28879 B07872.156;2\
    9442 B07872.178;29611 B07872.157;31556 B07872.190;31607 B07872.158;31946 B07872.179;32007 B078\
    72.159;32435 B07872.195;32493 B07872.160;32977 B07872.180;33046 B07872.161;33683 B07872.191;33\
    774 B07872.162;34218 B07872.181;34323 B07872.163;33693 B07872.196;33784 B07872.164;34229 B0787\
    2.182;34334 B07872.165;34480 B07872.192;34552 B07872.166;34614 B07872.183;34664 B07872.167"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03458 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1490899) 67108864, degreeTerms% "03458 1;03463 \
    -1;06909 -1;08196 -1;10772 -1;11679 -1;10817 -1;11724 -1;14156 -1;14459 -1;13287 -1;14586 -1;1\
    4933 -1;15351 -1;15039 -1;15401 -1;15608 -1;15778 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03463 B07872.104;06909 B07872.121;08196 B07872.106;10772 B07872.205;11679 B07872.108;10817 B07\
    872.215;11724 B07872.110;14156 B07872.124;14459 B07872.112;13287 B07872.125;14586 B07872.199;1\
    4933 B07872.206;15351 B07872.116;15039 B07872.216;15401 B07872.200;15608 B07872.128;15778 B078\
    72.120"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03458 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-312571) 33554432, degreeTerms% "03458 1;03462 -\
    1;06991 -1;08196 -1;10881 -1;11679 -1;10908 -1;11724 -1;14266 -1;14459 -1;13380 -1;14586 -1;15\
    061 -1;15351 -1;15112 -1;15401 -1;15675 -1;15778 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03462 B07872.104;06991 B07872.105;08196 B07872.106;10881 B07872.211;11679 B07872.108;10908 B07\
    872.222;11724 B07872.110;14266 B07872.111;14459 B07872.112;13380 B07872.113;14586 B07872.199;1\
    5061 B07872.212;15351 B07872.116;15112 B07872.226;15401 B07872.200;15675 B07872.119;15778 B078\
    72.120"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03458 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-101689) 8388608, degreeTerms% "03458 1;0346\
    1 -1;08926 -1;10772 -1;10881 -1;11679 -1;13398 -1;14156 -1;14266 -1;14459 -1;13843 -1;1493\
    3 -1;15061 -1;15351 -1;15430 -1;15608 -1;15675 -1;15778 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03461 B07872.104;08926 B07872.130;10772 B07872.205;10881 B07872.211;11679 B07872.108;13398 B07\
    872.209;14156 B07872.124;14266 B07872.111;14459 B07872.112;13843 B07872.132;14933 B07872.206;1\
    5061 B07872.212;15351 B07872.116;15430 B07872.210;15608 B07872.128;15675 B07872.119;15778 B078\
    72.120"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03458 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-917557) 67108864, degreeTerms% "03458 1;03460 -\
    1;08993 -1;10817 -1;10908 -1;11724 -1;13398 -1;14156 -1;14266 -1;14459 -1;13930 -1;15039 -1;15\
    112 -1;15401 -1;15430 -1;15608 -1;15675 -1;15778 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03460 B07872.104;08993 B07872.201;10817 B07872.215;10908 B07872.222;11724 B07872.110;13398 B07\
    872.209;14156 B07872.124;14266 B07872.111;14459 B07872.112;13930 B07872.135;15039 B07872.216;1\
    5112 B07872.226;15401 B07872.200;15430 B07872.210;15608 B07872.128;15675 B07872.119;15778 B078\
    72.120"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03458 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-780635) 67108864, degreeTerms% "03458 1;03459 \
    -1;12130 -1;13287 -1;13380 -1;14586 -1;13843 -1;14933 -1;15061 -1;15351 -1;13930 -1;15039 -1;1\
    5112 -1;15401 -1;15430 -1;15608 -1;15675 -1;15778 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03459 B07872.104;12130 B07872.134;13287 B07872.125;13380 B07872.113;14586 B07872.199;13843 B07\
    872.132;14933 B07872.206;15061 B07872.212;15351 B07872.116;13930 B07872.135;15039 B07872.216;1\
    5112 B07872.226;15401 B07872.200;15430 B07872.210;15608 B07872.128;15675 B07872.119;15778 B078\
    72.120"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06903 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-338147) 33554432, degreeTerms% "06903 1;06\
    909 -1;16655 -1;17432 -1;18798 -1;19860 -1;18806 -1;19869 -1;23135 -1;23462 -1;22460 -1;24\
    443 -1;26390 -1;27257 -1;26408 -1;27268 -1;30727 -1;31265 -1;25293 -1;25556 -1;28873 -1;29\
    604 -1;28882 -1;29614 -1;31608 -1;32008 -1;32494 -1;33047 -1;33775 -1;34324 -1;33785 -1;34\
    335 -1;34553 -1;34665 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06909 B07872.121;16655 B07872.136;17432 B07872.137;18798 B07872.213;19860 B07872.139;18806 B07\
    872.217;19869 B07872.141;23135 B07872.142;23462 B07872.143;22460 B07872.144;24443 B07872.202;2\
    6390 B07872.214;27257 B07872.147;26408 B07872.218;27268 B07872.203;30727 B07872.150;31265 B078\
    72.151;25293 B07872.152;25556 B07872.153;28873 B07872.154;29604 B07872.155;28882 B07872.156;29\
    614 B07872.157;31608 B07872.158;32008 B07872.159;32494 B07872.160;33047 B07872.161;33775 B0787\
    2.162;34324 B07872.163;33785 B07872.164;34335 B07872.165;34553 B07872.166;34665 B07872.167"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06903 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-66499) 33554432, degreeTerms% "06903 1;06908 -\
    1;17267 -1;17432 -1;19679 -1;19860 -1;19688 -1;19869 -1;23387 -1;23462 -1;24389 -1;24443 -1;27\
    139 -1;27257 -1;27158 -1;27268 -1;31206 -1;31265 -1;25466 -1;25556 -1;29435 -1;29604 -1;29445 \
    -1;29614 -1;31950 -1;32008 -1;32978 -1;33047 -1;34219 -1;34324 -1;34230 -1;34335 -1;34615 -1;3\
    4665 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06908 B07872.121;17267 B07872.168;17432 B07872.137;19679 B07872.169;19860 B07872.139;19688 B07\
    872.170;19869 B07872.141;23387 B07872.171;23462 B07872.143;24389 B07872.172;24443 B07872.202;2\
    7139 B07872.173;27257 B07872.147;27158 B07872.174;27268 B07872.203;31206 B07872.175;31265 B078\
    72.151;25466 B07872.176;25556 B07872.153;29435 B07872.177;29604 B07872.155;29445 B07872.178;29\
    614 B07872.157;31950 B07872.179;32008 B07872.159;32978 B07872.180;33047 B07872.161;34219 B0787\
    2.181;34324 B07872.163;34230 B07872.182;34335 B07872.165;34615 B07872.183;34665 B07872.167"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06903 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-817817) 67108864, degreeTerms% "06903 1;06\
    907 -1;18563 -1;18798 -1;19679 -1;19860 -1;22858 -1;23135 -1;23387 -1;23462 -1;26223 -1;26\
    390 -1;27139 -1;27257 -1;30678 -1;30727 -1;31206 -1;31265 -1;28729 -1;28873 -1;29435 -1;29\
    604 -1;31560 -1;31608 -1;31950 -1;32008 -1;33684 -1;33775 -1;34219 -1;34324 -1;34481 -1;34\
    553 -1;34615 -1;34665 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06907 B07872.121;18563 B07872.185;18798 B07872.213;19679 B07872.169;19860 B07872.139;22858 B07\
    872.186;23135 B07872.142;23387 B07872.171;23462 B07872.143;26223 B07872.187;26390 B07872.214;2\
    7139 B07872.173;27257 B07872.147;30678 B07872.188;30727 B07872.150;31206 B07872.175;31265 B078\
    72.151;28729 B07872.189;28873 B07872.154;29435 B07872.177;29604 B07872.155;31560 B07872.190;31\
    608 B07872.158;31950 B07872.179;32008 B07872.159;33684 B07872.191;33775 B07872.162;34219 B0787\
    2.181;34324 B07872.163;34481 B07872.192;34553 B07872.166;34615 B07872.183;34665 B07872.167"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06903 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-290125) 33554432, degreeTerms% "06903 1;06\
    906 -1;18580 -1;18806 -1;19688 -1;19869 -1;22858 -1;23135 -1;23387 -1;23462 -1;26250 -1;26\
    408 -1;27158 -1;27268 -1;30678 -1;30727 -1;31206 -1;31265 -1;28738 -1;28882 -1;29445 -1;29\
    614 -1;31560 -1;31608 -1;31950 -1;32008 -1;33694 -1;33785 -1;34230 -1;34335 -1;34481 -1;34\
    553 -1;34615 -1;34665 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06906 B07872.121;18580 B07872.204;18806 B07872.217;19688 B07872.170;19869 B07872.141;22858 B07\
    872.186;23135 B07872.142;23387 B07872.171;23462 B07872.143;26250 B07872.194;26408 B07872.218;2\
    7158 B07872.174;27268 B07872.203;30678 B07872.188;30727 B07872.150;31206 B07872.175;31265 B078\
    72.151;28738 B07872.198;28882 B07872.156;29445 B07872.178;29614 B07872.157;31560 B07872.190;31\
    608 B07872.158;31950 B07872.179;32008 B07872.159;33694 B07872.196;33785 B07872.164;34230 B0787\
    2.182;34335 B07872.165;34481 B07872.192;34553 B07872.166;34615 B07872.183;34665 B07872.167"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06903 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (408673) 67108864, degreeTerms% "06903 1;06905 -\
    1;22011 -1;22460 -1;24389 -1;24443 -1;26223 -1;26390 -1;27139 -1;27257 -1;26250 -1;26408 -1;27\
    158 -1;27268 -1;30678 -1;30727 -1;31206 -1;31265 -1;32436 -1;32494 -1;32978 -1;33047 -1;33684 \
    -1;33775 -1;34219 -1;34324 -1;33694 -1;33785 -1;34230 -1;34335 -1;34481 -1;34553 -1;34615 -1;3\
    4665 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06905 B07872.121;22011 B07872.193;22460 B07872.144;24389 B07872.172;24443 B07872.202;26223 B07\
    872.187;26390 B07872.214;27139 B07872.173;27257 B07872.147;26250 B07872.194;26408 B07872.218;2\
    7158 B07872.174;27268 B07872.203;30678 B07872.188;30727 B07872.150;31206 B07872.175;31265 B078\
    72.151;32436 B07872.195;32494 B07872.160;32978 B07872.180;33047 B07872.161;33684 B07872.191;33\
    775 B07872.162;34219 B07872.181;34324 B07872.163;33694 B07872.196;33785 B07872.164;34230 B0787\
    2.182;34335 B07872.165;34481 B07872.192;34553 B07872.166;34615 B07872.183;34665 B07872.167"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08048
end
end
end

/- ENReplay.Batches.Degree.B0126 -/
section
/- ENReplay.Batches.Degree.B0126 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows08064


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06903 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (957903) 67108864, degreeTerms% "06903 1;0690\
    4 -1;25108 -1;25293 -1;25466 -1;25556 -1;28729 -1;28873 -1;29435 -1;29604 -1;28738 -1;2888\
    2 -1;29445 -1;29614 -1;31560 -1;31608 -1;31950 -1;32008 -1;32436 -1;32494 -1;32978 -1;3304\
    7 -1;33684 -1;33775 -1;34219 -1;34324 -1;33694 -1;33785 -1;34230 -1;34335 -1;34481 -1;3455\
    3 -1;34615 -1;34665 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06904 B08064.0;25108 B08064.1;25293 B08064.2;25466 B08064.3;25556 B08064.4;28729 B08064.5;2887\
    3 B08064.6;29435 B08064.7;29604 B08064.8;28738 B08064.9;28882 B08064.10;29445 B08064.11;29614 \
    B08064.12;31560 B08064.13;31608 B08064.14;31950 B08064.15;32008 B08064.16;32436 B08064.17;3249\
    4 B08064.18;32978 B08064.19;33047 B08064.20;33684 B08064.21;33775 B08064.22;34219 B08064.23;34\
    324 B08064.24;33694 B08064.25;33785 B08064.26;34230 B08064.27;34335 B08064.28;34481 B08064.29;\
    34553 B08064.30;34615 B08064.31;34665 B08064.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03475 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-881577) 67108864, degreeTerms% "03475 1;03479 -\
    1;06915 -1;08202 -1;10831 -2;11737 -2;14214 -1;14470 -1;13144 -1;14557 -1;14961 -2;15365 -2;15\
    613 -1;15783 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03479 B08064.33;06915 B08064.0;08202 B08064.34;10831 B08064.35;11737 B08064.36;10831 B080\
      64.37;11737 B08064.38;14214 B08064.39;14470 B08064.40;13144 B08064.41;14557 B08064.42;14\
      961 B08064.43;15365 B08064.44;14961 B08064.45;15365 B08064.46;15613 B08064.47;15783 B080\
      64.48"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03475 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-306261) 33554432, degreeTerms% "03475 1;03478 -\
    1;06997 -1;08202 -1;10922 -2;11737 -2;14286 -1;14470 -1;13322 -1;14557 -1;15074 -2;15365 -2;15\
    681 -1;15783 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03478 B08064.33;06997 B08064.49;08202 B08064.34;10922 B08064.50;11737 B08064.36;10922 B08064.5\
    1;11737 B08064.38;14286 B08064.52;14470 B08064.40;13322 B08064.53;14557 B08064.42;15074 B08064\
    .54;15365 B08064.44;15074 B08064.55;15365 B08064.46;15681 B08064.56;15783 B08064.48"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03475 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-702879) 67108864, degreeTerms% "03475 1;03477 -\
    1;09080 -1;10831 -1;10922 -1;11737 -1;13448 -1;14214 -1;14286 -1;14470 -1;13969 -1;14961 -1;15\
    074 -1;15365 -1;15490 -1;15613 -1;15681 -1;15783 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03477 B08064.57;09080 B08064.58;10831 B08064.35;10922 B08064.50;11737 B08064.36;13448 B08064.5\
    9;14214 B08064.39;14286 B08064.52;14470 B08064.40;13969 B08064.60;14961 B08064.43;15074 B08064\
    .54;15365 B08064.44;15490 B08064.61;15613 B08064.47;15681 B08064.56;15783 B08064.48"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-702879) 67108864, degreeTerms% "03475 1;03477 -\
    1;09080 -1;10831 -1;10922 -1;11737 -1;13448 -1;14214 -1;14286 -1;14470 -1;13969 -1;14961 -1;15\
    074 -1;15365 -1;15490 -1;15613 -1;15681 -1;15783 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03475 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-515321) 16777216, degreeTerms% "03475 1;03476 -\
    1;12023 -1;13144 -1;13322 -1;14557 -1;13969 -2;14961 -2;15074 -2;15365 -2;15490 -1;15613 -1;15\
    681 -1;15783 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03476 B08064.33;12023 B08064.62;13144 B08064.41;13322 B08064.53;14557 B08064.42;13969 B08064.6\
    0;14961 B08064.43;15074 B08064.54;15365 B08064.44;13969 B08064.63;14961 B08064.45;15074 B08064\
    .55;15365 B08064.46;15490 B08064.61;15613 B08064.47;15681 B08064.56;15783 B08064.48"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06910 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1182985) 33554432, degreeTerms% "06910 1;06915 \
    -1;16656 -1;17433 -1;18808 -2;19871 -2;23145 -1;23464 -1;22435 -1;24436 -1;26394 -2;27259 -2;3\
    0728 -1;31266 -1;25294 -1;25564 -1;28891 -2;29624 -2;31609 -1;32009 -1;32495 -1;33048 -1;3378\
    6 -2;34336 -2;34554 -1;34666 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06915 B08064.0;16656 B08064.64;17433 B08064.65;18808 B08064.66;19871 B08064.67;18808 B080\
      64.68;19871 B08064.69;23145 B08064.70;23464 B08064.71;22435 B08064.72;24436 B08064.73;26\
      394 B08064.74;27259 B08064.75;26394 B08064.76;27259 B08064.77;30728 B08064.78;31266 B080\
      64.79;25294 B08064.2;25564 B08064.4;28891 B08064.6;29624 B08064.8;28891 B08064.10;29624 \
      B08064.12;31609 B08064.80;32009 B08064.81;32495 B08064.18;33048 B08064.20;33786 B08064.2\
      2;34336 B08064.24;33786 B08064.26;34336 B08064.28;34554 B08064.30;34666 B08064.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06910 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-40309) 2097152, degreeTerms% "06910 1;0691\
    4 -1;17268 -1;17433 -1;19690 -2;19871 -2;23390 -1;23464 -1;24373 -1;24436 -1;27141 -2;2725\
    9 -2;31207 -1;31266 -1;25473 -1;25564 -1;29455 -2;29624 -2;31959 -1;32009 -1;32979 -1;3304\
    8 -1;34231 -2;34336 -2;34616 -1;34666 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06914 B08064.0;17268 B08064.82;17433 B08064.65;19690 B08064.83;19871 B08064.67;19690 B080\
      64.84;19871 B08064.69;23390 B08064.85;23464 B08064.71;24373 B08064.86;24436 B08064.73;27\
      141 B08064.87;27259 B08064.75;27141 B08064.88;27259 B08064.77;31207 B08064.89;31266 B080\
      64.79;25473 B08064.3;25564 B08064.4;29455 B08064.7;29624 B08064.8;29455 B08064.11;29624 \
      B08064.12;31959 B08064.15;32009 B08064.81;32979 B08064.19;33048 B08064.20;34231 B08064.2\
      3;34336 B08064.24;34231 B08064.27;34336 B08064.28;34616 B08064.31;34666 B08064.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06910 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-787089) 67108864, degreeTerms% "06910 1;06913 -\
    1;18584 -1;18808 -1;19690 -1;19871 -1;22861 -1;23145 -1;23390 -1;23464 -1;26237 -1;26394 -1;27\
    141 -1;27259 -1;30679 -1;30728 -1;31207 -1;31266 -1;28747 -1;28891 -1;29455 -1;29624 -1;31568 \
    -1;31609 -1;31959 -1;32009 -1;33695 -1;33786 -1;34231 -1;34336 -1;34482 -1;34554 -1;34616 -1;3\
    4666 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06913 B08064.90;18584 B08064.91;18808 B08064.66;19690 B08064.83;19871 B08064.67;22861 B08064.9\
    2;23145 B08064.70;23390 B08064.85;23464 B08064.71;26237 B08064.93;26394 B08064.74;27141 B08064\
    .87;27259 B08064.75;30679 B08064.94;30728 B08064.78;31207 B08064.89;31266 B08064.79;28747 B080\
    64.5;28891 B08064.6;29455 B08064.7;29624 B08064.8;31568 B08064.13;31609 B08064.80;31959 B08064\
    .15;32009 B08064.81;33695 B08064.21;33786 B08064.22;34231 B08064.23;34336 B08064.24;34482 B080\
    64.29;34554 B08064.30;34616 B08064.31;34666 B08064.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-787089) 67108864, degreeTerms% "06910 1;06913 -\
    1;18584 -1;18808 -1;19690 -1;19871 -1;22861 -1;23145 -1;23390 -1;23464 -1;26237 -1;26394 -1;27\
    141 -1;27259 -1;30679 -1;30728 -1;31207 -1;31266 -1;28747 -1;28891 -1;29455 -1;29624 -1;31568 \
    -1;31609 -1;31959 -1;32009 -1;33695 -1;33786 -1;34231 -1;34336 -1;34482 -1;34554 -1;34616 -1;3\
    4666 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06910 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-957387) 33554432, degreeTerms% "06910 1;06912 \
    -1;21989 -1;22435 -1;24373 -1;24436 -1;26237 -2;26394 -2;27141 -2;27259 -2;30679 -1;30728 -1;3\
    1207 -1;31266 -1;32437 -1;32495 -1;32979 -1;33048 -1;33695 -2;33786 -2;34231 -2;34336 -2;3448\
    2 -1;34554 -1;34616 -1;34666 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06912 B08064.0;21989 B08064.95;22435 B08064.72;24373 B08064.86;24436 B08064.73;26237 B080\
      64.93;26394 B08064.74;27141 B08064.87;27259 B08064.75;26237 B08064.96;26394 B08064.76;27\
      141 B08064.88;27259 B08064.77;30679 B08064.94;30728 B08064.78;31207 B08064.89;31266 B080\
      64.79;32437 B08064.17;32495 B08064.18;32979 B08064.19;33048 B08064.20;33695 B08064.21;33\
      786 B08064.22;34231 B08064.23;34336 B08064.24;33695 B08064.25;33786 B08064.26;34231 B080\
      64.27;34336 B08064.28;34482 B08064.29;34554 B08064.30;34616 B08064.31;34666 B08064.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06910 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-703887) 16777216, degreeTerms% "06910 1;06911 \
    -1;25109 -1;25294 -1;25473 -1;25564 -1;28747 -2;28891 -2;29455 -2;29624 -2;31568 -1;31609 -1;3\
    1959 -1;32009 -1;32437 -1;32495 -1;32979 -1;33048 -1;33695 -2;33786 -2;34231 -2;34336 -2;3448\
    2 -1;34554 -1;34616 -1;34666 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06911 B08064.0;25109 B08064.1;25294 B08064.2;25473 B08064.3;25564 B08064.4;28747 B08064.5;2889\
    1 B08064.6;29455 B08064.7;29624 B08064.8;28747 B08064.9;28891 B08064.10;29455 B08064.11;29624 \
    B08064.12;31568 B08064.13;31609 B08064.80;31959 B08064.15;32009 B08064.81;32437 B08064.17;3249\
    5 B08064.18;32979 B08064.19;33048 B08064.20;33695 B08064.21;33786 B08064.22;34231 B08064.23;34\
    336 B08064.24;33695 B08064.25;33786 B08064.26;34231 B08064.27;34336 B08064.28;34482 B08064.29;\
    34554 B08064.30;34616 B08064.31;34666 B08064.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06916 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-98019) 2097152, degreeTerms% "06916 1;0692\
    1 -1;16657 -1;17435 -1;18810 -2;19872 -2;23146 -1;23465 -1;22439 -1;24439 -1;26397 -2;2726\
    1 -2;30729 -1;31267 -1;25281 -1;25558 -1;28884 -2;29616 -2;31610 -1;32010 -1;32496 -1;3304\
    9 -1;33787 -2;34337 -2;34555 -1;34667 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06921 B08064.0;16657 B08064.64;17435 B08064.65;18810 B08064.66;19872 B08064.67;18810 B080\
      64.68;19872 B08064.69;23146 B08064.70;23465 B08064.71;22439 B08064.72;24439 B08064.73;26\
      397 B08064.74;27261 B08064.75;26397 B08064.76;27261 B08064.77;30729 B08064.78;31267 B080\
      64.79;25281 B08064.2;25558 B08064.4;28884 B08064.6;29616 B08064.8;28884 B08064.10;29616 \
      B08064.12;31610 B08064.14;32010 B08064.16;32496 B08064.18;33049 B08064.20;33787 B08064.2\
      2;34337 B08064.24;33787 B08064.26;34337 B08064.28;34555 B08064.30;34667 B08064.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06916 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-653231) 33554432, degreeTerms% "06916 1;06920 \
    -1;17269 -1;17435 -1;19691 -2;19872 -2;23391 -1;23465 -1;24375 -1;24439 -1;27143 -2;27261 -2;3\
    1208 -1;31267 -1;25468 -1;25558 -1;29447 -2;29616 -2;31952 -1;32010 -1;32980 -1;33049 -1;3423\
    2 -2;34337 -2;34617 -1;34667 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06920 B08064.0;17269 B08064.82;17435 B08064.65;19691 B08064.83;19872 B08064.67;19691 B080\
      64.84;19872 B08064.69;23391 B08064.85;23465 B08064.71;24375 B08064.86;24439 B08064.73;27\
      143 B08064.87;27261 B08064.75;27143 B08064.88;27261 B08064.77;31208 B08064.89;31267 B080\
      64.79;25468 B08064.3;25558 B08064.4;29447 B08064.7;29616 B08064.8;29447 B08064.11;29616 \
      B08064.12;31952 B08064.15;32010 B08064.16;32980 B08064.19;33049 B08064.20;34232 B08064.2\
      3;34337 B08064.24;34232 B08064.27;34337 B08064.28;34617 B08064.31;34667 B08064.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06916 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1562539) 67108864, degreeTerms% "06916 1;0\
    6919 -1;18585 -1;18810 -1;19691 -1;19872 -1;22862 -1;23146 -1;23391 -1;23465 -1;26239 -1;2\
    6397 -1;27143 -1;27261 -1;30680 -1;30729 -1;31208 -1;31267 -1;28740 -1;28884 -1;29447 -1;2\
    9616 -1;31562 -1;31610 -1;31952 -1;32010 -1;33696 -1;33787 -1;34232 -1;34337 -1;34483 -1;3\
    4555 -1;34617 -1;34667 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06919 B08064.90;18585 B08064.91;18810 B08064.66;19691 B08064.83;19872 B08064.67;22862 B08064.9\
    2;23146 B08064.70;23391 B08064.85;23465 B08064.71;26239 B08064.93;26397 B08064.74;27143 B08064\
    .87;27261 B08064.75;30680 B08064.94;30729 B08064.78;31208 B08064.89;31267 B08064.79;28740 B080\
    64.5;28884 B08064.6;29447 B08064.7;29616 B08064.8;31562 B08064.13;31610 B08064.14;31952 B08064\
    .15;32010 B08064.16;33696 B08064.21;33787 B08064.22;34232 B08064.23;34337 B08064.24;34483 B080\
    64.29;34555 B08064.30;34617 B08064.31;34667 B08064.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1562539) 67108864, degreeTerms% "06916 1;0\
    6919 -1;18585 -1;18810 -1;19691 -1;19872 -1;22862 -1;23146 -1;23391 -1;23465 -1;26239 -1;2\
    6397 -1;27143 -1;27261 -1;30680 -1;30729 -1;31208 -1;31267 -1;28740 -1;28884 -1;29447 -1;2\
    9616 -1;31562 -1;31610 -1;31952 -1;32010 -1;33696 -1;33787 -1;34232 -1;34337 -1;34483 -1;3\
    4555 -1;34617 -1;34667 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows08064
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08080


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06916 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-980693) 33554432, degreeTerms% "06916 1;06918 -\
    1;21992 -1;22439 -1;24375 -1;24439 -1;26239 -2;26397 -2;27143 -2;27261 -2;30680 -1;30729 -1;31\
    208 -1;31267 -1;32438 -1;32496 -1;32980 -1;33049 -1;33696 -2;33787 -2;34232 -2;34337 -2;34483 \
    -1;34555 -1;34617 -1;34667 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06918 B08064.0;21992 B08064.95;22439 B08064.72;24375 B08064.86;24439 B08064.73;26239 B080\
      64.93;26397 B08064.74;27143 B08064.87;27261 B08064.75;26239 B08064.96;26397 B08064.76;27\
      143 B08064.88;27261 B08064.77;30680 B08064.94;30729 B08064.78;31208 B08064.89;31267 B080\
      64.79;32438 B08064.17;32496 B08064.18;32980 B08064.19;33049 B08064.20;33696 B08064.21;33\
      787 B08064.22;34232 B08064.23;34337 B08064.24;33696 B08064.25;33787 B08064.26;34232 B080\
      64.27;34337 B08064.28;34483 B08064.29;34555 B08064.30;34617 B08064.31;34667 B08064.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06916 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1580335) 67108864, degreeTerms% "06916 1;06917 \
    -1;25096 -1;25281 -1;25468 -1;25558 -1;28740 -2;28884 -2;29447 -2;29616 -2;31562 -1;31610 -1;3\
    1952 -1;32010 -1;32438 -1;32496 -1;32980 -1;33049 -1;33696 -2;33787 -2;34232 -2;34337 -2;3448\
    3 -1;34555 -1;34617 -1;34667 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06917 B08064.0;25096 B08064.1;25281 B08064.2;25468 B08064.3;25558 B08064.4;28740 B08064.5;2888\
    4 B08064.6;29447 B08064.7;29616 B08064.8;28740 B08064.9;28884 B08064.10;29447 B08064.11;29616 \
    B08064.12;31562 B08064.13;31610 B08064.14;31952 B08064.15;32010 B08064.16;32438 B08064.17;3249\
    6 B08064.18;32980 B08064.19;33049 B08064.20;33696 B08064.21;33787 B08064.22;34232 B08064.23;34\
    337 B08064.24;33696 B08064.25;33787 B08064.26;34232 B08064.27;34337 B08064.28;34483 B08064.29;\
    34555 B08064.30;34617 B08064.31;34667 B08064.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03432 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1395733) 33554432, degreeTerms% "03432 1;03436 \
    -1;06928 -1;08189 -1;10843 -1;11671 -1;10864 -1;11716 -1;14221 -1;14451 -1;13182 -1;14576 -1;1\
    4980 -1;15329 -1;15008 -1;15380 -1;15620 -1;15771 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03436 B08064.33;06928 B08064.49;08189 B08064.34;10843 B08064.97;11671 B08064.36;10864 B08064.9\
    8;11716 B08064.38;14221 B08064.52;14451 B08064.40;13182 B08064.53;14576 B08064.99;14980 B08064\
    .100;15329 B08064.44;15008 B08064.101;15380 B08064.102;15620 B08064.56;15771 B08064.48"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03432 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-9555) 67108864, degreeTerms% "03432 1;03441 -1;\
    06901 -1;08189 -1;10791 -1;11671 -1;10823 -1;11716 -1;14148 -1;14451 -1;13257 -1;14576 -1;1493\
    8 -1;15329 -1;15031 -1;15380 -1;15601 -1;15771 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03441 B08064.33;06901 B08064.0;08189 B08064.34;10791 B08064.35;11671 B08064.36;10823 B08064.10\
    3;11716 B08064.38;14148 B08064.39;14451 B08064.40;13257 B08064.41;14576 B08064.99;14938 B08064\
    .43;15329 B08064.44;15031 B08064.104;15380 B08064.102;15601 B08064.47;15771 B08064.48"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03432 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-540579) 67108864, degreeTerms% "03432 1;03435 -\
    1;08967 -1;10843 -1;10791 -1;11671 -1;13441 -1;14221 -1;14148 -1;14451 -1;13863 -1;14980 -1;14\
    938 -1;15329 -1;15479 -1;15620 -1;15601 -1;15771 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03435 B08064.33;08967 B08064.58;10791 B08064.35;10843 B08064.97;11671 B08064.36;13441 B08064.5\
    9;14148 B08064.39;14221 B08064.52;14451 B08064.40;13863 B08064.60;14938 B08064.43;14980 B08064\
    .100;15329 B08064.44;15479 B08064.61;15601 B08064.47;15620 B08064.56;15771 B08064.48"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03432 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-118783) 67108864, degreeTerms% "03432 1;03434 -\
    1;09072 -1;10864 -1;10823 -1;11716 -1;13441 -1;14221 -1;14148 -1;14451 -1;14003 -1;15008 -1;15\
    031 -1;15380 -1;15479 -1;15620 -1;15601 -1;15771 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03434 B08064.33;09072 B08064.105;10823 B08064.103;10864 B08064.98;11716 B08064.38;13441 B08064\
    .59;14148 B08064.39;14221 B08064.52;14451 B08064.40;14003 B08064.106;15031 B08064.104;15008 B0\
    8064.101;15380 B08064.102;15479 B08064.61;15601 B08064.47;15620 B08064.56;15771 B08064.48"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03432 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1480899) 16777216, degreeTerms% "03432 1;03433 \
    -1;12054 -1;13182 -1;13257 -1;14576 -1;13863 -1;14980 -1;14938 -1;15329 -1;14003 -1;15008 -1;1\
    5031 -1;15380 -1;15479 -1;15620 -1;15601 -1;15771 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03433 B08064.33;12054 B08064.107;13257 B08064.41;13182 B08064.53;14576 B08064.99;13863 B08064.\
    60;14938 B08064.43;14980 B08064.100;15329 B08064.44;14003 B08064.106;15031 B08064.104;15008 B0\
    8064.101;15380 B08064.102;15479 B08064.61;15601 B08064.47;15620 B08064.56;15771 B08064.48"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06922 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-362433) 16777216, degreeTerms% "06922 1;06928 -\
    1;16658 -1;17436 -1;18811 -1;19873 -1;18814 -1;19874 -1;23147 -1;23466 -1;22442 -1;24441 -1;26\
    398 -1;27262 -1;26402 -1;27265 -1;30730 -1;31269 -1;25295 -1;25566 -1;28892 -1;29626 -1;28893 \
    -1;29627 -1;31613 -1;32014 -1;32499 -1;33053 -1;33791 -1;34342 -1;33792 -1;34343 -1;34559 -1;3\
    4670 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06928 B08064.0;16658 B08064.64;17436 B08064.65;18811 B08064.66;19873 B08064.67;18814 B080\
      64.68;19874 B08064.69;23147 B08064.70;23466 B08064.71;22442 B08064.72;24441 B08064.73;26\
      398 B08064.74;27262 B08064.75;26402 B08064.76;27265 B08064.77;30730 B08064.78;31269 B080\
      64.79;25295 B08064.2;25566 B08064.4;28892 B08064.6;29626 B08064.8;28893 B08064.10;29627 \
      B08064.12;31613 B08064.80;32014 B08064.81;32499 B08064.18;33053 B08064.20;33791 B08064.2\
      2;34342 B08064.24;33792 B08064.26;34343 B08064.28;34559 B08064.30;34670 B08064.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06922 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1167561) 67108864, degreeTerms% "06922 1;06\
    927 -1;17265 -1;17436 -1;19692 -1;19873 -1;19693 -1;19874 -1;23392 -1;23466 -1;24377 -1;24\
    441 -1;27144 -1;27262 -1;27147 -1;27265 -1;31210 -1;31269 -1;25464 -1;25566 -1;29457 -1;29\
    626 -1;29458 -1;29627 -1;31961 -1;32014 -1;32984 -1;33053 -1;34237 -1;34342 -1;34238 -1;34\
    343 -1;34620 -1;34670 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06927 B08064.0;17265 B08064.108;17436 B08064.65;19692 B08064.83;19873 B08064.67;19693 B08064.8\
    4;19874 B08064.69;23392 B08064.85;23466 B08064.71;24377 B08064.86;24441 B08064.73;27144 B08064\
    .87;27262 B08064.75;27147 B08064.88;27265 B08064.77;31210 B08064.89;31269 B08064.79;25464 B080\
    64.109;25566 B08064.4;29457 B08064.7;29626 B08064.8;29458 B08064.11;29627 B08064.12;31961 B080\
    64.15;32014 B08064.81;32984 B08064.19;33053 B08064.20;34237 B08064.23;34342 B08064.24;34238 B0\
    8064.27;34343 B08064.28;34620 B08064.31;34670 B08064.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06922 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-667809) 33554432, degreeTerms% "06922 1;06926 -\
    1;18586 -1;18811 -1;19692 -1;19873 -1;22863 -1;23147 -1;23392 -1;23466 -1;26240 -1;26398 -1;27\
    144 -1;27262 -1;30681 -1;30730 -1;31210 -1;31269 -1;28748 -1;28892 -1;29457 -1;29626 -1;31569 \
    -1;31613 -1;31961 -1;32014 -1;33700 -1;33791 -1;34237 -1;34342 -1;34487 -1;34559 -1;34620 -1;3\
    4670 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06926 B08064.0;18586 B08064.91;18811 B08064.66;19692 B08064.83;19873 B08064.67;22863 B080\
      64.92;23147 B08064.70;23392 B08064.85;23466 B08064.71;26240 B08064.93;26398 B08064.74;27\
      144 B08064.87;27262 B08064.75;30681 B08064.94;30730 B08064.78;31210 B08064.89;31269 B080\
      64.79;28748 B08064.5;28892 B08064.6;29457 B08064.7;29626 B08064.8;31569 B08064.13;31613 \
      B08064.80;31961 B08064.15;32014 B08064.81;33700 B08064.21;33791 B08064.22;34237 B08064.2\
      3;34342 B08064.24;34487 B08064.29;34559 B08064.30;34620 B08064.31;34670 B08064.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06922 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-967757) 67108864, degreeTerms% "06922 1;06\
    925 -1;18589 -1;18814 -1;19693 -1;19874 -1;22863 -1;23147 -1;23392 -1;23466 -1;26244 -1;26\
    402 -1;27147 -1;27265 -1;30681 -1;30730 -1;31210 -1;31269 -1;28749 -1;28893 -1;29458 -1;29\
    627 -1;31569 -1;31613 -1;31961 -1;32014 -1;33701 -1;33792 -1;34238 -1;34343 -1;34487 -1;34\
    559 -1;34620 -1;34670 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06925 B08064.0;18589 B08064.110;18814 B08064.68;19693 B08064.84;19874 B08064.69;22863 B08064.9\
    2;23147 B08064.70;23392 B08064.85;23466 B08064.71;26244 B08064.96;26402 B08064.76;27147 B08064\
    .88;27265 B08064.77;30681 B08064.94;30730 B08064.78;31210 B08064.89;31269 B08064.79;28749 B080\
    64.9;28893 B08064.10;29458 B08064.11;29627 B08064.12;31569 B08064.13;31613 B08064.80;31961 B08\
    064.15;32014 B08064.81;33701 B08064.25;33792 B08064.26;34238 B08064.27;34343 B08064.28;34487 B\
    08064.29;34559 B08064.30;34620 B08064.31;34670 B08064.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06922 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1050659) 67108864, degreeTerms% "06922 1;0\
    6924 -1;21995 -1;22442 -1;24377 -1;24441 -1;26240 -1;26398 -1;27144 -1;27262 -1;26244 -1;2\
    6402 -1;27147 -1;27265 -1;30681 -1;30730 -1;31210 -1;31269 -1;32441 -1;32499 -1;32984 -1;3\
    3053 -1;33700 -1;33791 -1;34237 -1;34342 -1;33701 -1;33792 -1;34238 -1;34343 -1;34487 -1;3\
    4559 -1;34620 -1;34670 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06924 B08064.0;21995 B08064.95;22442 B08064.72;24377 B08064.86;24441 B08064.73;26240 B080\
      64.93;26398 B08064.74;27144 B08064.87;27262 B08064.75;26244 B08064.96;26402 B08064.76;27\
      147 B08064.88;27265 B08064.77;30681 B08064.94;30730 B08064.78;31210 B08064.89;31269 B080\
      64.79;32441 B08064.17;32499 B08064.18;32984 B08064.19;33053 B08064.20;33700 B08064.21;33\
      791 B08064.22;34237 B08064.23;34342 B08064.24;33701 B08064.25;33792 B08064.26;34238 B080\
      64.27;34343 B08064.28;34487 B08064.29;34559 B08064.30;34620 B08064.31;34670 B08064.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06922 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-567537) 33554432, degreeTerms% "06922 1;06\
    923 -1;25110 -1;25295 -1;25464 -1;25566 -1;28748 -1;28892 -1;29457 -1;29626 -1;28749 -1;28\
    893 -1;29458 -1;29627 -1;31569 -1;31613 -1;31961 -1;32014 -1;32441 -1;32499 -1;32984 -1;33\
    053 -1;33700 -1;33791 -1;34237 -1;34342 -1;33701 -1;33792 -1;34238 -1;34343 -1;34487 -1;34\
    559 -1;34620 -1;34670 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06923 B08064.0;25110 B08064.1;25295 B08064.2;25464 B08064.109;25566 B08064.4;28748 B08064.5;28\
    892 B08064.6;29457 B08064.7;29626 B08064.8;28749 B08064.9;28893 B08064.10;29458 B08064.11;2962\
    7 B08064.12;31569 B08064.13;31613 B08064.80;31961 B08064.15;32014 B08064.81;32441 B08064.17;32\
    499 B08064.18;32984 B08064.19;33053 B08064.20;33700 B08064.21;33791 B08064.22;34237 B08064.23;\
    34342 B08064.24;33701 B08064.25;33792 B08064.26;34238 B08064.27;34343 B08064.28;34487 B08064.2\
    9;34559 B08064.30;34620 B08064.31;34670 B08064.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03487 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-269551) 16777216, degreeTerms% "03487 1;03490 \
    -1;06934 -1;08212 -1;10871 -2;11742 -2;14227 -1;14474 -1;13169 -1;14572 -1;15001 -2;15376 -2;1\
    5626 -1;15788 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03490 B08064.33;06934 B08064.49;08212 B08064.34;10871 B08064.97;11742 B08064.36;10871 B08064.9\
    8;11742 B08064.38;14227 B08064.52;14474 B08064.40;13169 B08064.53;14572 B08064.42;15001 B08064\
    .100;15376 B08064.44;15001 B08064.101;15376 B08064.46;15626 B08064.56;15788 B08064.48"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03487 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-64449) 4194304, degreeTerms% "03487 1;0349\
    1 -1;06933 -1;08212 -1;10869 -2;11742 -2;14226 -1;14474 -1;13167 -1;14572 -1;14999 -2;1537\
    6 -2;15625 -1;15788 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03491 B08064.33;06933 B08064.0;08212 B08064.34;10869 B08064.35;11742 B08064.36;10869 B080\
      64.37;11742 B08064.38;14226 B08064.39;14474 B08064.40;13167 B08064.41;14572 B08064.42;14\
      999 B08064.43;15376 B08064.44;14999 B08064.45;15376 B08064.46;15625 B08064.47;15788 B080\
      64.48"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03487 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-146461) 33554432, degreeTerms% "03487 1;03489 \
    -1;09086 -1;10871 -1;10869 -1;11742 -1;13453 -1;14227 -1;14226 -1;14474 -1;13975 -1;15001 -1;1\
    4999 -1;15376 -1;15495 -1;15626 -1;15625 -1;15788 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03489 B08064.57;09086 B08064.58;10869 B08064.35;10871 B08064.97;11742 B08064.36;13453 B08064.5\
    9;14226 B08064.39;14227 B08064.52;14474 B08064.40;13975 B08064.60;14999 B08064.43;15001 B08064\
    .100;15376 B08064.44;15495 B08064.61;15625 B08064.47;15626 B08064.56;15788 B08064.48"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08080
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08096


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03487 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-146461) 33554432, degreeTerms% "03487 1;03489 -\
    1;09086 -1;10871 -1;10869 -1;11742 -1;13453 -1;14227 -1;14226 -1;14474 -1;13975 -1;15001 -1;14\
    999 -1;15376 -1;15495 -1;15626 -1;15625 -1;15788 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03489 B08064.57;09086 B08064.58;10869 B08064.35;10871 B08064.97;11742 B08064.36;13453 B08064.5\
    9;14226 B08064.39;14227 B08064.52;14474 B08064.40;13975 B08064.60;14999 B08064.43;15001 B08064\
    .100;15376 B08064.44;15495 B08064.61;15625 B08064.47;15626 B08064.56;15788 B08064.48"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03487 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-310099) 33554432, degreeTerms% "03487 1;03488 -\
    1;12028 -1;13169 -1;13167 -1;14572 -1;13975 -2;15001 -2;14999 -2;15376 -2;15495 -1;15626 -1;15\
    625 -1;15788 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03488 B08064.33;12028 B08064.62;13167 B08064.41;13169 B08064.53;14572 B08064.42;13975 B08064.6\
    0;14999 B08064.43;15001 B08064.100;15376 B08064.44;13975 B08064.63;14999 B08064.45;15001 B0806\
    4.101;15376 B08064.46;15495 B08064.61;15625 B08064.47;15626 B08064.56;15788 B08064.48"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06929 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1279557) 67108864, degreeTerms% "06929 1;06934 \
    -1;16659 -1;17437 -1;18815 -2;19875 -2;23148 -1;23467 -1;22440 -1;24440 -1;26401 -2;27264 -2;3\
    0731 -1;31270 -1;25296 -1;25567 -1;28894 -2;29628 -2;31614 -1;32015 -1;32500 -1;33054 -1;3379\
    3 -2;34344 -2;34560 -1;34671 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06934 B08064.0;16659 B08064.64;17437 B08064.65;18815 B08064.66;19875 B08064.67;18815 B080\
      64.68;19875 B08064.69;23148 B08064.70;23467 B08064.71;22440 B08064.72;24440 B08064.73;26\
      401 B08064.74;27264 B08064.75;26401 B08064.76;27264 B08064.77;30731 B08064.78;31270 B080\
      64.79;25296 B08064.2;25567 B08064.4;28894 B08064.6;29628 B08064.8;28894 B08064.10;29628 \
      B08064.12;31614 B08064.80;32015 B08064.81;32500 B08064.18;33054 B08064.20;33793 B08064.2\
      2;34344 B08064.24;33793 B08064.26;34344 B08064.28;34560 B08064.30;34671 B08064.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06929 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1979421) 67108864, degreeTerms% "06929 1;06933 \
    -1;17270 -1;17437 -1;19695 -2;19875 -2;23394 -1;23467 -1;24376 -1;24440 -1;27146 -2;27264 -2;3\
    1211 -1;31270 -1;25474 -1;25567 -1;29459 -2;29628 -2;31962 -1;32015 -1;32985 -1;33054 -1;3423\
    9 -2;34344 -2;34621 -1;34671 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06933 B08064.0;17270 B08064.82;17437 B08064.65;19695 B08064.83;19875 B08064.67;19695 B080\
      64.84;19875 B08064.69;23394 B08064.85;23467 B08064.71;24376 B08064.86;24440 B08064.73;27\
      146 B08064.87;27264 B08064.75;27146 B08064.88;27264 B08064.77;31211 B08064.89;31270 B080\
      64.79;25474 B08064.3;25567 B08064.4;29459 B08064.7;29628 B08064.8;29459 B08064.11;29628 \
      B08064.12;31962 B08064.15;32015 B08064.81;32985 B08064.19;33054 B08064.20;34239 B08064.2\
      3;34344 B08064.24;34239 B08064.27;34344 B08064.28;34621 B08064.31;34671 B08064.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06929 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-586435) 33554432, degreeTerms% "06929 1;06932 -\
    1;18590 -1;18815 -1;19695 -1;19875 -1;22864 -1;23148 -1;23394 -1;23467 -1;26243 -1;26401 -1;27\
    146 -1;27264 -1;30682 -1;30731 -1;31211 -1;31270 -1;28750 -1;28894 -1;29459 -1;29628 -1;31570 \
    -1;31614 -1;31962 -1;32015 -1;33702 -1;33793 -1;34239 -1;34344 -1;34488 -1;34560 -1;34621 -1;3\
    4671 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06932 B08064.90;18590 B08064.91;18815 B08064.66;19695 B08064.83;19875 B08064.67;22864 B08064.9\
    2;23148 B08064.70;23394 B08064.85;23467 B08064.71;26243 B08064.93;26401 B08064.74;27146 B08064\
    .87;27264 B08064.75;30682 B08064.94;30731 B08064.78;31211 B08064.89;31270 B08064.79;28750 B080\
    64.5;28894 B08064.6;29459 B08064.7;29628 B08064.8;31570 B08064.13;31614 B08064.80;31962 B08064\
    .15;32015 B08064.81;33702 B08064.21;33793 B08064.22;34239 B08064.23;34344 B08064.24;34488 B080\
    64.29;34560 B08064.30;34621 B08064.31;34671 B08064.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-586435) 33554432, degreeTerms% "06929 1;06932 -\
    1;18590 -1;18815 -1;19695 -1;19875 -1;22864 -1;23148 -1;23394 -1;23467 -1;26243 -1;26401 -1;27\
    146 -1;27264 -1;30682 -1;30731 -1;31211 -1;31270 -1;28750 -1;28894 -1;29459 -1;29628 -1;31570 \
    -1;31614 -1;31962 -1;32015 -1;33702 -1;33793 -1;34239 -1;34344 -1;34488 -1;34560 -1;34621 -1;3\
    4671 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06929 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-673687) 67108864, degreeTerms% "06929 1;06931 -\
    1;21993 -1;22440 -1;24376 -1;24440 -1;26243 -2;26401 -2;27146 -2;27264 -2;30682 -1;30731 -1;31\
    211 -1;31270 -1;32442 -1;32500 -1;32985 -1;33054 -1;33702 -2;33793 -2;34239 -2;34344 -2;34488 \
    -1;34560 -1;34621 -1;34671 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06931 B08064.0;21993 B08064.95;22440 B08064.72;24376 B08064.86;24440 B08064.73;26243 B080\
      64.93;26401 B08064.74;27146 B08064.87;27264 B08064.75;26243 B08064.96;26401 B08064.76;27\
      146 B08064.88;27264 B08064.77;30682 B08064.94;30731 B08064.78;31211 B08064.89;31270 B080\
      64.79;32442 B08064.17;32500 B08064.18;32985 B08064.19;33054 B08064.20;33702 B08064.21;33\
      793 B08064.22;34239 B08064.23;34344 B08064.24;33702 B08064.25;33793 B08064.26;34239 B080\
      64.27;34344 B08064.28;34488 B08064.29;34560 B08064.30;34621 B08064.31;34671 B08064.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06929 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1014513) 67108864, degreeTerms% "06929 1;06930 \
    -1;25111 -1;25296 -1;25474 -1;25567 -1;28750 -2;28894 -2;29459 -2;29628 -2;31570 -1;31614 -1;3\
    1962 -1;32015 -1;32442 -1;32500 -1;32985 -1;33054 -1;33702 -2;33793 -2;34239 -2;34344 -2;3448\
    8 -1;34560 -1;34621 -1;34671 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06930 B08064.0;25111 B08064.1;25296 B08064.2;25474 B08064.3;25567 B08064.4;28750 B08064.5;2889\
    4 B08064.6;29459 B08064.7;29628 B08064.8;28750 B08064.9;28894 B08064.10;29459 B08064.11;29628 \
    B08064.12;31570 B08064.13;31614 B08064.80;31962 B08064.15;32015 B08064.81;32442 B08064.17;3250\
    0 B08064.18;32985 B08064.19;33054 B08064.20;33702 B08064.21;33793 B08064.22;34239 B08064.23;34\
    344 B08064.24;33702 B08064.25;33793 B08064.26;34239 B08064.27;34344 B08064.28;34488 B08064.29;\
    34560 B08064.30;34621 B08064.31;34671 B08064.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03503 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-345825) 8388608, degreeTerms% "03503 1;0350\
    7 -1;06940 -1;08222 -1;10850 -2;11749 -2;14233 -1;14480 -1;13188 -1;14592 -1;14994 -2;1539\
    4 -2;15631 -1;15793 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03507 B08064.33;06940 B08064.0;08222 B08064.34;10850 B08064.35;11749 B08064.36;10850 B080\
      64.37;11749 B08064.38;14233 B08064.39;14480 B08064.40;13188 B08064.41;14592 B08064.42;14\
      994 B08064.43;15394 B08064.44;14994 B08064.45;15394 B08064.46;15631 B08064.47;15793 B080\
      64.48"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03503 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-805159) 67108864, degreeTerms% "03503 1;03506 -\
    1;07003 -1;08222 -1;10914 -2;11749 -2;14292 -1;14480 -1;13341 -1;14592 -1;15093 -2;15394 -2;15\
    692 -1;15793 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03506 B08064.33;07003 B08064.49;08222 B08064.34;10914 B08064.97;11749 B08064.36;10914 B08064.9\
    8;11749 B08064.38;14292 B08064.52;14480 B08064.40;13341 B08064.53;14592 B08064.42;15093 B08064\
    .54;15394 B08064.44;15093 B08064.55;15394 B08064.46;15692 B08064.56;15793 B08064.48"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03503 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-144709) 8388608, degreeTerms% "03503 1;03505 -\
    1;09000 -1;10850 -1;10914 -1;11749 -1;13414 -1;14233 -1;14292 -1;14480 -1;13911 -1;14994 -1;15\
    093 -1;15394 -1;15443 -1;15631 -1;15692 -1;15793 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03505 B08064.57;09000 B08064.58;10850 B08064.35;10914 B08064.97;11749 B08064.36;13414 B08064.1\
    11;14233 B08064.39;14292 B08064.52;14480 B08064.40;13911 B08064.60;14994 B08064.43;15093 B0806\
    4.54;15394 B08064.44;15443 B08064.112;15631 B08064.47;15692 B08064.56;15793 B08064.48"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-144709) 8388608, degreeTerms% "03503 1;03505 -\
    1;09000 -1;10850 -1;10914 -1;11749 -1;13414 -1;14233 -1;14292 -1;14480 -1;13911 -1;14994 -1;15\
    093 -1;15394 -1;15443 -1;15631 -1;15692 -1;15793 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03503 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-4066941) 67108864, degreeTerms% "03503 1;0\
    3504 -1;12060 -1;13188 -1;13341 -1;14592 -1;13911 -2;14994 -2;15093 -2;15394 -2;15443 -1;1\
    5631 -1;15692 -1;15793 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03504 B08064.33;12060 B08064.62;13188 B08064.41;13341 B08064.53;14592 B08064.42;13911 B08064.6\
    0;14994 B08064.43;15093 B08064.54;15394 B08064.44;13911 B08064.63;14994 B08064.45;15093 B08064\
    .55;15394 B08064.46;15443 B08064.112;15631 B08064.47;15692 B08064.56;15793 B08064.48"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06935 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (6405) 8388608, degreeTerms% "06935 1;06940 \
    -1;16660 -1;17439 -1;18812 -2;19876 -2;23149 -1;23468 -1;22443 -1;24444 -1;26400 -2;27267 \
    -2;30732 -1;31271 -1;25298 -1;25569 -1;28897 -2;29631 -2;31615 -1;32016 -1;32501 -1;33055 \
    -1;33794 -2;34345 -2;34561 -1;34672 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06940 B08064.0;16660 B08064.64;17439 B08064.65;18812 B08064.66;19876 B08064.67;18812 B080\
      64.68;19876 B08064.69;23149 B08064.70;23468 B08064.71;22443 B08064.72;24444 B08064.73;26\
      400 B08064.74;27267 B08064.75;26400 B08064.76;27267 B08064.77;30732 B08064.78;31271 B080\
      64.79;25298 B08064.2;25569 B08064.4;28897 B08064.6;29631 B08064.8;28897 B08064.10;29631 \
      B08064.12;31615 B08064.80;32016 B08064.81;32501 B08064.18;33055 B08064.20;33794 B08064.2\
      2;34345 B08064.24;33794 B08064.26;34345 B08064.28;34561 B08064.30;34672 B08064.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06935 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-10021) 1048576, degreeTerms% "06935 1;0693\
    9 -1;17272 -1;17439 -1;19696 -2;19876 -2;23395 -1;23468 -1;24380 -1;24444 -1;27149 -2;2726\
    7 -2;31214 -1;31271 -1;25476 -1;25569 -1;29462 -2;29631 -2;31965 -1;32016 -1;32986 -1;3305\
    5 -1;34240 -2;34345 -2;34622 -1;34672 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06939 B08064.0;17272 B08064.82;17439 B08064.65;19696 B08064.83;19876 B08064.67;19696 B080\
      64.84;19876 B08064.69;23395 B08064.85;23468 B08064.71;24380 B08064.86;24444 B08064.73;27\
      149 B08064.87;27267 B08064.75;27149 B08064.88;27267 B08064.77;31214 B08064.89;31271 B080\
      64.79;25476 B08064.3;25569 B08064.4;29462 B08064.7;29631 B08064.8;29462 B08064.11;29631 \
      B08064.12;31965 B08064.15;32016 B08064.81;32986 B08064.19;33055 B08064.20;34240 B08064.2\
      3;34345 B08064.24;34240 B08064.27;34345 B08064.28;34622 B08064.31;34672 B08064.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06935 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-418711) 33554432, degreeTerms% "06935 1;06\
    938 -1;18587 -1;18812 -1;19696 -1;19876 -1;22865 -1;23149 -1;23395 -1;23468 -1;26242 -1;26\
    400 -1;27149 -1;27267 -1;30685 -1;30732 -1;31214 -1;31271 -1;28753 -1;28897 -1;29462 -1;29\
    631 -1;31573 -1;31615 -1;31965 -1;32016 -1;33703 -1;33794 -1;34240 -1;34345 -1;34489 -1;34\
    561 -1;34622 -1;34672 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06938 B08064.90;18587 B08064.91;18812 B08064.66;19696 B08064.83;19876 B08064.67;22865 B08064.9\
    2;23149 B08064.70;23395 B08064.85;23468 B08064.71;26242 B08064.93;26400 B08064.74;27149 B08064\
    .87;27267 B08064.75;30685 B08064.94;30732 B08064.78;31214 B08064.89;31271 B08064.79;28753 B080\
    64.5;28897 B08064.6;29462 B08064.7;29631 B08064.8;31573 B08064.13;31615 B08064.80;31965 B08064\
    .15;32016 B08064.81;33703 B08064.21;33794 B08064.22;34240 B08064.23;34345 B08064.24;34489 B080\
    64.29;34561 B08064.30;34622 B08064.31;34672 B08064.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08096
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08112


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06935 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-418711) 33554432, degreeTerms% "06935 1;06938 -\
    1;18587 -1;18812 -1;19696 -1;19876 -1;22865 -1;23149 -1;23395 -1;23468 -1;26242 -1;26400 -1;27\
    149 -1;27267 -1;30685 -1;30732 -1;31214 -1;31271 -1;28753 -1;28897 -1;29462 -1;29631 -1;31573 \
    -1;31615 -1;31965 -1;32016 -1;33703 -1;33794 -1;34240 -1;34345 -1;34489 -1;34561 -1;34622 -1;3\
    4672 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06938 B08064.90;18587 B08064.91;18812 B08064.66;19696 B08064.83;19876 B08064.67;22865 B08064.9\
    2;23149 B08064.70;23395 B08064.85;23468 B08064.71;26242 B08064.93;26400 B08064.74;27149 B08064\
    .87;27267 B08064.75;30685 B08064.94;30732 B08064.78;31214 B08064.89;31271 B08064.79;28753 B080\
    64.5;28897 B08064.6;29462 B08064.7;29631 B08064.8;31573 B08064.13;31615 B08064.80;31965 B08064\
    .15;32016 B08064.81;33703 B08064.21;33794 B08064.22;34240 B08064.23;34345 B08064.24;34489 B080\
    64.29;34561 B08064.30;34622 B08064.31;34672 B08064.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06935 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (32783) 16777216, degreeTerms% "06935 1;0693\
    7 -1;21996 -1;22443 -1;24380 -1;24444 -1;26242 -2;26400 -2;27149 -2;27267 -2;30685 -1;3073\
    2 -1;31214 -1;31271 -1;32443 -1;32501 -1;32986 -1;33055 -1;33703 -2;33794 -2;34240 -2;3434\
    5 -2;34489 -1;34561 -1;34622 -1;34672 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06937 B08064.0;21996 B08064.95;22443 B08064.72;24380 B08064.86;24444 B08064.73;26242 B080\
      64.93;26400 B08064.74;27149 B08064.87;27267 B08064.75;26242 B08064.96;26400 B08064.76;27\
      149 B08064.88;27267 B08064.77;30685 B08064.94;30732 B08064.78;31214 B08064.89;31271 B080\
      64.79;32443 B08064.17;32501 B08064.18;32986 B08064.19;33055 B08064.20;33703 B08064.21;33\
      794 B08064.22;34240 B08064.23;34345 B08064.24;33703 B08064.25;33794 B08064.26;34240 B080\
      64.27;34345 B08064.28;34489 B08064.29;34561 B08064.30;34622 B08064.31;34672 B08064.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06935 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (2191) 8388608, degreeTerms% "06935 1;06936 -1;25\
    113 -1;25298 -1;25476 -1;25569 -1;28753 -2;28897 -2;29462 -2;29631 -2;31573 -1;31615 -1;31965 \
    -1;32016 -1;32443 -1;32501 -1;32986 -1;33055 -1;33703 -2;33794 -2;34240 -2;34345 -2;34489 -1;3\
    4561 -1;34622 -1;34672 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06936 B08064.0;25113 B08064.1;25298 B08064.2;25476 B08064.3;25569 B08064.4;28753 B08064.5;2889\
    7 B08064.6;29462 B08064.7;29631 B08064.8;28753 B08064.9;28897 B08064.10;29462 B08064.11;29631 \
    B08064.12;31573 B08064.13;31615 B08064.80;31965 B08064.15;32016 B08064.81;32443 B08064.17;3250\
    1 B08064.18;32986 B08064.19;33055 B08064.20;33703 B08064.21;33794 B08064.22;34240 B08064.23;34\
    345 B08064.24;33703 B08064.25;33794 B08064.26;34240 B08064.27;34345 B08064.28;34489 B08064.29;\
    34561 B08064.30;34622 B08064.31;34672 B08064.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06941 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-808129) 33554432, degreeTerms% "06941 1;06946 -\
    1;16661 -1;17440 -1;18816 -2;19877 -2;23151 -1;23469 -1;22467 -1;24445 -1;26410 -2;27269 -2;30\
    733 -1;31272 -1;25278 -1;25557 -1;28883 -2;29615 -2;31609 -1;32009 -1;32502 -1;33056 -1;33795 \
    -2;34346 -2;34562 -1;34673 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06946 B08064.0;16661 B08064.64;17440 B08064.65;18816 B08064.113;19877 B08064.67;18816 B08064.1\
    14;19877 B08064.69;23151 B08064.70;23469 B08064.71;22467 B08064.72;24445 B08064.73;26410 B0806\
    4.115;27269 B08064.75;26410 B08064.116;27269 B08064.77;30733 B08064.78;31272 B08064.79;25278 B\
    08064.2;25557 B08064.4;28883 B08064.6;29615 B08064.8;28883 B08064.10;29615 B08064.12;31609 B08\
    064.14;32009 B08064.16;32502 B08064.18;33056 B08064.20;33795 B08064.22;34346 B08064.24;33795 B\
    08064.26;34346 B08064.28;34562 B08064.30;34673 B08064.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06941 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-826587) 33554432, degreeTerms% "06941 1;06945 -\
    1;17273 -1;17440 -1;19698 -2;19877 -2;23397 -1;23469 -1;24390 -1;24445 -1;27160 -2;27269 -2;31\
    215 -1;31272 -1;25467 -1;25557 -1;29446 -2;29615 -2;31951 -1;32009 -1;32987 -1;33056 -1;34241 \
    -2;34346 -2;34623 -1;34673 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06945 B08064.0;17273 B08064.82;17440 B08064.65;19698 B08064.83;19877 B08064.67;19698 B080\
      64.84;19877 B08064.69;23397 B08064.85;23469 B08064.71;24390 B08064.86;24445 B08064.73;27\
      160 B08064.87;27269 B08064.75;27160 B08064.88;27269 B08064.77;31215 B08064.89;31272 B080\
      64.79;25467 B08064.3;25557 B08064.4;29446 B08064.7;29615 B08064.8;29446 B08064.11;29615 \
      B08064.12;31951 B08064.15;32009 B08064.16;32987 B08064.19;33056 B08064.20;34241 B08064.2\
      3;34346 B08064.24;34241 B08064.27;34346 B08064.28;34623 B08064.31;34673 B08064.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06941 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1549983) 67108864, degreeTerms% "06941 1;06\
    944 -1;18591 -1;18816 -1;19698 -1;19877 -1;22867 -1;23151 -1;23397 -1;23469 -1;26254 -1;26\
    410 -1;27160 -1;27269 -1;30686 -1;30733 -1;31215 -1;31272 -1;28739 -1;28883 -1;29446 -1;29\
    615 -1;31561 -1;31609 -1;31951 -1;32009 -1;33704 -1;33795 -1;34241 -1;34346 -1;34490 -1;34\
    562 -1;34623 -1;34673 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06944 B08064.90;18591 B08064.91;18816 B08064.113;19698 B08064.83;19877 B08064.67;22867 B08064.\
    92;23151 B08064.70;23397 B08064.85;23469 B08064.71;26254 B08064.93;26410 B08064.115;27160 B080\
    64.87;27269 B08064.75;30686 B08064.94;30733 B08064.78;31215 B08064.89;31272 B08064.79;28739 B0\
    8064.5;28883 B08064.6;29446 B08064.7;29615 B08064.8;31561 B08064.13;31609 B08064.14;31951 B080\
    64.15;32009 B08064.16;33704 B08064.21;33795 B08064.22;34241 B08064.23;34346 B08064.24;34490 B0\
    8064.29;34562 B08064.30;34623 B08064.31;34673 B08064.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1549983) 67108864, degreeTerms% "06941 1;06\
    944 -1;18591 -1;18816 -1;19698 -1;19877 -1;22867 -1;23151 -1;23397 -1;23469 -1;26254 -1;26\
    410 -1;27160 -1;27269 -1;30686 -1;30733 -1;31215 -1;31272 -1;28739 -1;28883 -1;29446 -1;29\
    615 -1;31561 -1;31609 -1;31951 -1;32009 -1;33704 -1;33795 -1;34241 -1;34346 -1;34490 -1;34\
    562 -1;34623 -1;34673 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06941 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1188787) 67108864, degreeTerms% "06941 1;06943 \
    -1;22012 -1;22467 -1;24390 -1;24445 -1;26254 -2;26410 -2;27160 -2;27269 -2;30686 -1;30733 -1;3\
    1215 -1;31272 -1;32444 -1;32502 -1;32987 -1;33056 -1;33704 -2;33795 -2;34241 -2;34346 -2;3449\
    0 -1;34562 -1;34623 -1;34673 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06943 B08064.0;22012 B08064.95;22467 B08064.72;24390 B08064.86;24445 B08064.73;26254 B080\
      64.93;26410 B08064.115;27160 B08064.87;27269 B08064.75;26254 B08064.96;26410 B08064.116;\
      27160 B08064.88;27269 B08064.77;30686 B08064.94;30733 B08064.78;31215 B08064.89;31272 B0\
      8064.79;32444 B08064.17;32502 B08064.18;32987 B08064.19;33056 B08064.20;33704 B08064.21;\
      33795 B08064.22;34241 B08064.23;34346 B08064.24;33704 B08064.25;33795 B08064.26;34241 B0\
      8064.27;34346 B08064.28;34490 B08064.29;34562 B08064.30;34623 B08064.31;34673 B08064.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06941 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-786367) 33554432, degreeTerms% "06941 1;06942 -\
    1;25094 -1;25278 -1;25467 -1;25557 -1;28739 -2;28883 -2;29446 -2;29615 -2;31561 -1;31609 -1;31\
    951 -1;32009 -1;32444 -1;32502 -1;32987 -1;33056 -1;33704 -2;33795 -2;34241 -2;34346 -2;34490 \
    -1;34562 -1;34623 -1;34673 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06942 B08064.0;25094 B08064.1;25278 B08064.2;25467 B08064.3;25557 B08064.4;28739 B08064.5;2888\
    3 B08064.6;29446 B08064.7;29615 B08064.8;28739 B08064.9;28883 B08064.10;29446 B08064.11;29615 \
    B08064.12;31561 B08064.13;31609 B08064.14;31951 B08064.15;32009 B08064.16;32444 B08064.17;3250\
    2 B08064.18;32987 B08064.19;33056 B08064.20;33704 B08064.21;33795 B08064.22;34241 B08064.23;34\
    346 B08064.24;33704 B08064.25;33795 B08064.26;34241 B08064.27;34346 B08064.28;34490 B08064.29;\
    34562 B08064.30;34623 B08064.31;34673 B08064.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06947 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (450749) 67108864, degreeTerms% "06947 1;0695\
    3 -1;16663 -1;17441 -1;18817 -1;19878 -1;18818 -1;19879 -1;23152 -1;23470 -1;22470 -1;2444\
    6 -1;26411 -1;27270 -1;26413 -1;27271 -1;30734 -1;31274 -1;25282 -1;25560 -1;28885 -1;2961\
    8 -1;28886 -1;29619 -1;31611 -1;32012 -1;32505 -1;33060 -1;33799 -1;34351 -1;33800 -1;3435\
    2 -1;34566 -1;34675 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06953 B08064.0;16663 B08064.64;17441 B08064.65;18817 B08064.113;19878 B08064.67;18818 B08064.1\
    14;19879 B08064.69;23152 B08064.70;23470 B08064.71;22470 B08064.72;24446 B08064.117;26411 B080\
    64.115;27270 B08064.75;26413 B08064.116;27271 B08064.118;30734 B08064.78;31274 B08064.79;2528\
    2 B08064.2;25560 B08064.4;28885 B08064.6;29618 B08064.8;28886 B08064.10;29619 B08064.12;31611 \
    B08064.14;32012 B08064.16;32505 B08064.18;33060 B08064.20;33799 B08064.22;34351 B08064.24;3380\
    0 B08064.26;34352 B08064.28;34566 B08064.30;34675 B08064.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06947 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (161727) 33554432, degreeTerms% "06947 1;06952 -\
    1;17266 -1;17441 -1;19699 -1;19878 -1;19700 -1;19879 -1;23398 -1;23470 -1;24392 -1;24446 -1;27\
    161 -1;27270 -1;27164 -1;27271 -1;31217 -1;31274 -1;25461 -1;25560 -1;29449 -1;29618 -1;29450 \
    -1;29619 -1;31954 -1;32012 -1;32991 -1;33060 -1;34246 -1;34351 -1;34247 -1;34352 -1;34625 -1;3\
    4675 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06952 B08064.0;17266 B08064.108;17441 B08064.65;19699 B08064.83;19878 B08064.67;19700 B08064.8\
    4;19879 B08064.69;23398 B08064.85;23470 B08064.71;24392 B08064.86;24446 B08064.117;27161 B0806\
    4.87;27270 B08064.75;27164 B08064.88;27271 B08064.118;31217 B08064.89;31274 B08064.79;25461 B0\
    8064.109;25560 B08064.4;29449 B08064.7;29618 B08064.8;29450 B08064.11;29619 B08064.12;31954 B0\
    8064.15;32012 B08064.16;32991 B08064.19;33060 B08064.20;34246 B08064.23;34351 B08064.24;34247 \
    B08064.27;34352 B08064.28;34625 B08064.31;34675 B08064.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06947 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (332265) 33554432, degreeTerms% "06947 1;06951 -\
    1;18592 -1;18817 -1;19699 -1;19878 -1;22868 -1;23152 -1;23398 -1;23470 -1;26255 -1;26411 -1;27\
    161 -1;27270 -1;30687 -1;30734 -1;31217 -1;31274 -1;28741 -1;28885 -1;29449 -1;29618 -1;31563 \
    -1;31611 -1;31954 -1;32012 -1;33708 -1;33799 -1;34246 -1;34351 -1;34494 -1;34566 -1;34625 -1;3\
    4675 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06951 B08064.0;18592 B08064.91;18817 B08064.113;19699 B08064.83;19878 B08064.67;22868 B08064.9\
    2;23152 B08064.70;23398 B08064.85;23470 B08064.71;26255 B08064.93;26411 B08064.115;27161 B0806\
    4.87;27270 B08064.75;30687 B08064.94;30734 B08064.78;31217 B08064.89;31274 B08064.79;28741 B08\
    064.5;28885 B08064.6;29449 B08064.7;29618 B08064.8;31563 B08064.13;31611 B08064.14;31954 B0806\
    4.15;32012 B08064.16;33708 B08064.21;33799 B08064.22;34246 B08064.23;34351 B08064.24;34494 B08\
    064.29;34566 B08064.30;34625 B08064.31;34675 B08064.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06947 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-423971) 67108864, degreeTerms% "06947 1;06\
    950 -1;18595 -1;18818 -1;19700 -1;19879 -1;22868 -1;23152 -1;23398 -1;23470 -1;26259 -1;26\
    413 -1;27164 -1;27271 -1;30687 -1;30734 -1;31217 -1;31274 -1;28742 -1;28886 -1;29450 -1;29\
    619 -1;31563 -1;31611 -1;31954 -1;32012 -1;33709 -1;33800 -1;34247 -1;34352 -1;34494 -1;34\
    566 -1;34625 -1;34675 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06950 B08064.0;18595 B08064.110;18818 B08064.114;19700 B08064.84;19879 B08064.69;22868 B08064.\
    92;23152 B08064.70;23398 B08064.85;23470 B08064.71;26259 B08064.96;26413 B08064.116;27164 B080\
    64.88;27271 B08064.118;30687 B08064.94;30734 B08064.78;31217 B08064.89;31274 B08064.79;28742 B\
    08064.9;28886 B08064.10;29450 B08064.11;29619 B08064.12;31563 B08064.13;31611 B08064.14;31954 \
    B08064.15;32012 B08064.16;33709 B08064.25;33800 B08064.26;34247 B08064.27;34352 B08064.28;3449\
    4 B08064.29;34566 B08064.30;34625 B08064.31;34675 B08064.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06947 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1066233) 67108864, degreeTerms% "06947 1;0\
    6949 -1;22015 -1;22470 -1;24392 -1;24446 -1;26255 -1;26411 -1;27161 -1;27270 -1;26259 -1;2\
    6413 -1;27164 -1;27271 -1;30687 -1;30734 -1;31217 -1;31274 -1;32447 -1;32505 -1;32991 -1;3\
    3060 -1;33708 -1;33799 -1;34246 -1;34351 -1;33709 -1;33800 -1;34247 -1;34352 -1;34494 -1;3\
    4566 -1;34625 -1;34675 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06949 B08064.0;22015 B08064.95;22470 B08064.72;24392 B08064.86;24446 B08064.117;26255 B08064.9\
    3;26411 B08064.115;27161 B08064.87;27270 B08064.75;26259 B08064.96;26413 B08064.116;27164 B080\
    64.88;27271 B08064.118;30687 B08064.94;30734 B08064.78;31217 B08064.89;31274 B08064.79;32447 B\
    08064.17;32505 B08064.18;32991 B08064.19;33060 B08064.20;33708 B08064.21;33799 B08064.22;3424\
    6 B08064.23;34351 B08064.24;33709 B08064.25;33800 B08064.26;34247 B08064.27;34352 B08064.28;34\
    494 B08064.29;34566 B08064.30;34625 B08064.31;34675 B08064.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06947 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (864879) 33554432, degreeTerms% "06947 1;06948 -\
    1;25097 -1;25282 -1;25461 -1;25560 -1;28741 -1;28885 -1;29449 -1;29618 -1;28742 -1;28886 -1;29\
    450 -1;29619 -1;31563 -1;31611 -1;31954 -1;32012 -1;32447 -1;32505 -1;32991 -1;33060 -1;33708 \
    -1;33799 -1;34246 -1;34351 -1;33709 -1;33800 -1;34247 -1;34352 -1;34494 -1;34566 -1;34625 -1;3\
    4675 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06948 B08064.0;25097 B08064.1;25282 B08064.2;25461 B08064.109;25560 B08064.4;28741 B08064.5;28\
    885 B08064.6;29449 B08064.7;29618 B08064.8;28742 B08064.9;28886 B08064.10;29450 B08064.11;2961\
    9 B08064.12;31563 B08064.13;31611 B08064.14;31954 B08064.15;32012 B08064.16;32447 B08064.17;32\
    505 B08064.18;32991 B08064.19;33060 B08064.20;33708 B08064.21;33799 B08064.22;34246 B08064.23;\
    34351 B08064.24;33709 B08064.25;33800 B08064.26;34247 B08064.27;34352 B08064.28;34494 B08064.2\
    9;34566 B08064.30;34625 B08064.31;34675 B08064.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06954 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-534423) 33554432, degreeTerms% "06954 1;06959 \
    -1;16664 -1;17442 -1;18819 -2;19880 -2;23153 -1;23471 -1;22468 -1;24446 -1;26412 -2;27271 -2;3\
    0735 -1;31275 -1;25283 -1;25561 -1;28887 -2;29620 -2;31612 -1;32013 -1;32506 -1;33061 -1;3380\
    1 -2;34353 -2;34567 -1;34676 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06959 B08064.0;16664 B08064.64;17442 B08064.65;18819 B08064.113;19880 B08064.67;18819 B08064.1\
    14;19880 B08064.69;23153 B08064.70;23471 B08064.71;22468 B08064.72;24446 B08064.73;26412 B0806\
    4.115;27271 B08064.75;26412 B08064.116;27271 B08064.77;30735 B08064.78;31275 B08064.79;25283 B\
    08064.2;25561 B08064.4;28887 B08064.6;29620 B08064.8;28887 B08064.10;29620 B08064.12;31612 B08\
    064.14;32013 B08064.16;32506 B08064.18;33061 B08064.20;33801 B08064.22;34353 B08064.24;33801 B\
    08064.26;34353 B08064.28;34567 B08064.30;34676 B08064.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08112
end
end

/- ENReplay.Batches.Degree.B0127 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows08128


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06954 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-642993) 33554432, degreeTerms% "06954 1;06958 -\
    1;17271 -1;17442 -1;19702 -2;19880 -2;23400 -1;23471 -1;24391 -1;24446 -1;27163 -2;27271 -2;31\
    218 -1;31275 -1;25470 -1;25561 -1;29451 -2;29620 -2;31955 -1;32013 -1;32992 -1;33061 -1;34248 \
    -2;34353 -2;34626 -1;34676 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06958 B08064.0;17271 B08064.108;17442 B08064.65;19702 B08064.83;19880 B08064.67;19702 B08064.8\
    4;19880 B08064.69;23400 B08064.85;23471 B08064.71;24391 B08064.86;24446 B08064.73;27163 B08064\
    .87;27271 B08064.75;27163 B08064.88;27271 B08064.77;31218 B08064.89;31275 B08064.79;25470 B080\
    64.3;25561 B08064.4;29451 B08064.7;29620 B08064.8;29451 B08064.11;29620 B08064.12;31955 B08064\
    .15;32013 B08064.16;32992 B08064.19;33061 B08064.20;34248 B08064.23;34353 B08064.24;34248 B080\
    64.27;34353 B08064.28;34626 B08064.31;34676 B08064.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06954 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2586673) 67108864, degreeTerms% "06954 1;06\
    957 -1;18596 -1;18819 -1;19702 -1;19880 -1;22869 -1;23153 -1;23400 -1;23471 -1;26258 -1;26\
    412 -1;27163 -1;27271 -1;30688 -1;30735 -1;31218 -1;31275 -1;28743 -1;28887 -1;29451 -1;29\
    620 -1;31564 -1;31612 -1;31955 -1;32013 -1;33710 -1;33801 -1;34248 -1;34353 -1;34495 -1;34\
    567 -1;34626 -1;34676 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06957 B08064.90;18596 B08064.91;18819 B08064.113;19702 B08064.83;19880 B08064.67;22869 B08064.\
    92;23153 B08064.70;23400 B08064.85;23471 B08064.71;26258 B08064.93;26412 B08064.115;27163 B080\
    64.87;27271 B08064.75;30688 B08064.94;30735 B08064.78;31218 B08064.89;31275 B08064.79;28743 B0\
    8064.5;28887 B08064.6;29451 B08064.7;29620 B08064.8;31564 B08064.13;31612 B08064.14;31955 B080\
    64.15;32013 B08064.16;33710 B08064.21;33801 B08064.22;34248 B08064.23;34353 B08064.24;34495 B0\
    8064.29;34567 B08064.30;34626 B08064.31;34676 B08064.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2586673) 67108864, degreeTerms% "06954 1;06\
    957 -1;18596 -1;18819 -1;19702 -1;19880 -1;22869 -1;23153 -1;23400 -1;23471 -1;26258 -1;26\
    412 -1;27163 -1;27271 -1;30688 -1;30735 -1;31218 -1;31275 -1;28743 -1;28887 -1;29451 -1;29\
    620 -1;31564 -1;31612 -1;31955 -1;32013 -1;33710 -1;33801 -1;34248 -1;34353 -1;34495 -1;34\
    567 -1;34626 -1;34676 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06954 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-2883) 524288, degreeTerms% "06954 1;06956 -1;22\
    013 -1;22468 -1;24391 -1;24446 -1;26258 -2;26412 -2;27163 -2;27271 -2;30688 -1;30735 -1;31218 \
    -1;31275 -1;32448 -1;32506 -1;32992 -1;33061 -1;33710 -2;33801 -2;34248 -2;34353 -2;34495 -1;3\
    4567 -1;34626 -1;34676 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06956 B08064.0;22013 B08064.95;22468 B08064.72;24391 B08064.86;24446 B08064.73;26258 B080\
      64.93;26412 B08064.115;27163 B08064.87;27271 B08064.75;26258 B08064.96;26412 B08064.116;\
      27163 B08064.88;27271 B08064.77;30688 B08064.94;30735 B08064.78;31218 B08064.89;31275 B0\
      8064.79;32448 B08064.17;32506 B08064.18;32992 B08064.19;33061 B08064.20;33710 B08064.21;\
      33801 B08064.22;34248 B08064.23;34353 B08064.24;33710 B08064.25;33801 B08064.26;34248 B0\
      8064.27;34353 B08064.28;34495 B08064.29;34567 B08064.30;34626 B08064.31;34676 B08064.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06954 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-160071) 67108864, degreeTerms% "06954 1;06955 -\
    1;25098 -1;25283 -1;25470 -1;25561 -1;28743 -2;28887 -2;29451 -2;29620 -2;31564 -1;31612 -1;31\
    955 -1;32013 -1;32448 -1;32506 -1;32992 -1;33061 -1;33710 -2;33801 -2;34248 -2;34353 -2;34495 \
    -1;34567 -1;34626 -1;34676 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06955 B08064.0;25098 B08064.1;25283 B08064.2;25470 B08064.3;25561 B08064.4;28743 B08064.5;2888\
    7 B08064.6;29451 B08064.7;29620 B08064.8;28743 B08064.9;28887 B08064.10;29451 B08064.11;29620 \
    B08064.12;31564 B08064.13;31612 B08064.14;31955 B08064.15;32013 B08064.16;32448 B08064.17;3250\
    6 B08064.18;32992 B08064.19;33061 B08064.20;33710 B08064.21;33801 B08064.22;34248 B08064.23;34\
    353 B08064.24;33710 B08064.25;33801 B08064.26;34248 B08064.27;34353 B08064.28;34495 B08064.29;\
    34567 B08064.30;34626 B08064.31;34676 B08064.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06960 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (283715) 67108864, degreeTerms% "06960 1;0696\
    5 -1;16665 -1;17443 -1;18818 -2;19881 -2;23154 -1;23472 -1;22471 -1;24447 -1;26413 -2;2727\
    3 -2;30736 -1;31276 -1;25285 -1;25563 -1;28890 -2;29623 -2;31615 -1;32016 -1;32507 -1;3306\
    2 -1;33802 -2;34354 -2;34568 -1;34677 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06965 B08064.0;16665 B08064.64;17443 B08064.65;18818 B08064.66;19881 B08064.67;18818 B080\
      64.68;19881 B08064.69;23154 B08064.70;23472 B08064.71;22471 B08064.72;24447 B08064.117;2\
      6413 B08064.74;27273 B08064.75;26413 B08064.76;27273 B08064.77;30736 B08064.78;31276 B08\
      064.79;25285 B08064.2;25563 B08064.4;28890 B08064.6;29623 B08064.8;28890 B08064.10;2962\
      3 B08064.12;31615 B08064.14;32016 B08064.16;32507 B08064.18;33062 B08064.20;33802 B08064\
      .22;34354 B08064.24;33802 B08064.26;34354 B08064.28;34568 B08064.30;34677 B08064.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06960 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1083057) 67108864, degreeTerms% "06960 1;06964 \
    -1;17275 -1;17443 -1;19703 -2;19881 -2;23401 -1;23472 -1;24395 -1;24447 -1;27166 -2;27273 -2;3\
    1221 -1;31276 -1;25472 -1;25563 -1;29454 -2;29623 -2;31958 -1;32016 -1;32993 -1;33062 -1;3424\
    9 -2;34354 -2;34627 -1;34677 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06964 B08064.0;17275 B08064.82;17443 B08064.65;19703 B08064.83;19881 B08064.67;19703 B080\
      64.84;19881 B08064.69;23401 B08064.85;23472 B08064.71;24395 B08064.86;24447 B08064.117;2\
      7166 B08064.87;27273 B08064.75;27166 B08064.88;27273 B08064.77;31221 B08064.89;31276 B08\
      064.79;25472 B08064.3;25563 B08064.4;29454 B08064.7;29623 B08064.8;29454 B08064.11;2962\
      3 B08064.12;31958 B08064.15;32016 B08064.16;32993 B08064.19;33062 B08064.20;34249 B08064\
      .23;34354 B08064.24;34249 B08064.27;34354 B08064.28;34627 B08064.31;34677 B08064.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06960 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-43859) 16777216, degreeTerms% "06960 1;0696\
    3 -1;18593 -1;18818 -1;19703 -1;19881 -1;22870 -1;23154 -1;23401 -1;23472 -1;26257 -1;2641\
    3 -1;27166 -1;27273 -1;30691 -1;30736 -1;31221 -1;31276 -1;28746 -1;28890 -1;29454 -1;2962\
    3 -1;31567 -1;31615 -1;31958 -1;32016 -1;33711 -1;33802 -1;34249 -1;34354 -1;34496 -1;3456\
    8 -1;34627 -1;34677 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06963 B08064.90;18593 B08064.91;18818 B08064.66;19703 B08064.83;19881 B08064.67;22870 B08064.9\
    2;23154 B08064.70;23401 B08064.85;23472 B08064.71;26257 B08064.93;26413 B08064.74;27166 B08064\
    .87;27273 B08064.75;30691 B08064.94;30736 B08064.78;31221 B08064.89;31276 B08064.79;28746 B080\
    64.5;28890 B08064.6;29454 B08064.7;29623 B08064.8;31567 B08064.13;31615 B08064.14;31958 B08064\
    .15;32016 B08064.16;33711 B08064.21;33802 B08064.22;34249 B08064.23;34354 B08064.24;34496 B080\
    64.29;34568 B08064.30;34627 B08064.31;34677 B08064.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-43859) 16777216, degreeTerms% "06960 1;0696\
    3 -1;18593 -1;18818 -1;19703 -1;19881 -1;22870 -1;23154 -1;23401 -1;23472 -1;26257 -1;2641\
    3 -1;27166 -1;27273 -1;30691 -1;30736 -1;31221 -1;31276 -1;28746 -1;28890 -1;29454 -1;2962\
    3 -1;31567 -1;31615 -1;31958 -1;32016 -1;33711 -1;33802 -1;34249 -1;34354 -1;34496 -1;3456\
    8 -1;34627 -1;34677 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06960 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (108341) 33554432, degreeTerms% "06960 1;0696\
    2 -1;22016 -1;22471 -1;24395 -1;24447 -1;26257 -2;26413 -2;27166 -2;27273 -2;30691 -1;3073\
    6 -1;31221 -1;31276 -1;32449 -1;32507 -1;32993 -1;33062 -1;33711 -2;33802 -2;34249 -2;3435\
    4 -2;34496 -1;34568 -1;34627 -1;34677 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06962 B08064.0;22016 B08064.95;22471 B08064.72;24395 B08064.86;24447 B08064.117;26257 B08064.9\
    3;26413 B08064.74;27166 B08064.87;27273 B08064.75;26257 B08064.96;26413 B08064.76;27166 B08064\
    .88;27273 B08064.77;30691 B08064.94;30736 B08064.78;31221 B08064.89;31276 B08064.79;32449 B080\
    64.17;32507 B08064.18;32993 B08064.19;33062 B08064.20;33711 B08064.21;33802 B08064.22;34249 B0\
    8064.23;34354 B08064.24;33711 B08064.25;33802 B08064.26;34249 B08064.27;34354 B08064.28;34496 \
    B08064.29;34568 B08064.30;34627 B08064.31;34677 B08064.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06960 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (753533) 67108864, degreeTerms% "06960 1;06961 -\
    1;25100 -1;25285 -1;25472 -1;25563 -1;28746 -2;28890 -2;29454 -2;29623 -2;31567 -1;31615 -1;31\
    958 -1;32016 -1;32449 -1;32507 -1;32993 -1;33062 -1;33711 -2;33802 -2;34249 -2;34354 -2;34496 \
    -1;34568 -1;34627 -1;34677 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06961 B08064.0;25100 B08064.1;25285 B08064.2;25472 B08064.3;25563 B08064.4;28746 B08064.5;2889\
    0 B08064.6;29454 B08064.7;29623 B08064.8;28746 B08064.9;28890 B08064.10;29454 B08064.11;29623 \
    B08064.12;31567 B08064.13;31615 B08064.14;31958 B08064.15;32016 B08064.16;32449 B08064.17;3250\
    7 B08064.18;32993 B08064.19;33062 B08064.20;33711 B08064.21;33802 B08064.22;34249 B08064.23;34\
    354 B08064.24;33711 B08064.25;33802 B08064.26;34249 B08064.27;34354 B08064.28;34496 B08064.29;\
    34568 B08064.30;34627 B08064.31;34677 B08064.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03345 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1018863) 67108864, degreeTerms% "03345 1;0\
    3349 -1;06972 -1;08161 -1;10876 -1;11640 -1;10897 -1;11685 -1;14247 -1;14423 -1;13369 -1;1\
    4556 -1;15049 -1;15293 -1;15108 -1;15364 -1;15638 -1;15742 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03349 B08064.33;06972 B08064.49;08161 B08064.34;10876 B08064.50;11640 B08064.36;10897 B08064.5\
    1;11685 B08064.38;14247 B08064.52;14423 B08064.40;13369 B08064.53;14556 B08064.99;15049 B08064\
    .54;15293 B08064.44;15108 B08064.55;15364 B08064.102;15638 B08064.56;15742 B08064.119"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03345 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-652845) 33554432, degreeTerms% "03345 1;03354 \
    -1;06860 -1;08161 -1;10730 -1;11640 -1;10797 -1;11685 -1;14107 -1;14423 -1;13237 -1;14556 -1;1\
    4884 -1;15293 -1;15019 -1;15364 -1;15569 -1;15742 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03354 B08064.33;06860 B08064.0;08161 B08064.34;10730 B08064.35;11640 B08064.36;10797 B080\
      64.37;11685 B08064.38;14107 B08064.39;14423 B08064.40;13237 B08064.41;14556 B08064.99;14\
      884 B08064.43;15293 B08064.44;15019 B08064.45;15364 B08064.102;15569 B08064.120;15742 B0\
      8064.119"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03345 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-400181) 67108864, degreeTerms% "03345 1;03348 \
    -1;08912 -1;10876 -1;10730 -1;11640 -1;13418 -1;14247 -1;14107 -1;14423 -1;13829 -1;15049 -1;1\
    4884 -1;15293 -1;15456 -1;15638 -1;15569 -1;15742 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03348 B08064.33;08912 B08064.58;10730 B08064.35;10876 B08064.50;11640 B08064.36;13418 B08064.1\
    11;14107 B08064.39;14247 B08064.52;14423 B08064.40;13829 B08064.60;14884 B08064.43;15049 B0806\
    4.54;15293 B08064.44;15456 B08064.112;15569 B08064.120;15638 B08064.56;15742 B08064.119"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03345 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-113055) 33554432, degreeTerms% "03345 1;03347 \
    -1;09052 -1;10897 -1;10797 -1;11685 -1;13418 -1;14247 -1;14107 -1;14423 -1;14041 -1;15108 -1;1\
    5019 -1;15364 -1;15456 -1;15638 -1;15569 -1;15742 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03347 B08064.33;09052 B08064.105;10797 B08064.37;10897 B08064.51;11685 B08064.38;13418 B08064.\
    111;14107 B08064.39;14247 B08064.52;14423 B08064.40;14041 B08064.63;15019 B08064.45;15108 B080\
    64.55;15364 B08064.102;15456 B08064.112;15569 B08064.120;15638 B08064.56;15742 B08064.119"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03345 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-498321) 33554432, degreeTerms% "03345 1;03346 \
    -1;12105 -1;13369 -1;13237 -1;14556 -1;13829 -1;15049 -1;14884 -1;15293 -1;14041 -1;15108 -1;1\
    5019 -1;15364 -1;15456 -1;15638 -1;15569 -1;15742 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03346 B08064.33;12105 B08064.62;13237 B08064.41;13369 B08064.53;14556 B08064.99;13829 B08064.6\
    0;14884 B08064.43;15049 B08064.54;15293 B08064.44;14041 B08064.63;15019 B08064.45;15108 B08064\
    .55;15364 B08064.102;15456 B08064.112;15569 B08064.120;15638 B08064.56;15742 B08064.119"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08128
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08144


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06966 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1100699) 67108864, degreeTerms% "06966 1;06\
    972 -1;16666 -1;17444 -1;18820 -1;19882 -1;18823 -1;19886 -1;23156 -1;23473 -1;22479 -1;24\
    448 -1;26415 -1;27274 -1;26424 -1;27281 -1;30737 -1;31281 -1;25299 -1;25575 -1;28898 -1;29\
    639 -1;28904 -1;29645 -1;31616 -1;32021 -1;32517 -1;33078 -1;33821 -1;34381 -1;33825 -1;34\
    385 -1;34586 -1;34678 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06972 B08064.0;16666 B08064.64;17444 B08064.65;18820 B08064.113;19882 B08064.67;18823 B08064.1\
    14;19886 B08064.69;23156 B08064.70;23473 B08064.71;22479 B08064.72;24448 B08064.117;26415 B080\
    64.115;27274 B08064.75;26424 B08064.116;27281 B08064.118;30737 B08064.78;31281 B08064.79;2529\
    9 B08064.2;25575 B08064.4;28898 B08064.6;29639 B08064.8;28904 B08064.10;29645 B08064.12;31616 \
    B08064.14;32021 B08064.16;32517 B08064.18;33078 B08064.20;33821 B08064.22;34381 B08064.24;3382\
    5 B08064.26;34385 B08064.28;34586 B08064.30;34678 B08064.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06966 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-250013) 16777216, degreeTerms% "06966 1;06971 -\
    1;17259 -1;17444 -1;19705 -1;19882 -1;19711 -1;19886 -1;23403 -1;23473 -1;24401 -1;24448 -1;27\
    168 -1;27274 -1;27186 -1;27281 -1;31228 -1;31281 -1;25457 -1;25575 -1;29470 -1;29639 -1;29476 \
    -1;29645 -1;31972 -1;32021 -1;33009 -1;33078 -1;34276 -1;34381 -1;34280 -1;34385 -1;34628 -1;3\
    4678 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06971 B08064.0;17259 B08064.108;17444 B08064.65;19705 B08064.83;19882 B08064.67;19711 B08064.8\
    4;19886 B08064.69;23403 B08064.85;23473 B08064.71;24401 B08064.86;24448 B08064.117;27168 B0806\
    4.87;27274 B08064.75;27186 B08064.88;27281 B08064.118;31228 B08064.89;31281 B08064.79;25457 B0\
    8064.109;25575 B08064.4;29470 B08064.7;29639 B08064.8;29476 B08064.11;29645 B08064.12;31972 B0\
    8064.15;32021 B08064.16;33009 B08064.19;33078 B08064.20;34276 B08064.23;34381 B08064.24;34280 \
    B08064.27;34385 B08064.28;34628 B08064.31;34678 B08064.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06966 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-55735) 4194304, degreeTerms% "06966 1;0697\
    0 -1;18597 -1;18820 -1;19705 -1;19882 -1;22872 -1;23156 -1;23403 -1;23473 -1;26261 -1;2641\
    5 -1;27168 -1;27274 -1;30692 -1;30737 -1;31228 -1;31281 -1;28754 -1;28898 -1;29470 -1;2963\
    9 -1;31574 -1;31616 -1;31972 -1;32021 -1;33730 -1;33821 -1;34276 -1;34381 -1;34514 -1;3458\
    6 -1;34628 -1;34678 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06970 B08064.0;18597 B08064.91;18820 B08064.113;19705 B08064.83;19882 B08064.67;22872 B08064.9\
    2;23156 B08064.70;23403 B08064.85;23473 B08064.71;26261 B08064.93;26415 B08064.115;27168 B0806\
    4.87;27274 B08064.75;30692 B08064.94;30737 B08064.78;31228 B08064.89;31281 B08064.79;28754 B08\
    064.5;28898 B08064.6;29470 B08064.7;29639 B08064.8;31574 B08064.13;31616 B08064.14;31972 B0806\
    4.15;32021 B08064.16;33730 B08064.21;33821 B08064.22;34276 B08064.23;34381 B08064.24;34514 B08\
    064.29;34586 B08064.30;34628 B08064.31;34678 B08064.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06966 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-414261) 33554432, degreeTerms% "06966 1;06969 -\
    1;18609 -1;18823 -1;19711 -1;19886 -1;22872 -1;23156 -1;23403 -1;23473 -1;26279 -1;26424 -1;27\
    186 -1;27281 -1;30692 -1;30737 -1;31228 -1;31281 -1;28760 -1;28904 -1;29476 -1;29645 -1;31574 \
    -1;31616 -1;31972 -1;32021 -1;33734 -1;33825 -1;34280 -1;34385 -1;34514 -1;34586 -1;34628 -1;3\
    4678 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06969 B08064.0;18609 B08064.110;18823 B08064.114;19711 B08064.84;19886 B08064.69;22872 B08064.\
    92;23156 B08064.70;23403 B08064.85;23473 B08064.71;26279 B08064.96;26424 B08064.116;27186 B080\
    64.88;27281 B08064.118;30692 B08064.94;30737 B08064.78;31228 B08064.89;31281 B08064.79;28760 B\
    08064.9;28904 B08064.10;29476 B08064.11;29645 B08064.12;31574 B08064.13;31616 B08064.14;31972 \
    B08064.15;32021 B08064.16;33734 B08064.25;33825 B08064.26;34280 B08064.27;34385 B08064.28;3451\
    4 B08064.29;34586 B08064.30;34628 B08064.31;34678 B08064.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06966 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-802137) 67108864, degreeTerms% "06966 1;06968 -\
    1;22024 -1;22479 -1;24401 -1;24448 -1;26261 -1;26415 -1;27168 -1;27274 -1;26279 -1;26424 -1;27\
    186 -1;27281 -1;30692 -1;30737 -1;31228 -1;31281 -1;32459 -1;32517 -1;33009 -1;33078 -1;33730 \
    -1;33821 -1;34276 -1;34381 -1;33734 -1;33825 -1;34280 -1;34385 -1;34514 -1;34586 -1;34628 -1;3\
    4678 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06968 B08064.0;22024 B08064.95;22479 B08064.72;24401 B08064.86;24448 B08064.117;26261 B08064.9\
    3;26415 B08064.115;27168 B08064.87;27274 B08064.75;26279 B08064.96;26424 B08064.116;27186 B080\
    64.88;27281 B08064.118;30692 B08064.94;30737 B08064.78;31228 B08064.89;31281 B08064.79;32459 B\
    08064.17;32517 B08064.18;33009 B08064.19;33078 B08064.20;33730 B08064.21;33821 B08064.22;3427\
    6 B08064.23;34381 B08064.24;33734 B08064.25;33825 B08064.26;34280 B08064.27;34385 B08064.28;34\
    514 B08064.29;34586 B08064.30;34628 B08064.31;34678 B08064.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06966 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-92485) 8388608, degreeTerms% "06966 1;0696\
    7 -1;25114 -1;25299 -1;25457 -1;25575 -1;28754 -1;28898 -1;29470 -1;29639 -1;28760 -1;2890\
    4 -1;29476 -1;29645 -1;31574 -1;31616 -1;31972 -1;32021 -1;32459 -1;32517 -1;33009 -1;3307\
    8 -1;33730 -1;33821 -1;34276 -1;34381 -1;33734 -1;33825 -1;34280 -1;34385 -1;34514 -1;3458\
    6 -1;34628 -1;34678 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06967 B08064.0;25114 B08064.1;25299 B08064.2;25457 B08064.109;25575 B08064.4;28754 B08064.5;28\
    898 B08064.6;29470 B08064.7;29639 B08064.8;28760 B08064.9;28904 B08064.10;29476 B08064.11;2964\
    5 B08064.12;31574 B08064.13;31616 B08064.14;31972 B08064.15;32021 B08064.16;32459 B08064.17;32\
    517 B08064.18;33009 B08064.19;33078 B08064.20;33730 B08064.21;33821 B08064.22;34276 B08064.23;\
    34381 B08064.24;33734 B08064.25;33825 B08064.26;34280 B08064.27;34385 B08064.28;34514 B08064.2\
    9;34586 B08064.30;34628 B08064.31;34678 B08064.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03363 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-225461) 67108864, degreeTerms% "03363 1;03366 -\
    1;06978 -1;08166 -1;10883 -2;11647 -2;14253 -1;14429 -1;13375 -1;14566 -1;15063 -2;15312 -2;15\
    644 -1;15747 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03366 B08064.33;06978 B08064.49;08166 B08064.34;10883 B08064.50;11647 B08064.36;10883 B08064.5\
    1;11647 B08064.38;14253 B08064.52;14429 B08064.40;13375 B08064.53;14566 B08064.99;15063 B08064\
    .54;15312 B08064.44;15063 B08064.55;15312 B08064.46;15644 B08064.56;15747 B08064.119"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03363 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-332161) 67108864, degreeTerms% "03363 1;03370 -\
    1;06866 -1;08166 -1;10742 -2;11647 -2;14113 -1;14429 -1;13243 -1;14566 -1;14910 -2;15312 -2;15\
    574 -1;15747 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03370 B08064.33;06866 B08064.0;08166 B08064.34;10742 B08064.35;11647 B08064.36;10742 B080\
      64.37;11647 B08064.38;14113 B08064.39;14429 B08064.40;13243 B08064.41;14566 B08064.99;14\
      910 B08064.43;15312 B08064.44;14910 B08064.45;15312 B08064.46;15574 B08064.120;15747 B08\
      064.119"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03363 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-142629) 67108864, degreeTerms% "03363 1;03365 -\
    1;08946 -1;10883 -1;10742 -1;11647 -1;13424 -1;14253 -1;14113 -1;14429 -1;13884 -1;15063 -1;14\
    910 -1;15312 -1;15462 -1;15644 -1;15574 -1;15747 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03365 B08064.57;08946 B08064.58;10742 B08064.35;10883 B08064.50;11647 B08064.36;13424 B08064.5\
    9;14113 B08064.39;14253 B08064.52;14429 B08064.40;13884 B08064.60;14910 B08064.43;15063 B08064\
    .54;15312 B08064.44;15462 B08064.61;15574 B08064.120;15644 B08064.56;15747 B08064.119"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-142629) 67108864, degreeTerms% "03363 1;03365 -\
    1;08946 -1;10883 -1;10742 -1;11647 -1;13424 -1;14253 -1;14113 -1;14429 -1;13884 -1;15063 -1;14\
    910 -1;15312 -1;15462 -1;15644 -1;15574 -1;15747 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03363 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1766393) 67108864, degreeTerms% "03363 1;0\
    3364 -1;12111 -1;13375 -1;13243 -1;14566 -1;13884 -2;15063 -2;14910 -2;15312 -2;15462 -1;1\
    5644 -1;15574 -1;15747 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03364 B08064.33;12111 B08064.62;13243 B08064.41;13375 B08064.53;14566 B08064.99;13884 B08064.6\
    0;14910 B08064.43;15063 B08064.54;15312 B08064.44;13884 B08064.63;14910 B08064.45;15063 B08064\
    .55;15312 B08064.46;15462 B08064.61;15574 B08064.120;15644 B08064.56;15747 B08064.119"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06973 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-620257) 67108864, degreeTerms% "06973 1;06978 \
    -1;16667 -1;17445 -1;18821 -2;19883 -2;23157 -1;23474 -1;22480 -1;24450 -1;26417 -2;27277 -2;3\
    0738 -1;31282 -1;25300 -1;25576 -1;28899 -2;29640 -2;31617 -1;32022 -1;32518 -1;33079 -1;3382\
    2 -2;34382 -2;34587 -1;34679 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06978 B08064.0;16667 B08064.64;17445 B08064.65;18821 B08064.113;19883 B08064.67;18821 B08064.1\
    14;19883 B08064.69;23157 B08064.70;23474 B08064.71;22480 B08064.72;24450 B08064.117;26417 B080\
    64.115;27277 B08064.75;26417 B08064.116;27277 B08064.77;30738 B08064.78;31282 B08064.79;25300 \
    B08064.2;25576 B08064.4;28899 B08064.6;29640 B08064.8;28899 B08064.10;29640 B08064.12;31617 B0\
    8064.14;32022 B08064.16;32518 B08064.18;33079 B08064.20;33822 B08064.22;34382 B08064.24;33822 \
    B08064.26;34382 B08064.28;34587 B08064.30;34679 B08064.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06973 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-318157) 33554432, degreeTerms% "06973 1;06977 \
    -1;17260 -1;17445 -1;19706 -2;19883 -2;23404 -1;23474 -1;24402 -1;24450 -1;27171 -2;27277 -2;3\
    1229 -1;31282 -1;25458 -1;25576 -1;29471 -2;29640 -2;31973 -1;32022 -1;33010 -1;33079 -1;3427\
    7 -2;34382 -2;34629 -1;34679 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06977 B08064.0;17260 B08064.108;17445 B08064.65;19706 B08064.83;19883 B08064.67;19706 B08064.8\
    4;19883 B08064.69;23404 B08064.85;23474 B08064.71;24402 B08064.86;24450 B08064.117;27171 B0806\
    4.87;27277 B08064.75;27171 B08064.88;27277 B08064.77;31229 B08064.89;31282 B08064.79;25458 B08\
    064.109;25576 B08064.4;29471 B08064.7;29640 B08064.8;29471 B08064.11;29640 B08064.12;31973 B08\
    064.15;32022 B08064.16;33010 B08064.19;33079 B08064.20;34277 B08064.23;34382 B08064.24;34277 B\
    08064.27;34382 B08064.28;34629 B08064.31;34679 B08064.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06973 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-15443) 67108864, degreeTerms% "06973 1;06976 -\
    1;18600 -1;18821 -1;19706 -1;19883 -1;22873 -1;23157 -1;23404 -1;23474 -1;26265 -1;26417 -1;27\
    171 -1;27277 -1;30693 -1;30738 -1;31229 -1;31282 -1;28755 -1;28899 -1;29471 -1;29640 -1;31575 \
    -1;31617 -1;31973 -1;32022 -1;33731 -1;33822 -1;34277 -1;34382 -1;34515 -1;34587 -1;34629 -1;3\
    4679 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06976 B08064.90;18600 B08064.91;18821 B08064.113;19706 B08064.83;19883 B08064.67;22873 B08064.\
    92;23157 B08064.70;23404 B08064.85;23474 B08064.71;26265 B08064.93;26417 B08064.115;27171 B080\
    64.87;27277 B08064.75;30693 B08064.94;30738 B08064.78;31229 B08064.89;31282 B08064.79;28755 B0\
    8064.5;28899 B08064.6;29471 B08064.7;29640 B08064.8;31575 B08064.13;31617 B08064.14;31973 B080\
    64.15;32022 B08064.16;33731 B08064.21;33822 B08064.22;34277 B08064.23;34382 B08064.24;34515 B0\
    8064.29;34587 B08064.30;34629 B08064.31;34679 B08064.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-15443) 67108864, degreeTerms% "06973 1;06976 -\
    1;18600 -1;18821 -1;19706 -1;19883 -1;22873 -1;23157 -1;23404 -1;23474 -1;26265 -1;26417 -1;27\
    171 -1;27277 -1;30693 -1;30738 -1;31229 -1;31282 -1;28755 -1;28899 -1;29471 -1;29640 -1;31575 \
    -1;31617 -1;31973 -1;32022 -1;33731 -1;33822 -1;34277 -1;34382 -1;34515 -1;34587 -1;34629 -1;3\
    4679 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06973 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-461045) 16777216, degreeTerms% "06973 1;06975 \
    -1;22025 -1;22480 -1;24402 -1;24450 -1;26265 -2;26417 -2;27171 -2;27277 -2;30693 -1;30738 -1;3\
    1229 -1;31282 -1;32460 -1;32518 -1;33010 -1;33079 -1;33731 -2;33822 -2;34277 -2;34382 -2;3451\
    5 -1;34587 -1;34629 -1;34679 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06975 B08064.0;22025 B08064.95;22480 B08064.72;24402 B08064.86;24450 B08064.117;26265 B08064.9\
    3;26417 B08064.115;27171 B08064.87;27277 B08064.75;26265 B08064.96;26417 B08064.116;27171 B080\
    64.88;27277 B08064.77;30693 B08064.94;30738 B08064.78;31229 B08064.89;31282 B08064.79;32460 B0\
    8064.17;32518 B08064.18;33010 B08064.19;33079 B08064.20;33731 B08064.21;33822 B08064.22;34277 \
    B08064.23;34382 B08064.24;33731 B08064.25;33822 B08064.26;34277 B08064.27;34382 B08064.28;3451\
    5 B08064.29;34587 B08064.30;34629 B08064.31;34679 B08064.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08144
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08160


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06973 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-313733) 16777216, degreeTerms% "06973 1;06974 -\
    1;25115 -1;25300 -1;25458 -1;25576 -1;28755 -2;28899 -2;29471 -2;29640 -2;31575 -1;31617 -1;31\
    973 -1;32022 -1;32460 -1;32518 -1;33010 -1;33079 -1;33731 -2;33822 -2;34277 -2;34382 -2;34515 \
    -1;34587 -1;34629 -1;34679 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06974 B08064.0;25115 B08064.1;25300 B08064.2;25458 B08064.109;25576 B08064.4;28755 B08064.5;28\
    899 B08064.6;29471 B08064.7;29640 B08064.8;28755 B08064.9;28899 B08064.10;29471 B08064.11;2964\
    0 B08064.12;31575 B08064.13;31617 B08064.14;31973 B08064.15;32022 B08064.16;32460 B08064.17;32\
    518 B08064.18;33010 B08064.19;33079 B08064.20;33731 B08064.21;33822 B08064.22;34277 B08064.23;\
    34382 B08064.24;33731 B08064.25;33822 B08064.26;34277 B08064.27;34382 B08064.28;34515 B08064.2\
    9;34587 B08064.30;34629 B08064.31;34679 B08064.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03382 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1124905) 67108864, degreeTerms% "03382 1;03386 \
    -1;06985 -1;08173 -1;10890 -1;11653 -1;10904 -1;11698 -1;14260 -1;14435 -1;13337 -1;14561 -1;1\
    5056 -1;15305 -1;15082 -1;15369 -1;15651 -1;15753 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03386 B08064.33;06985 B08064.49;08173 B08064.34;10890 B08064.50;11653 B08064.36;10904 B08064.5\
    1;11698 B08064.38;14260 B08064.52;14435 B08064.40;13337 B08064.53;14561 B08064.42;15056 B08064\
    .54;15305 B08064.44;15082 B08064.55;15369 B08064.46;15651 B08064.56;15753 B08064.119"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03382 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-251659) 33554432, degreeTerms% "03382 1;03391 -\
    1;06873 -1;08173 -1;10749 -1;11653 -1;10803 -1;11698 -1;14127 -1;14435 -1;13155 -1;14561 -1;14\
    896 -1;15305 -1;14971 -1;15369 -1;15580 -1;15753 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03391 B08064.33;06873 B08064.0;08173 B08064.34;10749 B08064.35;11653 B08064.36;10803 B080\
      64.37;11698 B08064.38;14127 B08064.39;14435 B08064.40;13155 B08064.41;14561 B08064.42;14\
      896 B08064.43;15305 B08064.44;14971 B08064.45;15369 B08064.46;15580 B08064.120;15753 B08\
      064.119"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03382 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-291263) 67108864, degreeTerms% "03382 1;03385 -\
    1;08953 -1;10890 -1;10749 -1;11653 -1;13431 -1;14260 -1;14127 -1;14435 -1;13856 -1;15056 -1;14\
    896 -1;15305 -1;15469 -1;15651 -1;15580 -1;15753 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03385 B08064.33;08953 B08064.58;10749 B08064.35;10890 B08064.50;11653 B08064.36;13431 B08064.5\
    9;14127 B08064.39;14260 B08064.52;14435 B08064.40;13856 B08064.60;14896 B08064.43;15056 B08064\
    .54;15305 B08064.44;15469 B08064.61;15580 B08064.120;15651 B08064.56;15753 B08064.119"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03382 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-593863) 16777216, degreeTerms% "03382 1;03384 -\
    1;09059 -1;10904 -1;10803 -1;11698 -1;13431 -1;14260 -1;14127 -1;14435 -1;13995 -1;15082 -1;14\
    971 -1;15369 -1;15469 -1;15651 -1;15580 -1;15753 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03384 B08064.33;09059 B08064.105;10803 B08064.37;10904 B08064.51;11698 B08064.38;13431 B08064.\
    59;14127 B08064.39;14260 B08064.52;14435 B08064.40;13995 B08064.63;14971 B08064.45;15082 B0806\
    4.55;15369 B08064.46;15469 B08064.61;15580 B08064.120;15651 B08064.56;15753 B08064.119"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03382 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1364089) 67108864, degreeTerms% "03382 1;03383 \
    -1;12046 -1;13337 -1;13155 -1;14561 -1;13856 -1;15056 -1;14896 -1;15305 -1;13995 -1;15082 -1;1\
    4971 -1;15369 -1;15469 -1;15651 -1;15580 -1;15753 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03383 B08064.33;12046 B08064.62;13155 B08064.41;13337 B08064.53;14561 B08064.42;13856 B08064.6\
    0;14896 B08064.43;15056 B08064.54;15305 B08064.44;13995 B08064.63;14971 B08064.45;15082 B08064\
    .55;15369 B08064.46;15469 B08064.61;15580 B08064.120;15651 B08064.56;15753 B08064.119"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06979 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (47685) 33554432, degreeTerms% "06979 1;0698\
    5 -1;16668 -1;17446 -1;18822 -1;19884 -1;18824 -1;19888 -1;23158 -1;23475 -1;22474 -1;2444\
    9 -1;26416 -1;27276 -1;26420 -1;27282 -1;30739 -1;31283 -1;25301 -1;25577 -1;28900 -1;2964\
    1 -1;28905 -1;29646 -1;31618 -1;32023 -1;32519 -1;33080 -1;33823 -1;34383 -1;33826 -1;3438\
    6 -1;34588 -1;34680 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06985 B08064.0;16668 B08064.64;17446 B08064.65;18822 B08064.113;19884 B08064.67;18824 B08064.1\
    14;19888 B08064.69;23158 B08064.70;23475 B08064.71;22474 B08064.72;24449 B08064.73;26416 B0806\
    4.115;27276 B08064.75;26420 B08064.116;27282 B08064.77;30739 B08064.78;31283 B08064.79;25301 B\
    08064.2;25577 B08064.4;28900 B08064.6;29641 B08064.8;28905 B08064.10;29646 B08064.12;31618 B08\
    064.14;32023 B08064.16;32519 B08064.18;33080 B08064.20;33823 B08064.22;34383 B08064.24;33826 B\
    08064.26;34386 B08064.28;34588 B08064.30;34680 B08064.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06979 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (72487) 67108864, degreeTerms% "06979 1;0698\
    4 -1;17261 -1;17446 -1;19708 -1;19884 -1;19713 -1;19888 -1;23406 -1;23475 -1;24397 -1;2444\
    9 -1;27170 -1;27276 -1;27182 -1;27282 -1;31230 -1;31283 -1;25460 -1;25577 -1;29472 -1;2964\
    1 -1;29477 -1;29646 -1;31974 -1;32023 -1;33011 -1;33080 -1;34278 -1;34383 -1;34281 -1;3438\
    6 -1;34630 -1;34680 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06984 B08064.0;17261 B08064.108;17446 B08064.65;19708 B08064.83;19884 B08064.67;19713 B08064.8\
    4;19888 B08064.69;23406 B08064.85;23475 B08064.71;24397 B08064.86;24449 B08064.73;27170 B08064\
    .87;27276 B08064.75;27182 B08064.88;27282 B08064.77;31230 B08064.89;31283 B08064.79;25460 B080\
    64.109;25577 B08064.4;29472 B08064.7;29641 B08064.8;29477 B08064.11;29646 B08064.12;31974 B080\
    64.15;32023 B08064.16;33011 B08064.19;33080 B08064.20;34278 B08064.23;34383 B08064.24;34281 B0\
    8064.27;34386 B08064.28;34630 B08064.31;34680 B08064.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06979 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-798189) 67108864, degreeTerms% "06979 1;06983 -\
    1;18601 -1;18822 -1;19708 -1;19884 -1;22874 -1;23158 -1;23406 -1;23475 -1;26264 -1;26416 -1;27\
    170 -1;27276 -1;30694 -1;30739 -1;31230 -1;31283 -1;28756 -1;28900 -1;29472 -1;29641 -1;31576 \
    -1;31618 -1;31974 -1;32023 -1;33732 -1;33823 -1;34278 -1;34383 -1;34516 -1;34588 -1;34630 -1;3\
    4680 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06983 B08064.0;18601 B08064.91;18822 B08064.113;19708 B08064.83;19884 B08064.67;22874 B08064.9\
    2;23158 B08064.70;23406 B08064.85;23475 B08064.71;26264 B08064.93;26416 B08064.115;27170 B0806\
    4.87;27276 B08064.75;30694 B08064.94;30739 B08064.78;31230 B08064.89;31283 B08064.79;28756 B08\
    064.5;28900 B08064.6;29472 B08064.7;29641 B08064.8;31576 B08064.13;31618 B08064.14;31974 B0806\
    4.15;32023 B08064.16;33732 B08064.21;33823 B08064.22;34278 B08064.23;34383 B08064.24;34516 B08\
    064.29;34588 B08064.30;34630 B08064.31;34680 B08064.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06979 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-147877) 33554432, degreeTerms% "06979 1;06982 -\
    1;18610 -1;18824 -1;19713 -1;19888 -1;22874 -1;23158 -1;23406 -1;23475 -1;26277 -1;26420 -1;27\
    182 -1;27282 -1;30694 -1;30739 -1;31230 -1;31283 -1;28761 -1;28905 -1;29477 -1;29646 -1;31576 \
    -1;31618 -1;31974 -1;32023 -1;33735 -1;33826 -1;34281 -1;34386 -1;34516 -1;34588 -1;34630 -1;3\
    4680 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06982 B08064.0;18610 B08064.110;18824 B08064.114;19713 B08064.84;19888 B08064.69;22874 B08064.\
    92;23158 B08064.70;23406 B08064.85;23475 B08064.71;26277 B08064.96;26420 B08064.116;27182 B080\
    64.88;27282 B08064.77;30694 B08064.94;30739 B08064.78;31230 B08064.89;31283 B08064.79;28761 B0\
    8064.9;28905 B08064.10;29477 B08064.11;29646 B08064.12;31576 B08064.13;31618 B08064.14;31974 B\
    08064.15;32023 B08064.16;33735 B08064.25;33826 B08064.26;34281 B08064.27;34386 B08064.28;3451\
    6 B08064.29;34588 B08064.30;34630 B08064.31;34680 B08064.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06979 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-891763) 67108864, degreeTerms% "06979 1;06\
    981 -1;22019 -1;22474 -1;24397 -1;24449 -1;26264 -1;26416 -1;27170 -1;27276 -1;26277 -1;26\
    420 -1;27182 -1;27282 -1;30694 -1;30739 -1;31230 -1;31283 -1;32461 -1;32519 -1;33011 -1;33\
    080 -1;33732 -1;33823 -1;34278 -1;34383 -1;33735 -1;33826 -1;34281 -1;34386 -1;34516 -1;34\
    588 -1;34630 -1;34680 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06981 B08064.0;22019 B08064.95;22474 B08064.72;24397 B08064.86;24449 B08064.73;26264 B080\
      64.93;26416 B08064.115;27170 B08064.87;27276 B08064.75;26277 B08064.96;26420 B08064.116;\
      27182 B08064.88;27282 B08064.77;30694 B08064.94;30739 B08064.78;31230 B08064.89;31283 B0\
      8064.79;32461 B08064.17;32519 B08064.18;33011 B08064.19;33080 B08064.20;33732 B08064.21;\
      33823 B08064.22;34278 B08064.23;34383 B08064.24;33735 B08064.25;33826 B08064.26;34281 B0\
      8064.27;34386 B08064.28;34516 B08064.29;34588 B08064.30;34630 B08064.31;34680 B08064.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06979 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1147027) 67108864, degreeTerms% "06979 1;0\
    6980 -1;25116 -1;25301 -1;25460 -1;25577 -1;28756 -1;28900 -1;29472 -1;29641 -1;28761 -1;2\
    8905 -1;29477 -1;29646 -1;31576 -1;31618 -1;31974 -1;32023 -1;32461 -1;32519 -1;33011 -1;3\
    3080 -1;33732 -1;33823 -1;34278 -1;34383 -1;33735 -1;33826 -1;34281 -1;34386 -1;34516 -1;3\
    4588 -1;34630 -1;34680 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06980 B08064.0;25116 B08064.1;25301 B08064.2;25460 B08064.109;25577 B08064.4;28756 B08064.5;28\
    900 B08064.6;29472 B08064.7;29641 B08064.8;28761 B08064.9;28905 B08064.10;29477 B08064.11;2964\
    6 B08064.12;31576 B08064.13;31618 B08064.14;31974 B08064.15;32023 B08064.16;32461 B08064.17;32\
    519 B08064.18;33011 B08064.19;33080 B08064.20;33732 B08064.21;33823 B08064.22;34278 B08064.23;\
    34383 B08064.24;33735 B08064.25;33826 B08064.26;34281 B08064.27;34386 B08064.28;34516 B08064.2\
    9;34588 B08064.30;34630 B08064.31;34680 B08064.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03453 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-540281) 33554432, degreeTerms% "03453 1;03457 \
    -1;06992 -1;08195 -1;10883 -1;11678 -1;10909 -1;11723 -1;14267 -1;14458 -1;13382 -1;14585 -1;1\
    5063 -1;15350 -1;15113 -1;15400 -1;15676 -1;15777 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03457 B08064.33;06992 B08064.49;08195 B08064.34;10883 B08064.97;11678 B08064.36;10909 B08064.5\
    1;11723 B08064.38;14267 B08064.52;14458 B08064.40;13382 B08064.53;14585 B08064.99;15063 B08064\
    .100;15350 B08064.44;15113 B08064.55;15400 B08064.102;15676 B08064.56;15777 B08064.119"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03453 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-231375) 16777216, degreeTerms% "03453 1;03462 \
    -1;06908 -1;08195 -1;10770 -1;11678 -1;10815 -1;11723 -1;14155 -1;14458 -1;13285 -1;14585 -1;1\
    4931 -1;15350 -1;15037 -1;15400 -1;15607 -1;15777 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03462 B08064.33;06908 B08064.0;08195 B08064.34;10770 B08064.35;11678 B08064.36;10815 B080\
      64.37;11723 B08064.38;14155 B08064.39;14458 B08064.40;13285 B08064.41;14585 B08064.99;14\
      931 B08064.43;15350 B08064.44;15037 B08064.45;15400 B08064.102;15607 B08064.120;15777 B0\
      8064.119"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03453 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-595993) 67108864, degreeTerms% "03453 1;03456 \
    -1;08925 -1;10883 -1;10770 -1;11678 -1;13397 -1;14267 -1;14155 -1;14458 -1;13842 -1;15063 -1;1\
    4931 -1;15350 -1;15429 -1;15676 -1;15607 -1;15777 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03456 B08064.33;08925 B08064.58;10770 B08064.35;10883 B08064.97;11678 B08064.36;13397 B08064.1\
    11;14155 B08064.39;14267 B08064.52;14458 B08064.40;13842 B08064.60;14931 B08064.43;15063 B0806\
    4.100;15350 B08064.44;15429 B08064.112;15607 B08064.120;15676 B08064.56;15777 B08064.119"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03453 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-432101) 67108864, degreeTerms% "03453 1;03455 \
    -1;08992 -1;10909 -1;10815 -1;11723 -1;13397 -1;14267 -1;14155 -1;14458 -1;13929 -1;15113 -1;1\
    5037 -1;15400 -1;15429 -1;15676 -1;15607 -1;15777 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03455 B08064.33;08992 B08064.105;10815 B08064.37;10909 B08064.51;11723 B08064.38;13397 B08064.\
    111;14155 B08064.39;14267 B08064.52;14458 B08064.40;13929 B08064.63;15037 B08064.45;15113 B080\
    64.55;15400 B08064.102;15429 B08064.112;15607 B08064.120;15676 B08064.56;15777 B08064.119"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08160
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08176


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03453 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-3085947) 67108864, degreeTerms% "03453 1;03454 \
    -1;12129 -1;13382 -1;13285 -1;14585 -1;13842 -1;15063 -1;14931 -1;15350 -1;13929 -1;15113 -1;1\
    5037 -1;15400 -1;15429 -1;15676 -1;15607 -1;15777 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03454 B08064.33;12129 B08064.62;13285 B08064.41;13382 B08064.53;14585 B08064.99;13842 B08064.6\
    0;14931 B08064.43;15063 B08064.100;15350 B08064.44;13929 B08064.63;15037 B08064.45;15113 B0806\
    4.55;15400 B08064.102;15429 B08064.112;15607 B08064.120;15676 B08064.56;15777 B08064.119"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06986 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-123387) 16777216, degreeTerms% "06986 1;06992 -\
    1;16669 -1;17447 -1;18821 -1;19885 -1;18825 -1;19889 -1;23159 -1;23476 -1;22481 -1;24451 -1;26\
    417 -1;27279 -1;26425 -1;27285 -1;30743 -1;31287 -1;25303 -1;25579 -1;28903 -1;29644 -1;28908 \
    -1;29649 -1;31622 -1;32027 -1;32520 -1;33081 -1;33824 -1;34384 -1;33827 -1;34387 -1;34589 -1;3\
    4681 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06992 B08064.0;16669 B08064.64;17447 B08064.65;18821 B08064.66;19885 B08064.67;18825 B08064.11\
    4;19889 B08064.69;23159 B08064.70;23476 B08064.71;22481 B08064.72;24451 B08064.117;26417 B0806\
    4.74;27279 B08064.75;26425 B08064.116;27285 B08064.118;30743 B08064.78;31287 B08064.79;25303 B\
    08064.2;25579 B08064.4;28903 B08064.6;29644 B08064.8;28908 B08064.10;29649 B08064.12;31622 B08\
    064.14;32027 B08064.16;32520 B08064.18;33081 B08064.20;33824 B08064.22;34384 B08064.24;33827 B\
    08064.26;34387 B08064.28;34589 B08064.30;34681 B08064.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06986 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-52791) 16777216, degreeTerms% "06986 1;0699\
    1 -1;17267 -1;17447 -1;19709 -1;19885 -1;19714 -1;19889 -1;23407 -1;23476 -1;24405 -1;2445\
    1 -1;27173 -1;27279 -1;27188 -1;27285 -1;31234 -1;31287 -1;25466 -1;25579 -1;29475 -1;2964\
    4 -1;29480 -1;29649 -1;31978 -1;32027 -1;33012 -1;33081 -1;34279 -1;34384 -1;34282 -1;3438\
    7 -1;34631 -1;34681 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06991 B08064.0;17267 B08064.108;17447 B08064.65;19709 B08064.83;19885 B08064.67;19714 B08064.8\
    4;19889 B08064.69;23407 B08064.85;23476 B08064.71;24405 B08064.86;24451 B08064.117;27173 B0806\
    4.87;27279 B08064.75;27188 B08064.88;27285 B08064.118;31234 B08064.89;31287 B08064.79;25466 B0\
    8064.109;25579 B08064.4;29475 B08064.7;29644 B08064.8;29480 B08064.11;29649 B08064.12;31978 B0\
    8064.15;32027 B08064.16;33012 B08064.19;33081 B08064.20;34279 B08064.23;34384 B08064.24;34282 \
    B08064.27;34387 B08064.28;34631 B08064.31;34681 B08064.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06986 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-179333) 33554432, degreeTerms% "06986 1;06990 -\
    1;18598 -1;18821 -1;19709 -1;19885 -1;22875 -1;23159 -1;23407 -1;23476 -1;26263 -1;26417 -1;27\
    173 -1;27279 -1;30698 -1;30743 -1;31234 -1;31287 -1;28759 -1;28903 -1;29475 -1;29644 -1;31580 \
    -1;31622 -1;31978 -1;32027 -1;33733 -1;33824 -1;34279 -1;34384 -1;34517 -1;34589 -1;34631 -1;3\
    4681 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06990 B08064.0;18598 B08064.91;18821 B08064.66;19709 B08064.83;19885 B08064.67;22875 B080\
      64.92;23159 B08064.70;23407 B08064.85;23476 B08064.71;26263 B08064.93;26417 B08064.74;27\
      173 B08064.87;27279 B08064.75;30698 B08064.94;30743 B08064.78;31234 B08064.89;31287 B080\
      64.79;28759 B08064.5;28903 B08064.6;29475 B08064.7;29644 B08064.8;31580 B08064.13;31622 \
      B08064.14;31978 B08064.15;32027 B08064.16;33733 B08064.21;33824 B08064.22;34279 B08064.2\
      3;34384 B08064.24;34517 B08064.29;34589 B08064.30;34631 B08064.31;34681 B08064.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06986 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-391895) 67108864, degreeTerms% "06986 1;06989 -\
    1;18604 -1;18825 -1;19714 -1;19889 -1;22875 -1;23159 -1;23407 -1;23476 -1;26274 -1;26425 -1;27\
    188 -1;27285 -1;30698 -1;30743 -1;31234 -1;31287 -1;28764 -1;28908 -1;29480 -1;29649 -1;31580 \
    -1;31622 -1;31978 -1;32027 -1;33736 -1;33827 -1;34282 -1;34387 -1;34517 -1;34589 -1;34631 -1;3\
    4681 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06989 B08064.0;18604 B08064.110;18825 B08064.114;19714 B08064.84;19889 B08064.69;22875 B08064.\
    92;23159 B08064.70;23407 B08064.85;23476 B08064.71;26274 B08064.96;26425 B08064.116;27188 B080\
    64.88;27285 B08064.118;30698 B08064.94;30743 B08064.78;31234 B08064.89;31287 B08064.79;28764 B\
    08064.9;28908 B08064.10;29480 B08064.11;29649 B08064.12;31580 B08064.13;31622 B08064.14;31978 \
    B08064.15;32027 B08064.16;33736 B08064.25;33827 B08064.26;34282 B08064.27;34387 B08064.28;3451\
    7 B08064.29;34589 B08064.30;34631 B08064.31;34681 B08064.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06986 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-463957) 67108864, degreeTerms% "06986 1;06988 -\
    1;22026 -1;22481 -1;24405 -1;24451 -1;26263 -1;26417 -1;27173 -1;27279 -1;26274 -1;26425 -1;27\
    188 -1;27285 -1;30698 -1;30743 -1;31234 -1;31287 -1;32462 -1;32520 -1;33012 -1;33081 -1;33733 \
    -1;33824 -1;34279 -1;34384 -1;33736 -1;33827 -1;34282 -1;34387 -1;34517 -1;34589 -1;34631 -1;3\
    4681 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06988 B08064.0;22026 B08064.95;22481 B08064.72;24405 B08064.86;24451 B08064.117;26263 B08064.9\
    3;26417 B08064.74;27173 B08064.87;27279 B08064.75;26274 B08064.96;26425 B08064.116;27188 B0806\
    4.88;27285 B08064.118;30698 B08064.94;30743 B08064.78;31234 B08064.89;31287 B08064.79;32462 B0\
    8064.17;32520 B08064.18;33012 B08064.19;33081 B08064.20;33733 B08064.21;33824 B08064.22;34279 \
    B08064.23;34384 B08064.24;33736 B08064.25;33827 B08064.26;34282 B08064.27;34387 B08064.28;3451\
    7 B08064.29;34589 B08064.30;34631 B08064.31;34681 B08064.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06986 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-873149) 33554432, degreeTerms% "06986 1;06987 -\
    1;25118 -1;25303 -1;25466 -1;25579 -1;28759 -1;28903 -1;29475 -1;29644 -1;28764 -1;28908 -1;29\
    480 -1;29649 -1;31580 -1;31622 -1;31978 -1;32027 -1;32462 -1;32520 -1;33012 -1;33081 -1;33733 \
    -1;33824 -1;34279 -1;34384 -1;33736 -1;33827 -1;34282 -1;34387 -1;34517 -1;34589 -1;34631 -1;3\
    4681 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06987 B08064.0;25118 B08064.1;25303 B08064.2;25466 B08064.109;25579 B08064.4;28759 B08064.5;28\
    903 B08064.6;29475 B08064.7;29644 B08064.8;28764 B08064.9;28908 B08064.10;29480 B08064.11;2964\
    9 B08064.12;31580 B08064.13;31622 B08064.14;31978 B08064.15;32027 B08064.16;32462 B08064.17;32\
    520 B08064.18;33012 B08064.19;33081 B08064.20;33733 B08064.21;33824 B08064.22;34279 B08064.23;\
    34384 B08064.24;33736 B08064.25;33827 B08064.26;34282 B08064.27;34387 B08064.28;34517 B08064.2\
    9;34589 B08064.30;34631 B08064.31;34681 B08064.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03471 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1162391) 67108864, degreeTerms% "03471 1;03474 \
    -1;06998 -1;08201 -1;10923 -2;11736 -2;14287 -1;14469 -1;13324 -1;14556 -1;15075 -2;15364 -2;1\
    5682 -1;15782 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03474 B08064.33;06998 B08064.49;08201 B08064.34;10923 B08064.50;11736 B08064.36;10923 B08064.5\
    1;11736 B08064.38;14287 B08064.52;14469 B08064.40;13324 B08064.53;14556 B08064.42;15075 B08064\
    .54;15364 B08064.44;15075 B08064.55;15364 B08064.46;15682 B08064.56;15782 B08064.119"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03471 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1002497) 67108864, degreeTerms% "03471 1;03478 \
    -1;06914 -1;08201 -1;10829 -2;11736 -2;14213 -1;14469 -1;13142 -1;14556 -1;14959 -2;15364 -2;1\
    5612 -1;15782 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03478 B08064.33;06914 B08064.0;08201 B08064.34;10829 B08064.35;11736 B08064.36;10829 B080\
      64.37;11736 B08064.38;14213 B08064.39;14469 B08064.40;13142 B08064.41;14556 B08064.42;14\
      959 B08064.43;15364 B08064.44;14959 B08064.45;15364 B08064.46;15612 B08064.120;15782 B08\
      064.119"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03471 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-54739) 8388608, degreeTerms% "03471 1;03473 -1;\
    09079 -1;10923 -1;10829 -1;11736 -1;13447 -1;14287 -1;14213 -1;14469 -1;13968 -1;15075 -1;1495\
    9 -1;15364 -1;15489 -1;15682 -1;15612 -1;15782 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03473 B08064.57;09079 B08064.58;10829 B08064.35;10923 B08064.50;11736 B08064.36;13447 B08064.5\
    9;14213 B08064.39;14287 B08064.52;14469 B08064.40;13968 B08064.60;14959 B08064.43;15075 B08064\
    .54;15364 B08064.44;15489 B08064.61;15612 B08064.120;15682 B08064.56;15782 B08064.119"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-54739) 8388608, degreeTerms% "03471 1;0347\
    3 -1;09079 -1;10923 -1;10829 -1;11736 -1;13447 -1;14287 -1;14213 -1;14469 -1;13968 -1;1507\
    5 -1;14959 -1;15364 -1;15489 -1;15682 -1;15612 -1;15782 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03471 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-263165) 33554432, degreeTerms% "03471 1;03472 \
    -1;12022 -1;13324 -1;13142 -1;14556 -1;13968 -2;15075 -2;14959 -2;15364 -2;15489 -1;15682 -1;1\
    5612 -1;15782 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03472 B08064.33;12022 B08064.62;13142 B08064.41;13324 B08064.53;14556 B08064.42;13968 B08064.6\
    0;14959 B08064.43;15075 B08064.54;15364 B08064.44;13968 B08064.63;14959 B08064.45;15075 B08064\
    .55;15364 B08064.46;15489 B08064.61;15612 B08064.120;15682 B08064.56;15782 B08064.119"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06993 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-652793) 67108864, degreeTerms% "06993 1;06998 \
    -1;16670 -1;17448 -1;18827 -2;19891 -2;23162 -1;23478 -1;22472 -1;24448 -1;26419 -2;27281 -2;3\
    0744 -1;31288 -1;25304 -1;25580 -1;28909 -2;29650 -2;31623 -1;32028 -1;32521 -1;33082 -1;3382\
    8 -2;34388 -2;34590 -1;34682 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06998 B08064.0;16670 B08064.64;17448 B08064.65;18827 B08064.113;19891 B08064.67;18827 B08064.1\
    14;19891 B08064.69;23162 B08064.70;23478 B08064.71;22472 B08064.72;24448 B08064.73;26419 B0806\
    4.115;27281 B08064.75;26419 B08064.116;27281 B08064.77;30744 B08064.78;31288 B08064.79;25304 B\
    08064.2;25580 B08064.4;28909 B08064.6;29650 B08064.8;28909 B08064.10;29650 B08064.12;31623 B08\
    064.14;32028 B08064.16;32521 B08064.18;33082 B08064.20;33828 B08064.22;34388 B08064.24;33828 B\
    08064.26;34388 B08064.28;34590 B08064.30;34682 B08064.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06993 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-322135) 33554432, degreeTerms% "06993 1;06997 \
    -1;17268 -1;17448 -1;19720 -2;19891 -2;23414 -1;23478 -1;24396 -1;24448 -1;27181 -2;27281 -2;3\
    1235 -1;31288 -1;25473 -1;25580 -1;29481 -2;29650 -2;31979 -1;32028 -1;33013 -1;33082 -1;3428\
    3 -2;34388 -2;34632 -1;34682 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06997 B08064.0;17268 B08064.108;17448 B08064.65;19720 B08064.83;19891 B08064.67;19720 B08064.8\
    4;19891 B08064.69;23414 B08064.85;23478 B08064.71;24396 B08064.86;24448 B08064.73;27181 B08064\
    .87;27281 B08064.75;27181 B08064.88;27281 B08064.77;31235 B08064.89;31288 B08064.79;25473 B080\
    64.109;25580 B08064.4;29481 B08064.7;29650 B08064.8;29481 B08064.11;29650 B08064.12;31979 B080\
    64.15;32028 B08064.16;33013 B08064.19;33082 B08064.20;34283 B08064.23;34388 B08064.24;34283 B0\
    8064.27;34388 B08064.28;34632 B08064.31;34682 B08064.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06993 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-194223) 67108864, degreeTerms% "06993 1;06\
    996 -1;18611 -1;18827 -1;19720 -1;19891 -1;22878 -1;23162 -1;23414 -1;23478 -1;26276 -1;26\
    419 -1;27181 -1;27281 -1;30699 -1;30744 -1;31235 -1;31288 -1;28765 -1;28909 -1;29481 -1;29\
    650 -1;31581 -1;31623 -1;31979 -1;32028 -1;33737 -1;33828 -1;34283 -1;34388 -1;34518 -1;34\
    590 -1;34632 -1;34682 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06996 B08064.90;18611 B08064.91;18827 B08064.113;19720 B08064.83;19891 B08064.67;22878 B08064.\
    92;23162 B08064.70;23414 B08064.85;23478 B08064.71;26276 B08064.93;26419 B08064.115;27181 B080\
    64.87;27281 B08064.75;30699 B08064.94;30744 B08064.78;31235 B08064.89;31288 B08064.79;28765 B0\
    8064.5;28909 B08064.6;29481 B08064.7;29650 B08064.8;31581 B08064.13;31623 B08064.14;31979 B080\
    64.15;32028 B08064.16;33737 B08064.21;33828 B08064.22;34283 B08064.23;34388 B08064.24;34518 B0\
    8064.29;34590 B08064.30;34632 B08064.31;34682 B08064.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-194223) 67108864, degreeTerms% "06993 1;06\
    996 -1;18611 -1;18827 -1;19720 -1;19891 -1;22878 -1;23162 -1;23414 -1;23478 -1;26276 -1;26\
    419 -1;27181 -1;27281 -1;30699 -1;30744 -1;31235 -1;31288 -1;28765 -1;28909 -1;29481 -1;29\
    650 -1;31581 -1;31623 -1;31979 -1;32028 -1;33737 -1;33828 -1;34283 -1;34388 -1;34518 -1;34\
    590 -1;34632 -1;34682 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows08176
end
end
end
