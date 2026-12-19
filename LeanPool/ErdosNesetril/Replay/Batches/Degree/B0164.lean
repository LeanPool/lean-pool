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


public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskMoves.Rows10368
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size6Mask00956
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P027
public import LeanPool.ErdosNesetril.Replay.Keys.P028
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P065

public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009


public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P056

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section

/- ENReplay.Batches.Degree.B0164 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows10496


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02883 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-154033) 4194304, degreeTerms% "02883 1;0288\
    6 -1;08833 -1;13558 -1;10092 -1;14617 -1;12622 -1;14822 -1;13171 -1;15011 -1;10433 -1;1469\
    7 -1;11289 -1;14928 -1;13643 -1;15184 -1;14084 -1;15346 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02886 B10368.109;08833 B10368.110;10092 B10368.210;10433 B10368.112;11289 B10368.113;12622 B10\
    368.114;13171 B10368.115;13643 B10368.217;14084 B10368.117;13558 B10368.214;14617 B10368.211;1\
    4697 B10368.222;14928 B10368.121;14822 B10368.122;15011 B10368.212;15184 B10368.124;15346 B103\
    68.125"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08733 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-443239) 67108864, degreeTerms% "08733 1;08739 -\
    1;17797 -1;19564 -1;19622 -1;20965 -1;22758 -1;26788 -1;26857 -1;30789 -1;22972 -1;27026 -1;27\
    080 -1;31045 -1;30523 -1;36828 -1;36880 -1;37941 -1;32104 -1;32301 -1;32691 -1;33267 -1;38166 \
    -1;38207 -1;38741 -1;38782 -1;38314 -1;38856 -1;38937 -1;39098 -1;39242 -1;39411 -1;39580 -1;3\
    9776 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08739 B10368.141;17797 B10368.142;19564 B10368.143;19622 B10368.144;20965 B10368.145;22758 B10\
    368.146;26788 B10368.147;26857 B10368.148;30789 B10368.149;22972 B10368.150;27026 B10368.207;2\
    7080 B10368.152;31045 B10368.153;30523 B10368.154;36828 B10368.155;36880 B10368.156;37941 B103\
    68.157;32104 B10368.158;32301 B10368.159;32691 B10368.160;33267 B10368.161;38166 B10368.162;38\
    207 B10368.163;38741 B10368.164;38782 B10368.165;38314 B10368.166;38856 B10368.167;38937 B1036\
    8.168;39098 B10368.169;39242 B10368.170;39411 B10368.171;39580 B10368.172;39776 B10368.173"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08733 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-228019) 67108864, degreeTerms% "08733 1;08738 -\
    1;18175 -1;19564 -1;20083 -1;20965 -1;24806 -1;26788 -1;28217 -1;30789 -1;26556 -1;27026 -1;30\
    904 -1;31045 -1;34867 -1;36828 -1;37885 -1;37941 -1;27661 -1;32301 -1;29790 -1;33267 -1;35008 \
    -1;38207 -1;37167 -1;38782 -1;38813 -1;38856 -1;39007 -1;39098 -1;39320 -1;39411 -1;39671 -1;3\
    9776 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08738 B10368.141;18175 B10368.174;19564 B10368.143;20083 B10368.175;20965 B10368.145;24806 B10\
    368.176;26788 B10368.147;28217 B10368.177;30789 B10368.149;26556 B10368.178;27026 B10368.207;3\
    0904 B10368.179;31045 B10368.153;34867 B10368.180;36828 B10368.155;37885 B10368.181;37941 B103\
    68.157;27661 B10368.182;32301 B10368.159;29790 B10368.183;33267 B10368.161;35008 B10368.184;38\
    207 B10368.163;37167 B10368.185;38782 B10368.165;38813 B10368.186;38856 B10368.167;39007 B1036\
    8.187;39098 B10368.169;39320 B10368.188;39411 B10368.171;39671 B10368.189;39776 B10368.173"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08733 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-672959) 67108864, degreeTerms% "08733 1;08737 -\
    1;18549 -1;19622 -1;20083 -1;20965 -1;26435 -1;26857 -1;28217 -1;30789 -1;26736 -1;27080 -1;30\
    904 -1;31045 -1;36786 -1;36880 -1;37885 -1;37941 -1;28522 -1;32691 -1;29790 -1;33267 -1;37077 \
    -1;38741 -1;37167 -1;38782 -1;38894 -1;38937 -1;39007 -1;39098 -1;39489 -1;39580 -1;39671 -1;3\
    9776 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08737 B10368.141;18549 B10368.190;19622 B10368.144;20083 B10368.175;20965 B10368.145;26435 B10\
    368.224;26857 B10368.148;28217 B10368.177;30789 B10368.149;26736 B10368.192;27080 B10368.152;3\
    0904 B10368.179;31045 B10368.153;36786 B10368.225;36880 B10368.156;37885 B10368.181;37941 B103\
    68.157;28522 B10368.194;32691 B10368.160;29790 B10368.183;33267 B10368.161;37077 B10368.195;38\
    741 B10368.164;37167 B10368.185;38782 B10368.165;38894 B10368.196;38937 B10368.168;39007 B1036\
    8.187;39098 B10368.169;39489 B10368.197;39580 B10368.172;39671 B10368.189;39776 B10368.173"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08733 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-469507) 67108864, degreeTerms% "08733 1;08736 -\
    1;21859 -1;22758 -1;24806 -1;26788 -1;26435 -1;26857 -1;28217 -1;30789 -1;28136 -1;30523 -1;34\
    867 -1;36828 -1;36786 -1;36880 -1;37885 -1;37941 -1;32212 -1;38166 -1;35008 -1;38207 -1;37077 \
    -1;38741 -1;37167 -1;38782 -1;39164 -1;39242 -1;39320 -1;39411 -1;39489 -1;39580 -1;39671 -1;3\
    9776 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08736 B10368.141;21859 B10368.198;22758 B10368.146;24806 B10368.176;26788 B10368.147;26435 B10\
    368.224;26857 B10368.148;28217 B10368.177;30789 B10368.149;28136 B10368.199;30523 B10368.154;3\
    4867 B10368.180;36828 B10368.155;36786 B10368.225;36880 B10368.156;37885 B10368.181;37941 B103\
    68.157;32212 B10368.200;38166 B10368.162;35008 B10368.184;38207 B10368.163;37077 B10368.195;38\
    741 B10368.164;37167 B10368.185;38782 B10368.165;39164 B10368.201;39242 B10368.170;39320 B1036\
    8.188;39411 B10368.171;39489 B10368.197;39580 B10368.172;39671 B10368.189;39776 B10368.173"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08733 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-444929) 67108864, degreeTerms% "08733 1;08735 -\
    1;22536 -1;22972 -1;26556 -1;27026 -1;26736 -1;27080 -1;30904 -1;31045 -1;28136 -1;30523 -1;34\
    867 -1;36828 -1;36786 -1;36880 -1;37885 -1;37941 -1;38271 -1;38314 -1;38813 -1;38856 -1;38894 \
    -1;38937 -1;39007 -1;39098 -1;39164 -1;39242 -1;39320 -1;39411 -1;39489 -1;39580 -1;39671 -1;3\
    9776 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08735 B10368.141;22536 B10368.202;22972 B10368.150;26556 B10368.178;27026 B10368.207;26736 B10\
    368.192;27080 B10368.152;30904 B10368.179;31045 B10368.153;28136 B10368.199;30523 B10368.154;3\
    4867 B10368.180;36828 B10368.155;36786 B10368.225;36880 B10368.156;37885 B10368.181;37941 B103\
    68.157;38271 B10368.203;38314 B10368.166;38813 B10368.186;38856 B10368.167;38894 B10368.196;38\
    937 B10368.168;39007 B10368.187;39098 B10368.169;39164 B10368.201;39242 B10368.170;39320 B1036\
    8.188;39411 B10368.171;39489 B10368.197;39580 B10368.172;39671 B10368.189;39776 B10368.173"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08733 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-877679) 67108864, degreeTerms% "08733 1;08734 -\
    1;26526 -1;32104 -1;27661 -1;32301 -1;28522 -1;32691 -1;29790 -1;33267 -1;32212 -1;38166 -1;35\
    008 -1;38207 -1;37077 -1;38741 -1;37167 -1;38782 -1;38271 -1;38314 -1;38813 -1;38856 -1;38894 \
    -1;38937 -1;39007 -1;39098 -1;39164 -1;39242 -1;39320 -1;39411 -1;39489 -1;39580 -1;39671 -1;3\
    9776 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08734 B10368.141;26526 B10368.204;32104 B10368.158;27661 B10368.182;32301 B10368.159;28522 B10\
    368.194;32691 B10368.160;29790 B10368.183;33267 B10368.161;32212 B10368.200;38166 B10368.162;3\
    5008 B10368.184;38207 B10368.163;37077 B10368.195;38741 B10368.164;37167 B10368.185;38782 B103\
    68.165;38271 B10368.203;38314 B10368.166;38813 B10368.186;38856 B10368.167;38894 B10368.196;38\
    937 B10368.168;39007 B10368.187;39098 B10368.169;39164 B10368.201;39242 B10368.170;39320 B1036\
    8.188;39411 B10368.171;39489 B10368.197;39580 B10368.172;39671 B10368.189;39776 B10368.173"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02980 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-184115) 4194304, degreeTerms% "02980 1;0298\
    1 -1;08746 -1;10155 -1;10695 -1;11418 -1;12637 -1;13309 -1;13790 -1;14236 -1;13489 -1;1462\
    4 -1;14854 -1;15042 -1;14753 -1;14989 -1;15227 -1;15389 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02981 B10368.109;08746 B10368.140;10155 B10368.130;12637 B10368.220;13309 B10368.131;10695 B10\
    368.139;11418 B10368.132;13790 B10368.137;14236 B10368.133;13489 B10368.118;14624 B10368.218;1\
    4753 B10368.120;14989 B10368.121;14854 B10368.122;15042 B10368.212;15227 B10368.124;15389 B103\
    68.125"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02980 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-219189) 67108864, degreeTerms% "02980 1;02995 -\
    1;05768 -1;10155 -1;08018 -1;11418 -1;07970 -1;13309 -1;10852 -1;14236 -1;10107 -1;14624 -1;13\
    261 -1;15042 -1;11328 -1;14989 -1;14191 -1;15389 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02995 B10368.109;05768 B10368.126;07970 B10368.127;08018 B10368.128;10852 B10368.129;10107 B10\
    368.111;11328 B10368.113;13261 B10368.115;14191 B10368.117;10155 B10368.130;13309 B10368.131;1\
    1418 B10368.132;14236 B10368.133;14624 B10368.218;14989 B10368.121;15042 B10368.212;15389 B103\
    68.125"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02980 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-4085705) 67108864, degreeTerms% "02980 1;02986 \
    -1;06644 -1;10695 -1;08018 -1;11418 -1;10265 -1;13790 -1;10852 -1;14236 -1;12690 -1;14854 -1;1\
    3261 -1;15042 -1;13742 -1;15227 -1;14191 -1;15389 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02986 B10368.109;06644 B10368.138;08018 B10368.128;10265 B10368.135;10852 B10368.129;12690 B10\
    368.114;13261 B10368.115;13742 B10368.116;14191 B10368.117;10695 B10368.139;11418 B10368.132;1\
    3790 B10368.137;14236 B10368.133;14854 B10368.122;15042 B10368.212;15227 B10368.124;15389 B103\
    68.125"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02980 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-4933189) 67108864, degreeTerms% "02980 1;0\
    2990 -1;06531 -1;12637 -1;07970 -1;13309 -1;10265 -1;13790 -1;10852 -1;14236 -1;10587 -1;1\
    4753 -1;11328 -1;14989 -1;13742 -1;15227 -1;14191 -1;15389 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02990 B10368.109;06531 B10368.134;07970 B10368.127;10265 B10368.135;10852 B10368.129;10587 B10\
    368.112;11328 B10368.113;13742 B10368.116;14191 B10368.117;12637 B10368.220;13309 B10368.131;1\
    3790 B10368.137;14236 B10368.133;14753 B10368.120;14989 B10368.121;15227 B10368.124;15389 B103\
    68.125"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02980 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1821197) 67108864, degreeTerms% "02980 1;0\
    2983 -1;08707 -1;13489 -1;10107 -1;14624 -1;12690 -1;14854 -1;13261 -1;15042 -1;10587 -1;1\
    4753 -1;11328 -1;14989 -1;13742 -1;15227 -1;14191 -1;15389 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02983 B10368.109;08707 B10368.110;10107 B10368.111;10587 B10368.112;11328 B10368.113;12690 B10\
    368.114;13261 B10368.115;13742 B10368.116;14191 B10368.117;13489 B10368.118;14624 B10368.218;1\
    4753 B10368.120;14989 B10368.121;14854 B10368.122;15042 B10368.212;15227 B10368.124;15389 B103\
    68.125"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08740 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-275401) 33554432, degreeTerms% "08740 1;08\
    746 -1;17798 -1;19565 -1;19623 -1;20967 -1;22762 -1;26790 -1;26858 -1;30791 -1;22968 -1;27\
    024 -1;27079 -1;31044 -1;30526 -1;36829 -1;36881 -1;37942 -1;32110 -1;32308 -1;32696 -1;33\
    275 -1;38167 -1;38213 -1;38742 -1;38788 -1;38313 -1;38855 -1;38936 -1;39099 -1;39243 -1;39\
    412 -1;39581 -1;39777 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08746 B10368.141;17798 B10368.142;19565 B10368.143;19623 B10368.144;20967 B10368.145;22762 B10\
    368.146;26790 B10368.147;26858 B10368.148;30791 B10368.149;22968 B10368.150;27024 B10368.207;2\
    7079 B10368.152;31044 B10368.153;30526 B10368.154;36829 B10368.155;36881 B10368.156;37942 B103\
    68.157;32110 B10368.158;32308 B10368.159;32696 B10368.160;33275 B10368.161;38167 B10368.208;38\
    213 B10368.163;38742 B10368.209;38788 B10368.165;38313 B10368.166;38855 B10368.167;38936 B1036\
    8.168;39099 B10368.169;39243 B10368.170;39412 B10368.171;39581 B10368.172;39777 B10368.173"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08740 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-4428793) 67108864, degreeTerms% "08740 1;0\
    8745 -1;18181 -1;19565 -1;20090 -1;20967 -1;24830 -1;26790 -1;28232 -1;30791 -1;26554 -1;2\
    7024 -1;30903 -1;31044 -1;34874 -1;36829 -1;37886 -1;37942 -1;27674 -1;32308 -1;29797 -1;3\
    3275 -1;35021 -1;38213 -1;37175 -1;38788 -1;38812 -1;38855 -1;39008 -1;39099 -1;39321 -1;3\
    9412 -1;39672 -1;39777 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08745 B10368.141;18181 B10368.174;19565 B10368.143;20090 B10368.175;20967 B10368.145;24830 B10\
    368.176;26790 B10368.147;28232 B10368.177;30791 B10368.149;26554 B10368.178;27024 B10368.207;3\
    0903 B10368.179;31044 B10368.153;34874 B10368.180;36829 B10368.155;37886 B10368.181;37942 B103\
    68.157;27674 B10368.182;32308 B10368.159;29797 B10368.183;33275 B10368.161;35021 B10368.184;38\
    213 B10368.163;37175 B10368.185;38788 B10368.165;38812 B10368.186;38855 B10368.167;39008 B1036\
    8.187;39099 B10368.169;39321 B10368.188;39412 B10368.171;39672 B10368.189;39777 B10368.173"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08740 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-389653) 16777216, degreeTerms% "08740 1;08\
    744 -1;18550 -1;19623 -1;20090 -1;20967 -1;26437 -1;26858 -1;28232 -1;30791 -1;26734 -1;27\
    079 -1;30903 -1;31044 -1;36788 -1;36881 -1;37886 -1;37942 -1;28526 -1;32696 -1;29797 -1;33\
    275 -1;37083 -1;38742 -1;37175 -1;38788 -1;38893 -1;38936 -1;39008 -1;39099 -1;39490 -1;39\
    581 -1;39672 -1;39777 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08744 B10368.141;18550 B10368.190;19623 B10368.144;20090 B10368.175;20967 B10368.145;26437 B10\
    368.224;26858 B10368.148;28232 B10368.177;30791 B10368.149;26734 B10368.192;27079 B10368.152;3\
    0903 B10368.179;31044 B10368.153;36788 B10368.225;36881 B10368.156;37886 B10368.181;37942 B103\
    68.157;28526 B10368.194;32696 B10368.160;29797 B10368.183;33275 B10368.161;37083 B10368.195;38\
    742 B10368.209;37175 B10368.185;38788 B10368.165;38893 B10368.196;38936 B10368.168;39008 B1036\
    8.187;39099 B10368.169;39490 B10368.197;39581 B10368.172;39672 B10368.189;39777 B10368.173"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08740 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-3146535) 67108864, degreeTerms% "08740 1;0\
    8743 -1;21865 -1;22762 -1;24830 -1;26790 -1;26437 -1;26858 -1;28232 -1;30791 -1;28139 -1;3\
    0526 -1;34874 -1;36829 -1;36788 -1;36881 -1;37886 -1;37942 -1;32234 -1;38167 -1;35021 -1;3\
    8213 -1;37083 -1;38742 -1;37175 -1;38788 -1;39165 -1;39243 -1;39321 -1;39412 -1;39490 -1;3\
    9581 -1;39672 -1;39777 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08743 B10368.141;21865 B10368.198;22762 B10368.146;24830 B10368.176;26790 B10368.147;26437 B10\
    368.224;26858 B10368.148;28232 B10368.177;30791 B10368.149;28139 B10368.199;30526 B10368.154;3\
    4874 B10368.180;36829 B10368.155;36788 B10368.225;36881 B10368.156;37886 B10368.181;37942 B103\
    68.157;32234 B10368.200;38167 B10368.208;35021 B10368.184;38213 B10368.163;37083 B10368.195;38\
    742 B10368.209;37175 B10368.185;38788 B10368.165;39165 B10368.201;39243 B10368.170;39321 B1036\
    8.188;39412 B10368.171;39490 B10368.197;39581 B10368.172;39672 B10368.189;39777 B10368.173"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10496
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10512


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08740 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-291487) 33554432, degreeTerms% "08740 1;08742 -\
    1;22526 -1;22968 -1;26554 -1;27024 -1;26734 -1;27079 -1;30903 -1;31044 -1;28139 -1;30526 -1;34\
    874 -1;36829 -1;36788 -1;36881 -1;37886 -1;37942 -1;38264 -1;38313 -1;38812 -1;38855 -1;38893 \
    -1;38936 -1;39008 -1;39099 -1;39165 -1;39243 -1;39321 -1;39412 -1;39490 -1;39581 -1;39672 -1;3\
    9777 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08742 B10368.141;22526 B10368.230;22968 B10368.150;26554 B10368.178;27024 B10368.207;26734 B10\
    368.192;27079 B10368.152;30903 B10368.179;31044 B10368.153;28139 B10368.199;30526 B10368.154;3\
    4874 B10368.180;36829 B10368.155;36788 B10368.225;36881 B10368.156;37886 B10368.181;37942 B103\
    68.157;38264 B10368.216;38313 B10368.166;38812 B10368.186;38855 B10368.167;38893 B10368.196;38\
    936 B10368.168;39008 B10368.187;39099 B10368.169;39165 B10368.201;39243 B10368.170;39321 B1036\
    8.188;39412 B10368.171;39490 B10368.197;39581 B10368.172;39672 B10368.189;39777 B10368.173"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08740 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-13277) 131072, degreeTerms% "08740 1;08741 \
    -1;26535 -1;32110 -1;27674 -1;32308 -1;28526 -1;32696 -1;29797 -1;33275 -1;32234 -1;38167 \
    -1;35021 -1;38213 -1;37083 -1;38742 -1;37175 -1;38788 -1;38264 -1;38313 -1;38812 -1;38855 \
    -1;38893 -1;38936 -1;39008 -1;39099 -1;39165 -1;39243 -1;39321 -1;39412 -1;39490 -1;39581 \
    -1;39672 -1;39777 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08741 B10368.141;26535 B10368.204;32110 B10368.158;27674 B10368.182;32308 B10368.159;28526 B10\
    368.194;32696 B10368.160;29797 B10368.183;33275 B10368.161;32234 B10368.200;38167 B10368.208;3\
    5021 B10368.184;38213 B10368.163;37083 B10368.195;38742 B10368.209;37175 B10368.185;38788 B103\
    68.165;38264 B10368.216;38313 B10368.166;38812 B10368.186;38855 B10368.167;38893 B10368.196;38\
    936 B10368.168;39008 B10368.187;39099 B10368.169;39165 B10368.201;39243 B10368.170;39321 B1036\
    8.188;39412 B10368.171;39490 B10368.197;39581 B10368.172;39672 B10368.189;39777 B10368.173"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03035 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-192615) 16777216, degreeTerms% "03035 1;03036 -\
    1;08753 -1;10195 -1;10520 -1;11445 -1;12605 -1;13334 -1;13704 -1;14270 -1;13565 -1;14640 -1;14\
    848 -1;15098 -1;14789 -1;15077 -1;15245 -1;15407 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03036 B10368.109;08753 B10368.140;10195 B10368.227;12605 B10368.220;13334 B10368.131;10520 B10\
    368.139;11445 B10368.132;13704 B10368.221;14270 B10368.133;13565 B10368.214;14640 B10368.231;1\
    4789 B10368.222;15077 B10368.121;14848 B10368.206;15098 B10368.123;15245 B10368.124;15407 B103\
    68.125"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03035 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1315801) 67108864, degreeTerms% "03035 1;03050 \
    -1;05804 -1;10195 -1;08037 -1;11445 -1;08030 -1;13334 -1;10885 -1;14270 -1;10186 -1;14640 -1;1\
    3326 -1;15098 -1;11435 -1;15077 -1;14255 -1;15407 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03050 B10368.109;05804 B10368.126;08030 B10368.127;08037 B10368.128;10885 B10368.129;10186 B10\
    368.210;11435 B10368.113;13326 B10368.115;14255 B10368.117;10195 B10368.227;13334 B10368.131;1\
    1445 B10368.132;14270 B10368.133;14640 B10368.231;15077 B10368.121;15098 B10368.123;15407 B103\
    68.125"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03035 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-2715513) 67108864, degreeTerms% "03035 1;03041 \
    -1;06504 -1;10520 -1;08037 -1;11445 -1;10228 -1;13704 -1;10885 -1;14270 -1;12705 -1;14848 -1;1\
    3326 -1;15098 -1;13676 -1;15245 -1;14255 -1;15407 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03041 B10368.109;06504 B10368.138;08037 B10368.128;10228 B10368.219;10885 B10368.129;12705 B10\
    368.205;13326 B10368.115;13676 B10368.217;14255 B10368.117;10520 B10368.139;11445 B10368.132;1\
    3704 B10368.221;14270 B10368.133;14848 B10368.206;15098 B10368.123;15245 B10368.124;15407 B103\
    68.125"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03035 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-247065) 16777216, degreeTerms% "03035 1;03045 -\
    1;06468 -1;12605 -1;08030 -1;13334 -1;10228 -1;13704 -1;10885 -1;14270 -1;10489 -1;14789 -1;11\
    435 -1;15077 -1;13676 -1;15245 -1;14255 -1;15407 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03045 B10368.109;06468 B10368.134;08030 B10368.127;10228 B10368.219;10885 B10368.129;10489 B10\
    368.112;11435 B10368.113;13676 B10368.217;14255 B10368.117;12605 B10368.220;13334 B10368.131;1\
    3704 B10368.221;14270 B10368.133;14789 B10368.222;15077 B10368.121;15245 B10368.124;15407 B103\
    68.125"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03035 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-999091) 33554432, degreeTerms% "03035 1;03038 -\
    1;08896 -1;13565 -1;10186 -1;14640 -1;12705 -1;14848 -1;13326 -1;15098 -1;10489 -1;14789 -1;11\
    435 -1;15077 -1;13676 -1;15245 -1;14255 -1;15407 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03038 B10368.109;08896 B10368.110;10186 B10368.210;10489 B10368.112;11435 B10368.113;12705 B10\
    368.205;13326 B10368.115;13676 B10368.217;14255 B10368.117;13565 B10368.214;14640 B10368.231;1\
    4789 B10368.222;15077 B10368.121;14848 B10368.206;15098 B10368.123;15245 B10368.124;15407 B103\
    68.125"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08747 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2975161) 67108864, degreeTerms% "08747 1;08\
    753 -1;17799 -1;19567 -1;19619 -1;20968 -1;22759 -1;26791 -1;26854 -1;30792 -1;22973 -1;27\
    030 -1;27078 -1;31048 -1;30524 -1;36833 -1;36878 -1;37943 -1;32115 -1;32314 -1;32670 -1;33\
    288 -1;38168 -1;38218 -1;38739 -1;38792 -1;38316 -1;38858 -1;38935 -1;39100 -1;39244 -1;39\
    413 -1;39582 -1;39778 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08753 B10368.141;17799 B10368.142;19567 B10368.143;19619 B10368.144;20968 B10368.145;22759 B10\
    368.146;26791 B10368.147;26854 B10368.148;30792 B10368.149;22973 B10368.150;27030 B10368.207;2\
    7078 B10368.152;31048 B10368.153;30524 B10368.154;36833 B10368.155;36878 B10368.156;37943 B103\
    68.157;32115 B10368.158;32314 B10368.159;32670 B10368.160;33288 B10368.161;38168 B10368.208;38\
    218 B10368.163;38739 B10368.229;38792 B10368.223;38316 B10368.166;38858 B10368.167;38935 B1036\
    8.168;39100 B10368.169;39244 B10368.170;39413 B10368.171;39582 B10368.172;39778 B10368.173"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08747 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-338343) 8388608, degreeTerms% "08747 1;0875\
    2 -1;18192 -1;19567 -1;20094 -1;20968 -1;24842 -1;26791 -1;28238 -1;30792 -1;26560 -1;2703\
    0 -1;30906 -1;31048 -1;34893 -1;36833 -1;37888 -1;37943 -1;27679 -1;32314 -1;29808 -1;3328\
    8 -1;35033 -1;38218 -1;37188 -1;38792 -1;38815 -1;38858 -1;39009 -1;39100 -1;39322 -1;3941\
    3 -1;39673 -1;39778 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08752 B10368.141;18192 B10368.174;19567 B10368.143;20094 B10368.175;20968 B10368.145;24842 B10\
    368.176;26791 B10368.147;28238 B10368.177;30792 B10368.149;26560 B10368.178;27030 B10368.207;3\
    0906 B10368.179;31048 B10368.153;34893 B10368.180;36833 B10368.155;37888 B10368.181;37943 B103\
    68.157;27679 B10368.182;32314 B10368.159;29808 B10368.183;33288 B10368.161;35033 B10368.184;38\
    218 B10368.163;37188 B10368.185;38792 B10368.223;38815 B10368.186;38858 B10368.167;39009 B1036\
    8.187;39100 B10368.169;39322 B10368.188;39413 B10368.171;39673 B10368.189;39778 B10368.173"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08747 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-3040085) 67108864, degreeTerms% "08747 1;08\
    751 -1;18525 -1;19619 -1;20094 -1;20968 -1;26431 -1;26854 -1;28238 -1;30792 -1;26732 -1;27\
    078 -1;30906 -1;31048 -1;36782 -1;36878 -1;37888 -1;37943 -1;28496 -1;32670 -1;29808 -1;33\
    288 -1;37075 -1;38739 -1;37188 -1;38792 -1;38892 -1;38935 -1;39009 -1;39100 -1;39491 -1;39\
    582 -1;39673 -1;39778 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08751 B10368.141;18525 B10368.190;19619 B10368.144;20094 B10368.175;20968 B10368.145;26431 B10\
    368.224;26854 B10368.148;28238 B10368.177;30792 B10368.149;26732 B10368.192;27078 B10368.152;3\
    0906 B10368.179;31048 B10368.153;36782 B10368.225;36878 B10368.156;37888 B10368.181;37943 B103\
    68.157;28496 B10368.194;32670 B10368.160;29808 B10368.183;33288 B10368.161;37075 B10368.226;38\
    739 B10368.229;37188 B10368.185;38792 B10368.223;38892 B10368.196;38935 B10368.168;39009 B1036\
    8.187;39100 B10368.169;39491 B10368.197;39582 B10368.172;39673 B10368.189;39778 B10368.173"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08747 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (63931) 67108864, degreeTerms% "08747 1;0875\
    0 -1;21860 -1;22759 -1;24842 -1;26791 -1;26431 -1;26854 -1;28238 -1;30792 -1;28137 -1;3052\
    4 -1;34893 -1;36833 -1;36782 -1;36878 -1;37888 -1;37943 -1;32221 -1;38168 -1;35033 -1;3821\
    8 -1;37075 -1;38739 -1;37188 -1;38792 -1;39166 -1;39244 -1;39322 -1;39413 -1;39491 -1;3958\
    2 -1;39673 -1;39778 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08750 B10368.141;21860 B10368.198;22759 B10368.146;24842 B10368.176;26791 B10368.147;26431 B10\
    368.224;26854 B10368.148;28238 B10368.177;30792 B10368.149;28137 B10368.199;30524 B10368.154;3\
    4893 B10368.180;36833 B10368.155;36782 B10368.225;36878 B10368.156;37888 B10368.181;37943 B103\
    68.157;32221 B10368.200;38168 B10368.208;35033 B10368.184;38218 B10368.163;37075 B10368.226;38\
    739 B10368.229;37188 B10368.185;38792 B10368.223;39166 B10368.201;39244 B10368.170;39322 B1036\
    8.188;39413 B10368.171;39491 B10368.197;39582 B10368.172;39673 B10368.189;39778 B10368.173"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08747 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-541377) 16777216, degreeTerms% "08747 1;08\
    749 -1;22537 -1;22973 -1;26560 -1;27030 -1;26732 -1;27078 -1;30906 -1;31048 -1;28137 -1;30\
    524 -1;34893 -1;36833 -1;36782 -1;36878 -1;37888 -1;37943 -1;38273 -1;38316 -1;38815 -1;38\
    858 -1;38892 -1;38935 -1;39009 -1;39100 -1;39166 -1;39244 -1;39322 -1;39413 -1;39491 -1;39\
    582 -1;39673 -1;39778 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08749 B10368.141;22537 B10368.202;22973 B10368.150;26560 B10368.178;27030 B10368.207;26732 B10\
    368.192;27078 B10368.152;30906 B10368.179;31048 B10368.153;28137 B10368.199;30524 B10368.154;3\
    4893 B10368.180;36833 B10368.155;36782 B10368.225;36878 B10368.156;37888 B10368.181;37943 B103\
    68.157;38273 B10368.203;38316 B10368.166;38815 B10368.186;38858 B10368.167;38892 B10368.196;38\
    935 B10368.168;39009 B10368.187;39100 B10368.169;39166 B10368.201;39244 B10368.170;39322 B1036\
    8.188;39413 B10368.171;39491 B10368.197;39582 B10368.172;39673 B10368.189;39778 B10368.173"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08747 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1845155) 67108864, degreeTerms% "08747 1;0\
    8748 -1;26538 -1;32115 -1;27679 -1;32314 -1;28496 -1;32670 -1;29808 -1;33288 -1;32221 -1;3\
    8168 -1;35033 -1;38218 -1;37075 -1;38739 -1;37188 -1;38792 -1;38273 -1;38316 -1;38815 -1;3\
    8858 -1;38892 -1;38935 -1;39009 -1;39100 -1;39166 -1;39244 -1;39322 -1;39413 -1;39491 -1;3\
    9582 -1;39673 -1;39778 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08748 B10368.141;26538 B10368.204;32115 B10368.158;27679 B10368.182;32314 B10368.159;28496 B10\
    368.194;32670 B10368.160;29808 B10368.183;33288 B10368.161;32221 B10368.200;38168 B10368.208;3\
    5033 B10368.184;38218 B10368.163;37075 B10368.226;38739 B10368.229;37188 B10368.185;38792 B103\
    68.223;38273 B10368.203;38316 B10368.166;38815 B10368.186;38858 B10368.167;38892 B10368.196;38\
    935 B10368.168;39009 B10368.187;39100 B10368.169;39166 B10368.201;39244 B10368.170;39322 B1036\
    8.188;39413 B10368.171;39491 B10368.197;39582 B10368.172;39673 B10368.189;39778 B10368.173"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03077 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-8427135) 67108864, degreeTerms% "03077 1;0\
    3078 -1;08760 -1;10202 -1;10611 -1;11465 -1;12644 -1;13353 -1;13784 -1;14296 -1;13537 -1;1\
    4647 -1;14816 -1;15117 -1;14814 -1;15115 -1;15257 -1;15419 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03078 B10368.109;08760 B10368.140;10202 B10368.130;12644 B10368.220;13353 B10368.131;10611 B10\
    368.139;11465 B10368.132;13784 B10368.221;14296 B10368.133;13537 B10368.118;14647 B10368.119;1\
    4814 B10368.222;15115 B10368.121;14816 B10368.206;15117 B10368.123;15257 B10368.124;15419 B103\
    68.125"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03077 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-3702611) 67108864, degreeTerms% "03077 1;0\
    3086 -1;05818 -1;10202 -1;08057 -1;11465 -1;08056 -1;13353 -1;10925 -1;14296 -1;10199 -1;1\
    4647 -1;13351 -1;15117 -1;11462 -1;15115 -1;14295 -1;15419 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03086 B10368.109;05818 B10368.126;08056 B10368.127;08057 B10368.128;10925 B10368.129;10199 B10\
    368.111;11462 B10368.113;13351 B10368.115;14295 B10368.117;10202 B10368.130;13353 B10368.131;1\
    1465 B10368.132;14296 B10368.133;14647 B10368.119;15115 B10368.121;15117 B10368.123;15419 B103\
    68.125"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03077 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1337325) 16777216, degreeTerms% "03077 1;0\
    3081 -1;06546 -1;10611 -1;08057 -1;11465 -1;10261 -1;13784 -1;10925 -1;14296 -1;12641 -1;1\
    4816 -1;13351 -1;15117 -1;13782 -1;15257 -1;14295 -1;15419 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03081 B10368.109;06546 B10368.138;08057 B10368.128;10261 B10368.219;10925 B10368.129;12641 B10\
    368.205;13351 B10368.115;13782 B10368.217;14295 B10368.117;10611 B10368.139;11465 B10368.132;1\
    3784 B10368.221;14296 B10368.133;14816 B10368.206;15117 B10368.123;15257 B10368.124;15419 B103\
    68.125"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10512
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10528


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03077 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-9706129) 67108864, degreeTerms% "03077 1;03082 \
    -1;06545 -1;12644 -1;08056 -1;13353 -1;10261 -1;13784 -1;10925 -1;14296 -1;10608 -1;14814 -1;1\
    1462 -1;15115 -1;13782 -1;15257 -1;14295 -1;15419 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03082 B10368.215;06545 B10368.134;08056 B10368.127;10261 B10368.219;10925 B10368.129;10608 B10\
    368.112;11462 B10368.113;13782 B10368.217;14295 B10368.117;12644 B10368.220;13353 B10368.131;1\
    3784 B10368.221;14296 B10368.133;14814 B10368.222;15115 B10368.121;15257 B10368.124;15419 B103\
    68.125"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03077 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-877875) 67108864, degreeTerms% "03077 1;03079 -\
    1;08756 -1;13537 -1;10199 -1;14647 -1;12641 -1;14816 -1;13351 -1;15117 -1;10608 -1;14814 -1;11\
    462 -1;15115 -1;13782 -1;15257 -1;14295 -1;15419 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03079 B10368.215;08756 B10368.110;10199 B10368.111;10608 B10368.112;11462 B10368.113;12641 B10\
    368.205;13351 B10368.115;13782 B10368.217;14295 B10368.117;13537 B10368.118;14647 B10368.119;1\
    4814 B10368.222;15115 B10368.121;14816 B10368.206;15117 B10368.123;15257 B10368.124;15419 B103\
    68.125"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08754 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-4011583) 67108864, degreeTerms% "08754 1;08\
    760 -1;17800 -1;19568 -1;19620 -1;20970 -1;22763 -1;26792 -1;26856 -1;30794 -1;22969 -1;27\
    028 -1;27076 -1;31047 -1;30527 -1;36835 -1;36879 -1;37944 -1;32119 -1;32319 -1;32678 -1;33\
    293 -1;38169 -1;38222 -1;38740 -1;38793 -1;38315 -1;38857 -1;38934 -1;39101 -1;39245 -1;39\
    414 -1;39583 -1;39779 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08760 B10368.141;17800 B10368.142;19568 B10368.143;19620 B10368.144;20970 B10368.145;22763 B10\
    368.146;26792 B10368.147;26856 B10368.148;30794 B10368.149;22969 B10368.150;27028 B10368.207;2\
    7076 B10368.152;31047 B10368.153;30527 B10368.154;36835 B10368.155;36879 B10368.156;37944 B103\
    68.157;32119 B10368.158;32319 B10368.159;32678 B10368.160;33293 B10368.161;38169 B10368.208;38\
    222 B10368.163;38740 B10368.209;38793 B10368.223;38315 B10368.166;38857 B10368.167;38934 B1036\
    8.168;39101 B10368.169;39245 B10368.170;39414 B10368.171;39583 B10368.172;39779 B10368.173"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08754 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-4099231) 67108864, degreeTerms% "08754 1;08\
    759 -1;18193 -1;19568 -1;20098 -1;20970 -1;24845 -1;26792 -1;28247 -1;30794 -1;26558 -1;27\
    028 -1;30905 -1;31047 -1;34894 -1;36835 -1;37889 -1;37944 -1;27683 -1;32319 -1;29812 -1;33\
    293 -1;35040 -1;38222 -1;37193 -1;38793 -1;38814 -1;38857 -1;39010 -1;39101 -1;39323 -1;39\
    414 -1;39674 -1;39779 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08759 B10368.141;18193 B10368.174;19568 B10368.143;20098 B10368.175;20970 B10368.145;24845 B10\
    368.176;26792 B10368.147;28247 B10368.177;30794 B10368.149;26558 B10368.178;27028 B10368.207;3\
    0905 B10368.179;31047 B10368.153;34894 B10368.180;36835 B10368.155;37889 B10368.181;37944 B103\
    68.157;27683 B10368.182;32319 B10368.159;29812 B10368.183;33293 B10368.161;35040 B10368.184;38\
    222 B10368.163;37193 B10368.185;38793 B10368.223;38814 B10368.186;38857 B10368.167;39010 B1036\
    8.187;39101 B10368.169;39323 B10368.188;39414 B10368.171;39674 B10368.189;39779 B10368.173"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08754 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-9707) 524288, degreeTerms% "08754 1;08758 -1;18\
    532 -1;19620 -1;20098 -1;20970 -1;26433 -1;26856 -1;28247 -1;30794 -1;26730 -1;27076 -1;30905 \
    -1;31047 -1;36783 -1;36879 -1;37889 -1;37944 -1;28511 -1;32678 -1;29812 -1;33293 -1;37081 -1;3\
    8740 -1;37193 -1;38793 -1;38891 -1;38934 -1;39010 -1;39101 -1;39492 -1;39583 -1;39674 -1;3977\
    9 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08758 B10368.141;18532 B10368.190;19620 B10368.144;20098 B10368.175;20970 B10368.145;26433 B10\
    368.224;26856 B10368.148;28247 B10368.177;30794 B10368.149;26730 B10368.192;27076 B10368.152;3\
    0905 B10368.179;31047 B10368.153;36783 B10368.225;36879 B10368.156;37889 B10368.181;37944 B103\
    68.157;28511 B10368.194;32678 B10368.160;29812 B10368.183;33293 B10368.161;37081 B10368.226;38\
    740 B10368.209;37193 B10368.185;38793 B10368.223;38891 B10368.196;38934 B10368.168;39010 B1036\
    8.187;39101 B10368.169;39492 B10368.197;39583 B10368.172;39674 B10368.189;39779 B10368.173"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08754 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1100245) 16777216, degreeTerms% "08754 1;08\
    757 -1;21866 -1;22763 -1;24845 -1;26792 -1;26433 -1;26856 -1;28247 -1;30794 -1;28140 -1;30\
    527 -1;34894 -1;36835 -1;36783 -1;36879 -1;37889 -1;37944 -1;32236 -1;38169 -1;35040 -1;38\
    222 -1;37081 -1;38740 -1;37193 -1;38793 -1;39167 -1;39245 -1;39323 -1;39414 -1;39492 -1;39\
    583 -1;39674 -1;39779 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08757 B10368.141;21866 B10368.198;22763 B10368.146;24845 B10368.176;26792 B10368.147;26433 B10\
    368.224;26856 B10368.148;28247 B10368.177;30794 B10368.149;28140 B10368.199;30527 B10368.154;3\
    4894 B10368.180;36835 B10368.155;36783 B10368.225;36879 B10368.156;37889 B10368.181;37944 B103\
    68.157;32236 B10368.200;38169 B10368.208;35040 B10368.184;38222 B10368.163;37081 B10368.226;38\
    740 B10368.209;37193 B10368.185;38793 B10368.223;39167 B10368.201;39245 B10368.170;39323 B1036\
    8.188;39414 B10368.171;39492 B10368.197;39583 B10368.172;39674 B10368.189;39779 B10368.173"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08754 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2976563) 67108864, degreeTerms% "08754 1;08\
    756 -1;22533 -1;22969 -1;26558 -1;27028 -1;26730 -1;27076 -1;30905 -1;31047 -1;28140 -1;30\
    527 -1;34894 -1;36835 -1;36783 -1;36879 -1;37889 -1;37944 -1;38272 -1;38315 -1;38814 -1;38\
    857 -1;38891 -1;38934 -1;39010 -1;39101 -1;39167 -1;39245 -1;39323 -1;39414 -1;39492 -1;39\
    583 -1;39674 -1;39779 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08756 B10368.141;22533 B10368.202;22969 B10368.150;26558 B10368.178;27028 B10368.207;26730 B10\
    368.192;27076 B10368.152;30905 B10368.179;31047 B10368.153;28140 B10368.199;30527 B10368.154;3\
    4894 B10368.180;36835 B10368.155;36783 B10368.225;36879 B10368.156;37889 B10368.181;37944 B103\
    68.157;38272 B10368.216;38315 B10368.166;38814 B10368.186;38857 B10368.167;38891 B10368.196;38\
    934 B10368.168;39010 B10368.187;39101 B10368.169;39167 B10368.201;39245 B10368.170;39323 B1036\
    8.188;39414 B10368.171;39492 B10368.197;39583 B10368.172;39674 B10368.189;39779 B10368.173"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08754 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-3858499) 67108864, degreeTerms% "08754 1;08\
    755 -1;26540 -1;32119 -1;27683 -1;32319 -1;28511 -1;32678 -1;29812 -1;33293 -1;32236 -1;38\
    169 -1;35040 -1;38222 -1;37081 -1;38740 -1;37193 -1;38793 -1;38272 -1;38315 -1;38814 -1;38\
    857 -1;38891 -1;38934 -1;39010 -1;39101 -1;39167 -1;39245 -1;39323 -1;39414 -1;39492 -1;39\
    583 -1;39674 -1;39779 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08755 B10368.141;26540 B10368.204;32119 B10368.158;27683 B10368.182;32319 B10368.159;28511 B10\
    368.194;32678 B10368.160;29812 B10368.183;33293 B10368.161;32236 B10368.200;38169 B10368.208;3\
    5040 B10368.184;38222 B10368.163;37081 B10368.226;38740 B10368.209;37193 B10368.185;38793 B103\
    68.223;38272 B10368.216;38315 B10368.166;38814 B10368.186;38857 B10368.167;38891 B10368.196;38\
    934 B10368.168;39010 B10368.187;39101 B10368.169;39167 B10368.201;39245 B10368.170;39323 B1036\
    8.188;39414 B10368.171;39492 B10368.197;39583 B10368.172;39674 B10368.189;39779 B10368.173"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08761 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1005685) 67108864, degreeTerms% "08761 1;08\
    767 -1;17801 -1;19577 -1;19632 -1;20971 -1;22781 -1;26803 -1;26869 -1;30796 -1;22982 -1;27\
    031 -1;27082 -1;31050 -1;30549 -1;36836 -1;36882 -1;37945 -1;32121 -1;32325 -1;32702 -1;33\
    299 -1;38170 -1;38231 -1;38743 -1;38794 -1;38317 -1;38859 -1;38938 -1;39102 -1;39246 -1;39\
    415 -1;39584 -1;39780 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08767 B10368.141;17801 B10368.142;19577 B10368.143;19632 B10368.144;20971 B10368.145;22781 B10\
    368.146;26803 B10368.147;26869 B10368.148;30796 B10368.149;22982 B10368.150;27031 B10368.151;2\
    7082 B10368.152;31050 B10368.153;30549 B10368.154;36836 B10368.155;36882 B10368.156;37945 B103\
    68.157;32121 B10368.158;32325 B10368.159;32702 B10368.160;33299 B10368.161;38170 B10368.208;38\
    231 B10368.163;38743 B10368.209;38794 B10368.223;38317 B10368.166;38859 B10368.167;38938 B1036\
    8.168;39102 B10368.169;39246 B10368.170;39415 B10368.171;39584 B10368.172;39780 B10368.173"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08761 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-882343) 33554432, degreeTerms% "08761 1;08766 -\
    1;18194 -1;19577 -1;20102 -1;20971 -1;24853 -1;26803 -1;28253 -1;30796 -1;26561 -1;27031 -1;30\
    908 -1;31050 -1;34904 -1;36836 -1;37890 -1;37945 -1;27684 -1;32325 -1;29814 -1;33299 -1;35041 \
    -1;38231 -1;37204 -1;38794 -1;38816 -1;38859 -1;39011 -1;39102 -1;39324 -1;39415 -1;39675 -1;3\
    9780 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08766 B10368.141;18194 B10368.174;19577 B10368.143;20102 B10368.175;20971 B10368.145;24853 B10\
    368.176;26803 B10368.147;28253 B10368.177;30796 B10368.149;26561 B10368.178;27031 B10368.151;3\
    0908 B10368.179;31050 B10368.153;34904 B10368.180;36836 B10368.155;37890 B10368.181;37945 B103\
    68.157;27684 B10368.182;32325 B10368.159;29814 B10368.183;33299 B10368.161;35041 B10368.184;38\
    231 B10368.163;37204 B10368.185;38794 B10368.223;38816 B10368.186;38859 B10368.167;39011 B1036\
    8.187;39102 B10368.169;39324 B10368.188;39415 B10368.171;39675 B10368.189;39780 B10368.173"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08761 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-6106115) 67108864, degreeTerms% "08761 1;0\
    8765 -1;18551 -1;19632 -1;20102 -1;20971 -1;26438 -1;26869 -1;28253 -1;30796 -1;26737 -1;2\
    7082 -1;30908 -1;31050 -1;36790 -1;36882 -1;37890 -1;37945 -1;28527 -1;32702 -1;29814 -1;3\
    3299 -1;37089 -1;38743 -1;37204 -1;38794 -1;38895 -1;38938 -1;39011 -1;39102 -1;39493 -1;3\
    9584 -1;39675 -1;39780 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08765 B10368.141;18551 B10368.190;19632 B10368.144;20102 B10368.175;20971 B10368.145;26438 B10\
    368.191;26869 B10368.148;28253 B10368.177;30796 B10368.149;26737 B10368.192;27082 B10368.152;3\
    0908 B10368.179;31050 B10368.153;36790 B10368.193;36882 B10368.156;37890 B10368.181;37945 B103\
    68.157;28527 B10368.194;32702 B10368.160;29814 B10368.183;33299 B10368.161;37089 B10368.226;38\
    743 B10368.209;37204 B10368.185;38794 B10368.223;38895 B10368.196;38938 B10368.168;39011 B1036\
    8.187;39102 B10368.169;39493 B10368.197;39584 B10368.172;39675 B10368.189;39780 B10368.173"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08761 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-8062295) 67108864, degreeTerms% "08761 1;0\
    8764 -1;21893 -1;22781 -1;24853 -1;26803 -1;26438 -1;26869 -1;28253 -1;30796 -1;28187 -1;3\
    0549 -1;34904 -1;36836 -1;36790 -1;36882 -1;37890 -1;37945 -1;32244 -1;38170 -1;35041 -1;3\
    8231 -1;37089 -1;38743 -1;37204 -1;38794 -1;39168 -1;39246 -1;39324 -1;39415 -1;39493 -1;3\
    9584 -1;39675 -1;39780 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08764 B10368.141;21893 B10368.198;22781 B10368.146;24853 B10368.176;26803 B10368.147;26438 B10\
    368.191;26869 B10368.148;28253 B10368.177;30796 B10368.149;28187 B10368.199;30549 B10368.154;3\
    4904 B10368.180;36836 B10368.155;36790 B10368.193;36882 B10368.156;37890 B10368.181;37945 B103\
    68.157;32244 B10368.200;38170 B10368.208;35041 B10368.184;38231 B10368.163;37089 B10368.226;38\
    743 B10368.209;37204 B10368.185;38794 B10368.223;39168 B10368.201;39246 B10368.170;39324 B1036\
    8.188;39415 B10368.171;39493 B10368.197;39584 B10368.172;39675 B10368.189;39780 B10368.173"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08761 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1968525) 33554432, degreeTerms% "08761 1;0\
    8763 -1;22538 -1;22982 -1;26561 -1;27031 -1;26737 -1;27082 -1;30908 -1;31050 -1;28187 -1;3\
    0549 -1;34904 -1;36836 -1;36790 -1;36882 -1;37890 -1;37945 -1;38274 -1;38317 -1;38816 -1;3\
    8859 -1;38895 -1;38938 -1;39011 -1;39102 -1;39168 -1;39246 -1;39324 -1;39415 -1;39493 -1;3\
    9584 -1;39675 -1;39780 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08763 B10368.141;22538 B10368.202;22982 B10368.150;26561 B10368.178;27031 B10368.151;26737 B10\
    368.192;27082 B10368.152;30908 B10368.179;31050 B10368.153;28187 B10368.199;30549 B10368.154;3\
    4904 B10368.180;36836 B10368.155;36790 B10368.193;36882 B10368.156;37890 B10368.181;37945 B103\
    68.157;38274 B10368.203;38317 B10368.166;38816 B10368.186;38859 B10368.167;38895 B10368.196;38\
    938 B10368.168;39011 B10368.187;39102 B10368.169;39168 B10368.201;39246 B10368.170;39324 B1036\
    8.188;39415 B10368.171;39493 B10368.197;39584 B10368.172;39675 B10368.189;39780 B10368.173"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08761 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-253217) 4194304, degreeTerms% "08761 1;08762 -\
    1;26497 -1;32121 -1;27684 -1;32325 -1;28527 -1;32702 -1;29814 -1;33299 -1;32244 -1;38170 -1;35\
    041 -1;38231 -1;37089 -1;38743 -1;37204 -1;38794 -1;38274 -1;38317 -1;38816 -1;38859 -1;38895 \
    -1;38938 -1;39011 -1;39102 -1;39168 -1;39246 -1;39324 -1;39415 -1;39493 -1;39584 -1;39675 -1;3\
    9780 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08762 B10368.141;26497 B10368.204;32121 B10368.158;27684 B10368.182;32325 B10368.159;28527 B10\
    368.194;32702 B10368.160;29814 B10368.183;33299 B10368.161;32244 B10368.200;38170 B10368.208;3\
    5041 B10368.184;38231 B10368.163;37089 B10368.226;38743 B10368.209;37204 B10368.185;38794 B103\
    68.223;38274 B10368.203;38317 B10368.166;38816 B10368.186;38859 B10368.167;38895 B10368.196;38\
    938 B10368.168;39011 B10368.187;39102 B10368.169;39168 B10368.201;39246 B10368.170;39324 B1036\
    8.188;39415 B10368.171;39493 B10368.197;39584 B10368.172;39675 B10368.189;39780 B10368.173"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08768 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-85809) 8388608, degreeTerms% "08768 1;0877\
    4 -1;17803 -1;19578 -1;19633 -1;20972 -1;22785 -1;26804 -1;26870 -1;30797 -1;22986 -1;2703\
    2 -1;27083 -1;31051 -1;30556 -1;36838 -1;36883 -1;37947 -1;32088 -1;32273 -1;32650 -1;3323\
    6 -1;38154 -1;38190 -1;38728 -1;38759 -1;38320 -1;38861 -1;38940 -1;39103 -1;39247 -1;3941\
    6 -1;39585 -1;39781 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08774 B10368.141;17803 B10368.142;19578 B10368.143;19633 B10368.144;20972 B10368.145;22785 B10\
    368.146;26804 B10368.147;26870 B10368.148;30797 B10368.149;22986 B10368.150;27032 B10368.151;2\
    7083 B10368.152;31051 B10368.153;30556 B10368.154;36838 B10368.213;36883 B10368.156;37947 B103\
    68.157;32088 B10368.158;32273 B10368.159;32650 B10368.160;33236 B10368.161;38154 B10368.162;38\
    190 B10368.163;38728 B10368.229;38759 B10368.165;38320 B10368.166;38861 B10368.167;38940 B1036\
    8.168;39103 B10368.169;39247 B10368.170;39416 B10368.171;39585 B10368.172;39781 B10368.173"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08768 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-282697) 67108864, degreeTerms% "08768 1;08\
    773 -1;18169 -1;19578 -1;20071 -1;20972 -1;24826 -1;26804 -1;28199 -1;30797 -1;26563 -1;27\
    032 -1;30909 -1;31051 -1;34891 -1;36838 -1;37891 -1;37947 -1;27642 -1;32273 -1;29762 -1;33\
    236 -1;35016 -1;38190 -1;37138 -1;38759 -1;38818 -1;38861 -1;39012 -1;39103 -1;39325 -1;39\
    416 -1;39676 -1;39781 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08773 B10368.141;18169 B10368.174;19578 B10368.143;20071 B10368.175;20972 B10368.145;24826 B10\
    368.176;26804 B10368.147;28199 B10368.177;30797 B10368.149;26563 B10368.178;27032 B10368.151;3\
    0909 B10368.179;31051 B10368.153;34891 B10368.180;36838 B10368.213;37891 B10368.181;37947 B103\
    68.157;27642 B10368.182;32273 B10368.159;29762 B10368.183;33236 B10368.161;35016 B10368.184;38\
    190 B10368.163;37138 B10368.185;38759 B10368.165;38818 B10368.186;38861 B10368.167;39012 B1036\
    8.187;39103 B10368.169;39325 B10368.188;39416 B10368.171;39676 B10368.189;39781 B10368.173"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10528
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10544


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08768 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (215161) 33554432, degreeTerms% "08768 1;0877\
    2 -1;18518 -1;19633 -1;20071 -1;20972 -1;26439 -1;26870 -1;28199 -1;30797 -1;26739 -1;2708\
    3 -1;30909 -1;31051 -1;36791 -1;36883 -1;37891 -1;37947 -1;28485 -1;32650 -1;29762 -1;3323\
    6 -1;37060 -1;38728 -1;37138 -1;38759 -1;38897 -1;38940 -1;39012 -1;39103 -1;39494 -1;3958\
    5 -1;39676 -1;39781 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08772 B10368.141;18518 B10368.190;19633 B10368.144;20071 B10368.175;20972 B10368.145;26439 B10\
    368.191;26870 B10368.148;28199 B10368.177;30797 B10368.149;26739 B10368.192;27083 B10368.152;3\
    0909 B10368.179;31051 B10368.153;36791 B10368.193;36883 B10368.156;37891 B10368.181;37947 B103\
    68.157;28485 B10368.194;32650 B10368.160;29762 B10368.183;33236 B10368.161;37060 B10368.226;38\
    728 B10368.229;37138 B10368.185;38759 B10368.165;38897 B10368.196;38940 B10368.168;39012 B1036\
    8.187;39103 B10368.169;39494 B10368.197;39585 B10368.172;39676 B10368.189;39781 B10368.173"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08768 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-446029) 33554432, degreeTerms% "08768 1;08771 -\
    1;21894 -1;22785 -1;24826 -1;26804 -1;26439 -1;26870 -1;28199 -1;30797 -1;28188 -1;30556 -1;34\
    891 -1;36838 -1;36791 -1;36883 -1;37891 -1;37947 -1;32246 -1;38154 -1;35016 -1;38190 -1;37060 \
    -1;38728 -1;37138 -1;38759 -1;39169 -1;39247 -1;39325 -1;39416 -1;39494 -1;39585 -1;39676 -1;3\
    9781 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08771 B10368.141;21894 B10368.198;22785 B10368.146;24826 B10368.176;26804 B10368.147;26439 B10\
    368.191;26870 B10368.148;28199 B10368.177;30797 B10368.149;28188 B10368.199;30556 B10368.154;3\
    4891 B10368.180;36838 B10368.213;36791 B10368.193;36883 B10368.156;37891 B10368.181;37947 B103\
    68.157;32246 B10368.200;38154 B10368.162;35016 B10368.184;38190 B10368.163;37060 B10368.226;38\
    728 B10368.229;37138 B10368.185;38759 B10368.165;39169 B10368.201;39247 B10368.170;39325 B1036\
    8.188;39416 B10368.171;39494 B10368.197;39585 B10368.172;39676 B10368.189;39781 B10368.173"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08768 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-885327) 67108864, degreeTerms% "08768 1;08770 -\
    1;22540 -1;22986 -1;26563 -1;27032 -1;26739 -1;27083 -1;30909 -1;31051 -1;28188 -1;30556 -1;34\
    891 -1;36838 -1;36791 -1;36883 -1;37891 -1;37947 -1;38277 -1;38320 -1;38818 -1;38861 -1;38897 \
    -1;38940 -1;39012 -1;39103 -1;39169 -1;39247 -1;39325 -1;39416 -1;39494 -1;39585 -1;39676 -1;3\
    9781 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08770 B10368.141;22540 B10368.202;22986 B10368.150;26563 B10368.178;27032 B10368.151;26739 B10\
    368.192;27083 B10368.152;30909 B10368.179;31051 B10368.153;28188 B10368.199;30556 B10368.154;3\
    4891 B10368.180;36838 B10368.213;36791 B10368.193;36883 B10368.156;37891 B10368.181;37947 B103\
    68.157;38277 B10368.203;38320 B10368.166;38818 B10368.186;38861 B10368.167;38897 B10368.196;38\
    940 B10368.168;39012 B10368.187;39103 B10368.169;39169 B10368.201;39247 B10368.170;39325 B1036\
    8.188;39416 B10368.171;39494 B10368.197;39585 B10368.172;39676 B10368.189;39781 B10368.173"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08768 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1875903) 67108864, degreeTerms% "08768 1;08\
    769 -1;26499 -1;32088 -1;27642 -1;32273 -1;28485 -1;32650 -1;29762 -1;33236 -1;32246 -1;38\
    154 -1;35016 -1;38190 -1;37060 -1;38728 -1;37138 -1;38759 -1;38277 -1;38320 -1;38818 -1;38\
    861 -1;38897 -1;38940 -1;39012 -1;39103 -1;39169 -1;39247 -1;39325 -1;39416 -1;39494 -1;39\
    585 -1;39676 -1;39781 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08769 B10368.141;26499 B10368.204;32088 B10368.158;27642 B10368.182;32273 B10368.159;28485 B10\
    368.194;32650 B10368.160;29762 B10368.183;33236 B10368.161;32246 B10368.200;38154 B10368.162;3\
    5016 B10368.184;38190 B10368.163;37060 B10368.226;38728 B10368.229;37138 B10368.185;38759 B103\
    68.165;38277 B10368.203;38320 B10368.166;38818 B10368.186;38861 B10368.167;38897 B10368.196;38\
    940 B10368.168;39012 B10368.187;39103 B10368.169;39169 B10368.201;39247 B10368.170;39325 B1036\
    8.188;39416 B10368.171;39494 B10368.197;39585 B10368.172;39676 B10368.189;39781 B10368.173"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08775 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1536301) 67108864, degreeTerms% "08775 1;08\
    781 -1;17804 -1;19579 -1;19637 -1;20973 -1;22782 -1;26805 -1;26874 -1;30798 -1;22987 -1;27\
    033 -1;27088 -1;31054 -1;30550 -1;36837 -1;36886 -1;37948 -1;32103 -1;32300 -1;32690 -1;33\
    266 -1;38167 -1;38208 -1;38742 -1;38783 -1;38322 -1;38863 -1;38944 -1;39104 -1;39248 -1;39\
    417 -1;39586 -1;39782 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08781 B10368.141;17804 B10368.142;19579 B10368.143;19637 B10368.144;20973 B10368.145;22782 B10\
    368.146;26805 B10368.147;26874 B10368.148;30798 B10368.149;22987 B10368.150;27033 B10368.207;2\
    7088 B10368.152;31054 B10368.153;30550 B10368.154;36837 B10368.155;36886 B10368.156;37948 B103\
    68.157;32103 B10368.158;32300 B10368.159;32690 B10368.160;33266 B10368.161;38167 B10368.162;38\
    208 B10368.163;38742 B10368.164;38783 B10368.165;38322 B10368.166;38863 B10368.167;38944 B1036\
    8.168;39104 B10368.169;39248 B10368.170;39417 B10368.171;39586 B10368.172;39782 B10368.173"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08775 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1738761) 67108864, degreeTerms% "08775 1;08\
    780 -1;18176 -1;19579 -1;20084 -1;20973 -1;24809 -1;26805 -1;28218 -1;30798 -1;26564 -1;27\
    033 -1;30911 -1;31054 -1;34870 -1;36837 -1;37892 -1;37948 -1;27659 -1;32300 -1;29789 -1;33\
    266 -1;35009 -1;38208 -1;37168 -1;38783 -1;38820 -1;38863 -1;39013 -1;39104 -1;39326 -1;39\
    417 -1;39677 -1;39782 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08780 B10368.141;18176 B10368.174;19579 B10368.143;20084 B10368.175;20973 B10368.145;24809 B10\
    368.176;26805 B10368.147;28218 B10368.177;30798 B10368.149;26564 B10368.178;27033 B10368.207;3\
    0911 B10368.179;31054 B10368.153;34870 B10368.180;36837 B10368.155;37892 B10368.181;37948 B103\
    68.157;27659 B10368.182;32300 B10368.159;29789 B10368.183;33266 B10368.161;35009 B10368.184;38\
    208 B10368.163;37168 B10368.185;38783 B10368.165;38820 B10368.186;38863 B10368.167;39013 B1036\
    8.187;39104 B10368.169;39326 B10368.188;39417 B10368.171;39677 B10368.189;39782 B10368.173"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08775 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-185149) 16777216, degreeTerms% "08775 1;08779 -\
    1;18552 -1;19637 -1;20084 -1;20973 -1;26441 -1;26874 -1;28218 -1;30798 -1;26744 -1;27088 -1;30\
    911 -1;31054 -1;36793 -1;36886 -1;37892 -1;37948 -1;28520 -1;32690 -1;29789 -1;33266 -1;37078 \
    -1;38742 -1;37168 -1;38783 -1;38901 -1;38944 -1;39013 -1;39104 -1;39495 -1;39586 -1;39677 -1;3\
    9782 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08779 B10368.141;18552 B10368.190;19637 B10368.144;20084 B10368.175;20973 B10368.145;26441 B10\
    368.191;26874 B10368.148;28218 B10368.177;30798 B10368.149;26744 B10368.192;27088 B10368.152;3\
    0911 B10368.179;31054 B10368.153;36793 B10368.193;36886 B10368.156;37892 B10368.181;37948 B103\
    68.157;28520 B10368.194;32690 B10368.160;29789 B10368.183;33266 B10368.161;37078 B10368.195;38\
    742 B10368.164;37168 B10368.185;38783 B10368.165;38901 B10368.196;38944 B10368.168;39013 B1036\
    8.187;39104 B10368.169;39495 B10368.197;39586 B10368.172;39677 B10368.189;39782 B10368.173"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08775 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-269993) 33554432, degreeTerms% "08775 1;08778 -\
    1;21871 -1;22782 -1;24809 -1;26805 -1;26441 -1;26874 -1;28218 -1;30798 -1;28152 -1;30550 -1;34\
    870 -1;36837 -1;36793 -1;36886 -1;37892 -1;37948 -1;32214 -1;38167 -1;35009 -1;38208 -1;37078 \
    -1;38742 -1;37168 -1;38783 -1;39170 -1;39248 -1;39326 -1;39417 -1;39495 -1;39586 -1;39677 -1;3\
    9782 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08778 B10368.141;21871 B10368.198;22782 B10368.146;24809 B10368.176;26805 B10368.147;26441 B10\
    368.191;26874 B10368.148;28218 B10368.177;30798 B10368.149;28152 B10368.199;30550 B10368.154;3\
    4870 B10368.180;36837 B10368.155;36793 B10368.193;36886 B10368.156;37892 B10368.181;37948 B103\
    68.157;32214 B10368.200;38167 B10368.162;35009 B10368.184;38208 B10368.163;37078 B10368.195;38\
    742 B10368.164;37168 B10368.185;38783 B10368.165;39170 B10368.201;39248 B10368.170;39326 B1036\
    8.188;39417 B10368.171;39495 B10368.197;39586 B10368.172;39677 B10368.189;39782 B10368.173"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08775 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-2245599) 67108864, degreeTerms% "08775 1;08\
    777 -1;22541 -1;22987 -1;26564 -1;27033 -1;26744 -1;27088 -1;30911 -1;31054 -1;28152 -1;30\
    550 -1;34870 -1;36837 -1;36793 -1;36886 -1;37892 -1;37948 -1;38278 -1;38322 -1;38820 -1;38\
    863 -1;38901 -1;38944 -1;39013 -1;39104 -1;39170 -1;39248 -1;39326 -1;39417 -1;39495 -1;39\
    586 -1;39677 -1;39782 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08777 B10368.141;22541 B10368.202;22987 B10368.150;26564 B10368.178;27033 B10368.207;26744 B10\
    368.192;27088 B10368.152;30911 B10368.179;31054 B10368.153;28152 B10368.199;30550 B10368.154;3\
    4870 B10368.180;36837 B10368.155;36793 B10368.193;36886 B10368.156;37892 B10368.181;37948 B103\
    68.157;38278 B10368.203;38322 B10368.166;38820 B10368.186;38863 B10368.167;38901 B10368.196;38\
    944 B10368.168;39013 B10368.187;39104 B10368.169;39170 B10368.201;39248 B10368.170;39326 B1036\
    8.188;39417 B10368.171;39495 B10368.197;39586 B10368.172;39677 B10368.189;39782 B10368.173"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08775 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-3073507) 67108864, degreeTerms% "08775 1;08\
    776 -1;26500 -1;32103 -1;27659 -1;32300 -1;28520 -1;32690 -1;29789 -1;33266 -1;32214 -1;38\
    167 -1;35009 -1;38208 -1;37078 -1;38742 -1;37168 -1;38783 -1;38278 -1;38322 -1;38820 -1;38\
    863 -1;38901 -1;38944 -1;39013 -1;39104 -1;39170 -1;39248 -1;39326 -1;39417 -1;39495 -1;39\
    586 -1;39677 -1;39782 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08776 B10368.141;26500 B10368.204;32103 B10368.158;27659 B10368.182;32300 B10368.159;28520 B10\
    368.194;32690 B10368.160;29789 B10368.183;33266 B10368.161;32214 B10368.200;38167 B10368.162;3\
    5009 B10368.184;38208 B10368.163;37078 B10368.195;38742 B10368.164;37168 B10368.185;38783 B103\
    68.165;38278 B10368.203;38322 B10368.166;38820 B10368.186;38863 B10368.167;38901 B10368.196;38\
    944 B10368.168;39013 B10368.187;39104 B10368.169;39170 B10368.201;39248 B10368.170;39326 B1036\
    8.188;39417 B10368.171;39495 B10368.197;39586 B10368.172;39677 B10368.189;39782 B10368.173"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08782 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-469277) 16777216, degreeTerms% "08782 1;08\
    788 -1;17805 -1;19580 -1;19638 -1;20974 -1;22786 -1;26807 -1;26875 -1;30799 -1;22983 -1;27\
    032 -1;27087 -1;31053 -1;30553 -1;36838 -1;36887 -1;37949 -1;32109 -1;32307 -1;32695 -1;33\
    274 -1;38173 -1;38214 -1;38746 -1;38789 -1;38321 -1;38862 -1;38943 -1;39105 -1;39249 -1;39\
    418 -1;39587 -1;39783 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08788 B10368.141;17805 B10368.142;19580 B10368.143;19638 B10368.144;20974 B10368.145;22786 B10\
    368.146;26807 B10368.147;26875 B10368.148;30799 B10368.149;22983 B10368.150;27032 B10368.207;2\
    7087 B10368.152;31053 B10368.153;30553 B10368.154;36838 B10368.155;36887 B10368.156;37949 B103\
    68.157;32109 B10368.158;32307 B10368.159;32695 B10368.160;33274 B10368.161;38173 B10368.162;38\
    214 B10368.163;38746 B10368.164;38789 B10368.165;38321 B10368.166;38862 B10368.167;38943 B1036\
    8.168;39105 B10368.169;39249 B10368.170;39418 B10368.171;39587 B10368.172;39783 B10368.173"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08782 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-5150959) 67108864, degreeTerms% "08782 1;0\
    8787 -1;18182 -1;19580 -1;20091 -1;20974 -1;24833 -1;26807 -1;28233 -1;30799 -1;26562 -1;2\
    7032 -1;30910 -1;31053 -1;34877 -1;36838 -1;37893 -1;37949 -1;27672 -1;32307 -1;29796 -1;3\
    3274 -1;35022 -1;38214 -1;37176 -1;38789 -1;38819 -1;38862 -1;39014 -1;39105 -1;39327 -1;3\
    9418 -1;39678 -1;39783 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08787 B10368.141;18182 B10368.174;19580 B10368.143;20091 B10368.175;20974 B10368.145;24833 B10\
    368.176;26807 B10368.147;28233 B10368.177;30799 B10368.149;26562 B10368.178;27032 B10368.207;3\
    0910 B10368.179;31053 B10368.153;34877 B10368.180;36838 B10368.155;37893 B10368.181;37949 B103\
    68.157;27672 B10368.182;32307 B10368.159;29796 B10368.183;33274 B10368.161;35022 B10368.184;38\
    214 B10368.163;37176 B10368.185;38789 B10368.165;38819 B10368.186;38862 B10368.167;39014 B1036\
    8.187;39105 B10368.169;39327 B10368.188;39418 B10368.171;39678 B10368.189;39783 B10368.173"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08782 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-937187) 67108864, degreeTerms% "08782 1;08\
    786 -1;18553 -1;19638 -1;20091 -1;20974 -1;26442 -1;26875 -1;28233 -1;30799 -1;26742 -1;27\
    087 -1;30910 -1;31053 -1;36794 -1;36887 -1;37893 -1;37949 -1;28524 -1;32695 -1;29796 -1;33\
    274 -1;37084 -1;38746 -1;37176 -1;38789 -1;38900 -1;38943 -1;39014 -1;39105 -1;39496 -1;39\
    587 -1;39678 -1;39783 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08786 B10368.141;18553 B10368.190;19638 B10368.144;20091 B10368.175;20974 B10368.145;26442 B10\
    368.191;26875 B10368.148;28233 B10368.177;30799 B10368.149;26742 B10368.192;27087 B10368.152;3\
    0910 B10368.179;31053 B10368.153;36794 B10368.193;36887 B10368.156;37893 B10368.181;37949 B103\
    68.157;28524 B10368.194;32695 B10368.160;29796 B10368.183;33274 B10368.161;37084 B10368.195;38\
    746 B10368.164;37176 B10368.185;38789 B10368.165;38900 B10368.196;38943 B10368.168;39014 B1036\
    8.187;39105 B10368.169;39496 B10368.197;39587 B10368.172;39678 B10368.189;39783 B10368.173"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08782 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-3385407) 67108864, degreeTerms% "08782 1;0\
    8785 -1;21895 -1;22786 -1;24833 -1;26807 -1;26442 -1;26875 -1;28233 -1;30799 -1;28173 -1;3\
    0553 -1;34877 -1;36838 -1;36794 -1;36887 -1;37893 -1;37949 -1;32247 -1;38173 -1;35022 -1;3\
    8214 -1;37084 -1;38746 -1;37176 -1;38789 -1;39171 -1;39249 -1;39327 -1;39418 -1;39496 -1;3\
    9587 -1;39678 -1;39783 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08785 B10368.141;21895 B10368.198;22786 B10368.146;24833 B10368.176;26807 B10368.147;26442 B10\
    368.191;26875 B10368.148;28233 B10368.177;30799 B10368.149;28173 B10368.199;30553 B10368.154;3\
    4877 B10368.180;36838 B10368.155;36794 B10368.193;36887 B10368.156;37893 B10368.181;37949 B103\
    68.157;32247 B10368.200;38173 B10368.162;35022 B10368.184;38214 B10368.163;37084 B10368.195;38\
    746 B10368.164;37176 B10368.185;38789 B10368.165;39171 B10368.201;39249 B10368.170;39327 B1036\
    8.188;39418 B10368.171;39496 B10368.197;39587 B10368.172;39678 B10368.189;39783 B10368.173"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08782 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-22087) 2097152, degreeTerms% "08782 1;0878\
    4 -1;22527 -1;22983 -1;26562 -1;27032 -1;26742 -1;27087 -1;30910 -1;31053 -1;28173 -1;3055\
    3 -1;34877 -1;36838 -1;36794 -1;36887 -1;37893 -1;37949 -1;38259 -1;38321 -1;38819 -1;3886\
    2 -1;38900 -1;38943 -1;39014 -1;39105 -1;39171 -1;39249 -1;39327 -1;39418 -1;39496 -1;3958\
    7 -1;39678 -1;39783 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08784 B10368.141;22527 B10368.230;22983 B10368.150;26562 B10368.178;27032 B10368.207;26742 B10\
    368.192;27087 B10368.152;30910 B10368.179;31053 B10368.153;28173 B10368.199;30553 B10368.154;3\
    4877 B10368.180;36838 B10368.155;36794 B10368.193;36887 B10368.156;37893 B10368.181;37949 B103\
    68.157;38259 B10368.216;38321 B10368.166;38819 B10368.186;38862 B10368.167;38900 B10368.196;38\
    943 B10368.168;39014 B10368.187;39105 B10368.169;39171 B10368.201;39249 B10368.170;39327 B1036\
    8.188;39418 B10368.171;39496 B10368.197;39587 B10368.172;39678 B10368.189;39783 B10368.173"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08782 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-2887747) 33554432, degreeTerms% "08782 1;0\
    8783 -1;26502 -1;32109 -1;27672 -1;32307 -1;28524 -1;32695 -1;29796 -1;33274 -1;32247 -1;3\
    8173 -1;35022 -1;38214 -1;37084 -1;38746 -1;37176 -1;38789 -1;38259 -1;38321 -1;38819 -1;3\
    8862 -1;38900 -1;38943 -1;39014 -1;39105 -1;39171 -1;39249 -1;39327 -1;39418 -1;39496 -1;3\
    9587 -1;39678 -1;39783 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08783 B10368.141;26502 B10368.204;32109 B10368.158;27672 B10368.182;32307 B10368.159;28524 B10\
    368.194;32695 B10368.160;29796 B10368.183;33274 B10368.161;32247 B10368.200;38173 B10368.162;3\
    5022 B10368.184;38214 B10368.163;37084 B10368.195;38746 B10368.164;37176 B10368.185;38789 B103\
    68.165;38259 B10368.216;38321 B10368.166;38819 B10368.186;38862 B10368.167;38900 B10368.196;38\
    943 B10368.168;39014 B10368.187;39105 B10368.169;39171 B10368.201;39249 B10368.170;39327 B1036\
    8.188;39418 B10368.171;39496 B10368.197;39587 B10368.172;39678 B10368.189;39783 B10368.173"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10544
end
end

/- ENReplay.Batches.Degree.B0165 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows10560


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08789 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-4305575) 67108864, degreeTerms% "08789 1;08\
    795 -1;17806 -1;19582 -1;19634 -1;20975 -1;22783 -1;26808 -1;26871 -1;30800 -1;22988 -1;27\
    035 -1;27086 -1;31057 -1;30551 -1;36840 -1;36884 -1;37950 -1;32114 -1;32313 -1;32669 -1;33\
    287 -1;38174 -1;38219 -1;38740 -1;38793 -1;38324 -1;38865 -1;38942 -1;39106 -1;39250 -1;39\
    419 -1;39588 -1;39784 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08795 B10560.0;17806 B10560.1;19582 B10560.2;19634 B10560.3;20975 B10560.4;22783 B10560.5;2680\
    8 B10560.6;26871 B10560.7;30800 B10560.8;22988 B10560.9;27035 B10560.10;27086 B10560.11;31057 \
    B10560.12;30551 B10560.13;36840 B10560.14;36884 B10560.15;37950 B10560.16;32114 B10560.17;3231\
    3 B10560.18;32669 B10560.19;33287 B10560.20;38174 B10560.21;38219 B10560.22;38740 B10560.23;38\
    793 B10560.24;38324 B10560.25;38865 B10560.26;38942 B10560.27;39106 B10560.28;39250 B10560.29;\
    39419 B10560.30;39588 B10560.31;39784 B10560.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08789 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-6665113) 67108864, degreeTerms% "08789 1;08\
    794 -1;18195 -1;19582 -1;20095 -1;20975 -1;24848 -1;26808 -1;28239 -1;30800 -1;26568 -1;27\
    035 -1;30913 -1;31057 -1;34900 -1;36840 -1;37895 -1;37950 -1;27677 -1;32313 -1;29807 -1;33\
    287 -1;35034 -1;38219 -1;37189 -1;38793 -1;38822 -1;38865 -1;39015 -1;39106 -1;39328 -1;39\
    419 -1;39679 -1;39784 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08794 B10560.0;18195 B10560.33;19582 B10560.2;20095 B10560.34;20975 B10560.4;24848 B10560\
      .35;26808 B10560.6;28239 B10560.36;30800 B10560.8;26568 B10560.37;27035 B10560.10;30913 \
      B10560.38;31057 B10560.12;34900 B10560.39;36840 B10560.14;37895 B10560.40;37950 B10560.1\
      6;27677 B10560.41;32313 B10560.18;29807 B10560.42;33287 B10560.20;35034 B10560.43;38219 \
      B10560.22;37189 B10560.44;38793 B10560.24;38822 B10560.45;38865 B10560.26;39015 B10560.4\
      6;39106 B10560.28;39328 B10560.47;39419 B10560.30;39679 B10560.48;39784 B10560.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08789 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1890981) 33554432, degreeTerms% "08789 1;08\
    793 -1;18526 -1;19634 -1;20095 -1;20975 -1;26439 -1;26871 -1;28239 -1;30800 -1;26740 -1;27\
    086 -1;30913 -1;31057 -1;36791 -1;36884 -1;37895 -1;37950 -1;28494 -1;32669 -1;29807 -1;33\
    287 -1;37076 -1;38740 -1;37189 -1;38793 -1;38899 -1;38942 -1;39015 -1;39106 -1;39497 -1;39\
    588 -1;39679 -1;39784 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08793 B10560.0;18526 B10560.49;19634 B10560.3;20095 B10560.34;20975 B10560.4;26439 B10560\
      .50;26871 B10560.7;28239 B10560.36;30800 B10560.8;26740 B10560.51;27086 B10560.11;30913 \
      B10560.38;31057 B10560.12;36791 B10560.52;36884 B10560.15;37895 B10560.40;37950 B10560.1\
      6;28494 B10560.53;32669 B10560.19;29807 B10560.42;33287 B10560.20;37076 B10560.54;38740 \
      B10560.23;37189 B10560.44;38793 B10560.24;38899 B10560.55;38942 B10560.27;39015 B10560.4\
      6;39106 B10560.28;39497 B10560.56;39588 B10560.31;39679 B10560.48;39784 B10560.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08789 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-3498649) 33554432, degreeTerms% "08789 1;08\
    792 -1;21878 -1;22783 -1;24848 -1;26808 -1;26439 -1;26871 -1;28239 -1;30800 -1;28160 -1;30\
    551 -1;34900 -1;36840 -1;36791 -1;36884 -1;37895 -1;37950 -1;32223 -1;38174 -1;35034 -1;38\
    219 -1;37076 -1;38740 -1;37189 -1;38793 -1;39172 -1;39250 -1;39328 -1;39419 -1;39497 -1;39\
    588 -1;39679 -1;39784 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08792 B10560.0;21878 B10560.57;22783 B10560.5;24848 B10560.35;26808 B10560.6;26439 B10560\
      .50;26871 B10560.7;28239 B10560.36;30800 B10560.8;28160 B10560.58;30551 B10560.13;34900 \
      B10560.39;36840 B10560.14;36791 B10560.52;36884 B10560.15;37895 B10560.40;37950 B10560.1\
      6;32223 B10560.59;38174 B10560.21;35034 B10560.43;38219 B10560.22;37076 B10560.54;38740 \
      B10560.23;37189 B10560.44;38793 B10560.24;39172 B10560.60;39250 B10560.29;39328 B10560.4\
      7;39419 B10560.30;39497 B10560.56;39588 B10560.31;39679 B10560.48;39784 B10560.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08789 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-3425867) 67108864, degreeTerms% "08789 1;08\
    791 -1;22542 -1;22988 -1;26568 -1;27035 -1;26740 -1;27086 -1;30913 -1;31057 -1;28160 -1;30\
    551 -1;34900 -1;36840 -1;36791 -1;36884 -1;37895 -1;37950 -1;38279 -1;38324 -1;38822 -1;38\
    865 -1;38899 -1;38942 -1;39015 -1;39106 -1;39172 -1;39250 -1;39328 -1;39419 -1;39497 -1;39\
    588 -1;39679 -1;39784 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08791 B10560.0;22542 B10560.61;22988 B10560.9;26568 B10560.37;27035 B10560.10;26740 B10560.51;\
    27086 B10560.11;30913 B10560.38;31057 B10560.12;28160 B10560.58;30551 B10560.13;34900 B10560.3\
    9;36840 B10560.14;36791 B10560.52;36884 B10560.15;37895 B10560.40;37950 B10560.16;38279 B10560\
    .62;38324 B10560.25;38822 B10560.45;38865 B10560.26;38899 B10560.55;38942 B10560.27;39015 B105\
    60.46;39106 B10560.28;39172 B10560.60;39250 B10560.29;39328 B10560.47;39419 B10560.30;39497 B1\
    0560.56;39588 B10560.31;39679 B10560.48;39784 B10560.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08789 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1536977) 8388608, degreeTerms% "08789 1;08790 -\
    1;26503 -1;32114 -1;27677 -1;32313 -1;28494 -1;32669 -1;29807 -1;33287 -1;32223 -1;38174 -1;35\
    034 -1;38219 -1;37076 -1;38740 -1;37189 -1;38793 -1;38279 -1;38324 -1;38822 -1;38865 -1;38899 \
    -1;38942 -1;39015 -1;39106 -1;39172 -1;39250 -1;39328 -1;39419 -1;39497 -1;39588 -1;39679 -1;3\
    9784 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08790 B10560.0;26503 B10560.63;32114 B10560.17;27677 B10560.41;32313 B10560.18;28494 B105\
      60.53;32669 B10560.19;29807 B10560.42;33287 B10560.20;32223 B10560.59;38174 B10560.21;35\
      034 B10560.43;38219 B10560.22;37076 B10560.54;38740 B10560.23;37189 B10560.44;38793 B105\
      60.24;38279 B10560.62;38324 B10560.25;38822 B10560.45;38865 B10560.26;38899 B10560.55;38\
      942 B10560.27;39015 B10560.46;39106 B10560.28;39172 B10560.60;39250 B10560.29;39328 B105\
      60.47;39419 B10560.30;39497 B10560.56;39588 B10560.31;39679 B10560.48;39784 B10560.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08796 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-4868625) 67108864, degreeTerms% "08796 1;08\
    802 -1;17807 -1;19583 -1;19635 -1;20976 -1;22787 -1;26809 -1;26873 -1;30801 -1;22984 -1;27\
    034 -1;27084 -1;31056 -1;30554 -1;36841 -1;36885 -1;37951 -1;32118 -1;32318 -1;32677 -1;33\
    292 -1;38175 -1;38223 -1;38745 -1;38795 -1;38323 -1;38864 -1;38941 -1;39107 -1;39251 -1;39\
    420 -1;39589 -1;39785 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08802 B10560.0;17807 B10560.1;19583 B10560.2;19635 B10560.3;20976 B10560.4;22787 B10560.5;2680\
    9 B10560.6;26873 B10560.7;30801 B10560.8;22984 B10560.9;27034 B10560.10;27084 B10560.11;31056 \
    B10560.12;30554 B10560.13;36841 B10560.14;36885 B10560.15;37951 B10560.16;32118 B10560.17;3231\
    8 B10560.18;32677 B10560.19;33292 B10560.20;38175 B10560.21;38223 B10560.22;38745 B10560.23;38\
    795 B10560.64;38323 B10560.25;38864 B10560.26;38941 B10560.27;39107 B10560.28;39251 B10560.29;\
    39420 B10560.30;39589 B10560.31;39785 B10560.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08796 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-120039) 1048576, degreeTerms% "08796 1;0880\
    1 -1;18196 -1;19583 -1;20099 -1;20976 -1;24854 -1;26809 -1;28248 -1;30801 -1;26566 -1;2703\
    4 -1;30912 -1;31056 -1;34903 -1;36841 -1;37896 -1;37951 -1;27681 -1;32318 -1;29811 -1;3329\
    2 -1;35043 -1;38223 -1;37194 -1;38795 -1;38821 -1;38864 -1;39016 -1;39107 -1;39329 -1;3942\
    0 -1;39680 -1;39785 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08801 B10560.0;18196 B10560.33;19583 B10560.2;20099 B10560.34;20976 B10560.4;24854 B10560\
      .35;26809 B10560.6;28248 B10560.36;30801 B10560.8;26566 B10560.37;27034 B10560.10;30912 \
      B10560.38;31056 B10560.12;34903 B10560.39;36841 B10560.14;37896 B10560.40;37951 B10560.1\
      6;27681 B10560.41;32318 B10560.18;29811 B10560.42;33292 B10560.20;35043 B10560.43;38223 \
      B10560.22;37194 B10560.44;38795 B10560.64;38821 B10560.45;38864 B10560.26;39016 B10560.4\
      6;39107 B10560.28;39329 B10560.47;39420 B10560.30;39680 B10560.48;39785 B10560.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08796 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-3523111) 67108864, degreeTerms% "08796 1;08\
    800 -1;18533 -1;19635 -1;20099 -1;20976 -1;26440 -1;26873 -1;28248 -1;30801 -1;26738 -1;27\
    084 -1;30912 -1;31056 -1;36792 -1;36885 -1;37896 -1;37951 -1;28509 -1;32677 -1;29811 -1;33\
    292 -1;37082 -1;38745 -1;37194 -1;38795 -1;38898 -1;38941 -1;39016 -1;39107 -1;39498 -1;39\
    589 -1;39680 -1;39785 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08800 B10560.0;18533 B10560.49;19635 B10560.3;20099 B10560.34;20976 B10560.4;26440 B10560\
      .50;26873 B10560.7;28248 B10560.36;30801 B10560.8;26738 B10560.51;27084 B10560.11;30912 \
      B10560.38;31056 B10560.12;36792 B10560.52;36885 B10560.15;37896 B10560.40;37951 B10560.1\
      6;28509 B10560.53;32677 B10560.19;29811 B10560.42;33292 B10560.20;37082 B10560.54;38745 \
      B10560.23;37194 B10560.44;38795 B10560.64;38898 B10560.55;38941 B10560.27;39016 B10560.4\
      6;39107 B10560.28;39498 B10560.56;39589 B10560.31;39680 B10560.48;39785 B10560.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08796 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-2355467) 33554432, degreeTerms% "08796 1;08\
    799 -1;21896 -1;22787 -1;24854 -1;26809 -1;26440 -1;26873 -1;28248 -1;30801 -1;28178 -1;30\
    554 -1;34903 -1;36841 -1;36792 -1;36885 -1;37896 -1;37951 -1;32249 -1;38175 -1;35043 -1;38\
    223 -1;37082 -1;38745 -1;37194 -1;38795 -1;39173 -1;39251 -1;39329 -1;39420 -1;39498 -1;39\
    589 -1;39680 -1;39785 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08799 B10560.0;21896 B10560.57;22787 B10560.5;24854 B10560.35;26809 B10560.6;26440 B10560\
      .50;26873 B10560.7;28248 B10560.36;30801 B10560.8;28178 B10560.58;30554 B10560.13;34903 \
      B10560.39;36841 B10560.14;36792 B10560.52;36885 B10560.15;37896 B10560.40;37951 B10560.1\
      6;32249 B10560.59;38175 B10560.21;35043 B10560.43;38223 B10560.22;37082 B10560.54;38745 \
      B10560.23;37194 B10560.44;38795 B10560.64;39173 B10560.60;39251 B10560.29;39329 B10560.4\
      7;39420 B10560.30;39498 B10560.56;39589 B10560.31;39680 B10560.48;39785 B10560.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08796 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-411501) 8388608, degreeTerms% "08796 1;08798 -\
    1;22534 -1;22984 -1;26566 -1;27034 -1;26738 -1;27084 -1;30912 -1;31056 -1;28178 -1;30554 -1;34\
    903 -1;36841 -1;36792 -1;36885 -1;37896 -1;37951 -1;38268 -1;38323 -1;38821 -1;38864 -1;38898 \
    -1;38941 -1;39016 -1;39107 -1;39173 -1;39251 -1;39329 -1;39420 -1;39498 -1;39589 -1;39680 -1;3\
    9785 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08798 B10560.0;22534 B10560.65;22984 B10560.9;26566 B10560.37;27034 B10560.10;26738 B10560.51;\
    27084 B10560.11;30912 B10560.38;31056 B10560.12;28178 B10560.58;30554 B10560.13;34903 B10560.3\
    9;36841 B10560.14;36792 B10560.52;36885 B10560.15;37896 B10560.40;37951 B10560.16;38268 B10560\
    .66;38323 B10560.25;38821 B10560.45;38864 B10560.26;38898 B10560.55;38941 B10560.27;39016 B105\
    60.46;39107 B10560.28;39173 B10560.60;39251 B10560.29;39329 B10560.47;39420 B10560.30;39498 B1\
    0560.56;39589 B10560.31;39680 B10560.48;39785 B10560.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08796 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-396519) 8388608, degreeTerms% "08796 1;08797 -\
    1;26504 -1;32118 -1;27681 -1;32318 -1;28509 -1;32677 -1;29811 -1;33292 -1;32249 -1;38175 -1;35\
    043 -1;38223 -1;37082 -1;38745 -1;37194 -1;38795 -1;38268 -1;38323 -1;38821 -1;38864 -1;38898 \
    -1;38941 -1;39016 -1;39107 -1;39173 -1;39251 -1;39329 -1;39420 -1;39498 -1;39589 -1;39680 -1;3\
    9785 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08797 B10560.0;26504 B10560.63;32118 B10560.17;27681 B10560.41;32318 B10560.18;28509 B105\
      60.53;32677 B10560.19;29811 B10560.42;33292 B10560.20;32249 B10560.59;38175 B10560.21;35\
      043 B10560.43;38223 B10560.22;37082 B10560.54;38745 B10560.23;37194 B10560.44;38795 B105\
      60.64;38268 B10560.66;38323 B10560.25;38821 B10560.45;38864 B10560.26;38898 B10560.55;38\
      941 B10560.27;39016 B10560.46;39107 B10560.28;39173 B10560.60;39251 B10560.29;39329 B105\
      60.47;39420 B10560.30;39498 B10560.56;39589 B10560.31;39680 B10560.48;39785 B10560.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02788 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-18121) 2097152, degreeTerms% "02788 1;0279\
    0 -1;08809 -1;10055 -1;10415 -1;11259 -1;12589 -1;13141 -1;13625 -1;14053 -1;13605 -1;1460\
    2 -1;14686 -1;14883 -1;14781 -1;14956 -1;15128 -1;15290 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02790 B10560.67;08809 B10560.68;10055 B10560.69;10415 B10560.70;11259 B10560.71;12589 B10560.7\
    2;13141 B10560.73;13625 B10560.74;14053 B10560.75;13605 B10560.76;14602 B10560.77;14686 B10560\
    .78;14883 B10560.79;14781 B10560.80;14956 B10560.81;15128 B10560.82;15290 B10560.83"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02788 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (215193) 67108864, degreeTerms% "02788 1;02802 -\
    1;05689 -1;10055 -1;07869 -1;11259 -1;07912 -1;13141 -1;10728 -1;14053 -1;10113 -1;14602 -1;13\
    190 -1;14883 -1;11341 -1;14956 -1;14103 -1;15290 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02802 B10560.67;05689 B10560.84;07869 B10560.85;07912 B10560.86;10728 B10560.87;10055 B10560.6\
    9;11259 B10560.71;13141 B10560.73;14053 B10560.75;10113 B10560.88;13190 B10560.89;11341 B10560\
    .90;14103 B10560.91;14602 B10560.77;14883 B10560.79;14956 B10560.81;15290 B10560.83"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02788 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1116939) 67108864, degreeTerms% "02788 1;0\
    2797 -1;06406 -1;10415 -1;07869 -1;11259 -1;10218 -1;13625 -1;10728 -1;14053 -1;12647 -1;1\
    4686 -1;13190 -1;14883 -1;13662 -1;15128 -1;14103 -1;15290 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02797 B10560.67;06406 B10560.92;07869 B10560.85;10218 B10560.93;10728 B10560.87;10415 B10560.7\
    0;11259 B10560.71;13625 B10560.74;14053 B10560.75;12647 B10560.94;13190 B10560.89;13662 B10560\
    .95;14103 B10560.91;14686 B10560.78;14883 B10560.79;15128 B10560.82;15290 B10560.83"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02788 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-450883) 67108864, degreeTerms% "02788 1;02793 \
    -1;06587 -1;12589 -1;07912 -1;13141 -1;10218 -1;13625 -1;10728 -1;14053 -1;10657 -1;14781 -1;1\
    1341 -1;14956 -1;13662 -1;15128 -1;14103 -1;15290 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02793 B10560.67;06587 B10560.96;07912 B10560.86;10218 B10560.93;10728 B10560.87;12589 B10560.7\
    2;13141 B10560.73;13625 B10560.74;14053 B10560.75;10657 B10560.97;11341 B10560.90;13662 B10560\
    .95;14103 B10560.91;14781 B10560.80;14956 B10560.81;15128 B10560.82;15290 B10560.83"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10560
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10576


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02788 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-384209) 67108864, degreeTerms% "02788 1;02789 -\
    1;08840 -1;13605 -1;10113 -1;14602 -1;12647 -1;14686 -1;13190 -1;14883 -1;10657 -1;14781 -1;11\
    341 -1;14956 -1;13662 -1;15128 -1;14103 -1;15290 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02789 B10560.67;08840 B10560.98;10113 B10560.88;12647 B10560.94;13190 B10560.89;10657 B10560.9\
    7;11341 B10560.90;13662 B10560.95;14103 B10560.91;13605 B10560.76;14602 B10560.77;14686 B10560\
    .78;14883 B10560.79;14781 B10560.80;14956 B10560.81;15128 B10560.82;15290 B10560.83"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08803 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-246905) 8388608, degreeTerms% "08803 1;0880\
    9 -1;17808 -1;19584 -1;19639 -1;20977 -1;22803 -1;26811 -1;26877 -1;30803 -1;23004 -1;2703\
    6 -1;27090 -1;31059 -1;30584 -1;36850 -1;36888 -1;37958 -1;32082 -1;32265 -1;32642 -1;3322\
    7 -1;38146 -1;38182 -1;38722 -1;38747 -1;38338 -1;38866 -1;38945 -1;39108 -1;39252 -1;3942\
    1 -1;39590 -1;39786 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08809 B10560.0;17808 B10560.1;19584 B10560.2;19639 B10560.3;20977 B10560.4;22803 B10560.5\
      \x3b26811 B10560.6;26877 B10560.7;30803 B10560.8;23004 B10560.9;27036 B10560.10;27090 B1\
      0560.11;31059 B10560.12;30584 B10560.13;36850 B10560.99;36888 B10560.15;37958 B10560.16;\
      32082 B10560.17;32265 B10560.18;32642 B10560.19;33227 B10560.20;38146 B10560.100;38182 B\
      10560.22;38722 B10560.23;38747 B10560.24;38338 B10560.25;38866 B10560.26;38945 B10560.27\
      \x3b39108 B10560.28;39252 B10560.29;39421 B10560.30;39590 B10560.31;39786 B10560.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08803 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1070685) 67108864, degreeTerms% "08803 1;08\
    808 -1;18164 -1;19584 -1;20064 -1;20977 -1;24820 -1;26811 -1;28190 -1;30803 -1;26576 -1;27\
    036 -1;30915 -1;31059 -1;34884 -1;36850 -1;37897 -1;37958 -1;27635 -1;32265 -1;29754 -1;33\
    227 -1;35011 -1;38182 -1;37127 -1;38747 -1;38823 -1;38866 -1;39017 -1;39108 -1;39330 -1;39\
    421 -1;39681 -1;39786 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08808 B10560.0;18164 B10560.33;19584 B10560.2;20064 B10560.34;20977 B10560.4;24820 B10560\
      .35;26811 B10560.6;28190 B10560.36;30803 B10560.8;26576 B10560.37;27036 B10560.10;30915 \
      B10560.38;31059 B10560.12;34884 B10560.39;36850 B10560.99;37897 B10560.40;37958 B10560.1\
      6;27635 B10560.41;32265 B10560.18;29754 B10560.42;33227 B10560.20;35011 B10560.43;38182 \
      B10560.22;37127 B10560.44;38747 B10560.24;38823 B10560.45;38866 B10560.26;39017 B10560.4\
      6;39108 B10560.28;39330 B10560.47;39421 B10560.30;39681 B10560.48;39786 B10560.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08803 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1451549) 67108864, degreeTerms% "08803 1;08\
    807 -1;18512 -1;19639 -1;20064 -1;20977 -1;26443 -1;26877 -1;28190 -1;30803 -1;26752 -1;27\
    090 -1;30915 -1;31059 -1;36796 -1;36888 -1;37897 -1;37958 -1;28478 -1;32642 -1;29754 -1;33\
    227 -1;37055 -1;38722 -1;37127 -1;38747 -1;38902 -1;38945 -1;39017 -1;39108 -1;39499 -1;39\
    590 -1;39681 -1;39786 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08807 B10560.0;18512 B10560.49;19639 B10560.3;20064 B10560.34;20977 B10560.4;26443 B10560.101;\
    26877 B10560.7;28190 B10560.36;30803 B10560.8;26752 B10560.51;27090 B10560.11;30915 B10560.38;\
    31059 B10560.12;36796 B10560.102;36888 B10560.15;37897 B10560.40;37958 B10560.16;28478 B10560.\
    53;32642 B10560.19;29754 B10560.42;33227 B10560.20;37055 B10560.103;38722 B10560.23;37127 B105\
    60.44;38747 B10560.24;38902 B10560.55;38945 B10560.27;39017 B10560.46;39108 B10560.28;39499 B1\
    0560.56;39590 B10560.31;39681 B10560.48;39786 B10560.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08803 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-389835) 67108864, degreeTerms% "08803 1;08806 -\
    1;21897 -1;22803 -1;24820 -1;26811 -1;26443 -1;26877 -1;28190 -1;30803 -1;28189 -1;30584 -1;34\
    884 -1;36850 -1;36796 -1;36888 -1;37897 -1;37958 -1;32255 -1;38146 -1;35011 -1;38182 -1;37055 \
    -1;38722 -1;37127 -1;38747 -1;39174 -1;39252 -1;39330 -1;39421 -1;39499 -1;39590 -1;39681 -1;3\
    9786 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08806 B10560.0;21897 B10560.57;22803 B10560.5;24820 B10560.35;26811 B10560.6;26443 B10560.101;\
    26877 B10560.7;28190 B10560.36;30803 B10560.8;28189 B10560.58;30584 B10560.13;34884 B10560.39;\
    36850 B10560.99;36796 B10560.102;36888 B10560.15;37897 B10560.40;37958 B10560.16;32255 B10560.\
    59;38146 B10560.100;35011 B10560.43;38182 B10560.22;37055 B10560.103;38722 B10560.23;37127 B10\
    560.44;38747 B10560.24;39174 B10560.60;39252 B10560.29;39330 B10560.47;39421 B10560.30;39499 B\
    10560.56;39590 B10560.31;39681 B10560.48;39786 B10560.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08803 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-756575) 67108864, degreeTerms% "08803 1;08805 -\
    1;22543 -1;23004 -1;26576 -1;27036 -1;26752 -1;27090 -1;30915 -1;31059 -1;28189 -1;30584 -1;34\
    884 -1;36850 -1;36796 -1;36888 -1;37897 -1;37958 -1;38283 -1;38338 -1;38823 -1;38866 -1;38902 \
    -1;38945 -1;39017 -1;39108 -1;39174 -1;39252 -1;39330 -1;39421 -1;39499 -1;39590 -1;39681 -1;3\
    9786 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08805 B10560.0;22543 B10560.61;23004 B10560.9;26576 B10560.37;27036 B10560.10;26752 B10560.51;\
    27090 B10560.11;30915 B10560.38;31059 B10560.12;28189 B10560.58;30584 B10560.13;34884 B10560.3\
    9;36850 B10560.99;36796 B10560.102;36888 B10560.15;37897 B10560.40;37958 B10560.16;38283 B1056\
    0.62;38338 B10560.25;38823 B10560.45;38866 B10560.26;38902 B10560.55;38945 B10560.27;39017 B10\
    560.46;39108 B10560.28;39174 B10560.60;39252 B10560.29;39330 B10560.47;39421 B10560.30;39499 B\
    10560.56;39590 B10560.31;39681 B10560.48;39786 B10560.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08803 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1296339) 67108864, degreeTerms% "08803 1;08\
    804 -1;26514 -1;32082 -1;27635 -1;32265 -1;28478 -1;32642 -1;29754 -1;33227 -1;32255 -1;38\
    146 -1;35011 -1;38182 -1;37055 -1;38722 -1;37127 -1;38747 -1;38283 -1;38338 -1;38823 -1;38\
    866 -1;38902 -1;38945 -1;39017 -1;39108 -1;39174 -1;39252 -1;39330 -1;39421 -1;39499 -1;39\
    590 -1;39681 -1;39786 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08804 B10560.0;26514 B10560.63;32082 B10560.17;27635 B10560.41;32265 B10560.18;28478 B105\
      60.53;32642 B10560.19;29754 B10560.42;33227 B10560.20;32255 B10560.59;38146 B10560.100;3\
      5011 B10560.43;38182 B10560.22;37055 B10560.103;38722 B10560.23;37127 B10560.44;38747 B1\
      0560.24;38283 B10560.62;38338 B10560.25;38823 B10560.45;38866 B10560.26;38902 B10560.55;\
      38945 B10560.27;39017 B10560.46;39108 B10560.28;39174 B10560.60;39252 B10560.29;39330 B1\
      0560.47;39421 B10560.30;39499 B10560.56;39590 B10560.31;39681 B10560.48;39786 B10560.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02807 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-50899) 4194304, degreeTerms% "02807 1;02808 -1;\
    08816 -1;10067 -1;10450 -1;11272 -1;12596 -1;13147 -1;13630 -1;14059 -1;13610 -1;14611 -1;1469\
    8 -1;14902 -1;14696 -1;14900 -1;15134 -1;15296 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02808 B10560.67;08816 B10560.98;10067 B10560.88;12596 B10560.94;13147 B10560.104;10450 B10560.\
    97;11272 B10560.90;13630 B10560.95;14059 B10560.91;13610 B10560.76;14611 B10560.77;14696 B1056\
    0.78;14900 B10560.79;14698 B10560.80;14902 B10560.105;15134 B10560.82;15296 B10560.83"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02807 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-268465) 16777216, degreeTerms% "02807 1;02816 -\
    1;05695 -1;10067 -1;07875 -1;11272 -1;07874 -1;13147 -1;10734 -1;14059 -1;10064 -1;14611 -1;13\
    146 -1;14902 -1;11269 -1;14900 -1;14058 -1;15296 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02816 B10560.67;05695 B10560.84;07874 B10560.106;07875 B10560.107;10734 B10560.87;10064 B10560\
    .69;11269 B10560.71;13146 B10560.108;14058 B10560.75;10067 B10560.88;13147 B10560.104;11272 B1\
    0560.90;14059 B10560.91;14611 B10560.77;14900 B10560.79;14902 B10560.105;15296 B10560.83"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02807 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-5549) 2097152, degreeTerms% "02807 1;02811 -1;0\
    6434 -1;10450 -1;07875 -1;11272 -1;10222 -1;13630 -1;10734 -1;14059 -1;12594 -1;14698 -1;1314\
    6 -1;14902 -1;13629 -1;15134 -1;14058 -1;15296 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02811 B10560.67;06434 B10560.96;07875 B10560.107;10222 B10560.93;10734 B10560.87;12594 B10560.\
    72;13146 B10560.108;13629 B10560.74;14058 B10560.75;10450 B10560.97;11272 B10560.90;13630 B105\
    60.95;14059 B10560.91;14698 B10560.80;14902 B10560.105;15134 B10560.82;15296 B10560.83"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02807 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-273259) 67108864, degreeTerms% "02807 1;02812 \
    -1;06433 -1;12596 -1;07874 -1;13147 -1;10222 -1;13630 -1;10734 -1;14059 -1;10447 -1;14696 -1;1\
    1269 -1;14900 -1;13629 -1;15134 -1;14058 -1;15296 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02812 B10560.109;06433 B10560.92;07874 B10560.106;10222 B10560.93;10734 B10560.87;10447 B10560\
    .70;11269 B10560.71;13629 B10560.74;14058 B10560.75;12596 B10560.94;13147 B10560.104;13630 B10\
    560.95;14059 B10560.91;14696 B10560.78;14900 B10560.79;15134 B10560.82;15296 B10560.83"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02807 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-244525) 16777216, degreeTerms% "02807 1;02809 \
    -1;08812 -1;13610 -1;10064 -1;14611 -1;12594 -1;14698 -1;13146 -1;14902 -1;10447 -1;14696 -1;1\
    1269 -1;14900 -1;13629 -1;15134 -1;14058 -1;15296 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02809 B10560.109;08812 B10560.68;10064 B10560.69;10447 B10560.70;11269 B10560.71;12594 B10560.\
    72;13146 B10560.108;13629 B10560.74;14058 B10560.75;13610 B10560.76;14611 B10560.77;14696 B105\
    60.78;14900 B10560.79;14698 B10560.80;14902 B10560.105;15134 B10560.82;15296 B10560.83"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08810 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-736521) 33554432, degreeTerms% "08810 1;08\
    816 -1;17809 -1;19585 -1;19643 -1;20978 -1;22791 -1;26812 -1;26881 -1;30804 -1;23005 -1;27\
    039 -1;27095 -1;31062 -1;30563 -1;36845 -1;36892 -1;37959 -1;32084 -1;32268 -1;32647 -1;33\
    230 -1;38148 -1;38184 -1;38724 -1;38750 -1;38340 -1;38867 -1;38946 -1;39109 -1;39253 -1;39\
    422 -1;39591 -1;39787 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08816 B10560.0;17809 B10560.1;19585 B10560.2;19643 B10560.3;20978 B10560.4;22791 B10560.5;2681\
    2 B10560.6;26881 B10560.7;30804 B10560.8;23005 B10560.9;27039 B10560.10;27095 B10560.11;31062 \
    B10560.12;30563 B10560.13;36845 B10560.14;36892 B10560.15;37959 B10560.16;32084 B10560.17;3226\
    8 B10560.18;32647 B10560.19;33230 B10560.20;38148 B10560.100;38184 B10560.22;38724 B10560.110;\
    38750 B10560.24;38340 B10560.25;38867 B10560.111;38946 B10560.112;39109 B10560.28;39253 B10560\
    .29;39422 B10560.30;39591 B10560.31;39787 B10560.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08810 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (187343) 33554432, degreeTerms% "08810 1;08815 -\
    1;18165 -1;19585 -1;20066 -1;20978 -1;24803 -1;26812 -1;28192 -1;30804 -1;26577 -1;27039 -1;30\
    917 -1;31062 -1;34866 -1;36845 -1;37899 -1;37959 -1;27637 -1;32268 -1;29757 -1;33230 -1;35004 \
    -1;38184 -1;37130 -1;38750 -1;38824 -1;38867 -1;39018 -1;39109 -1;39331 -1;39422 -1;39682 -1;3\
    9787 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08815 B10560.0;18165 B10560.33;19585 B10560.2;20066 B10560.34;20978 B10560.4;24803 B10560\
      .35;26812 B10560.6;28192 B10560.36;30804 B10560.8;26577 B10560.37;27039 B10560.10;30917 \
      B10560.38;31062 B10560.12;34866 B10560.39;36845 B10560.14;37899 B10560.40;37959 B10560.1\
      6;27637 B10560.41;32268 B10560.18;29757 B10560.42;33230 B10560.20;35004 B10560.43;38184 \
      B10560.22;37130 B10560.44;38750 B10560.24;38824 B10560.113;38867 B10560.111;39018 B10560\
      .46;39109 B10560.28;39331 B10560.47;39422 B10560.30;39682 B10560.48;39787 B10560.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08810 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-409247) 33554432, degreeTerms% "08810 1;08\
    814 -1;18519 -1;19643 -1;20066 -1;20978 -1;26447 -1;26881 -1;28192 -1;30804 -1;26757 -1;27\
    095 -1;30917 -1;31062 -1;36800 -1;36892 -1;37899 -1;37959 -1;28483 -1;32647 -1;29757 -1;33\
    230 -1;37057 -1;38724 -1;37130 -1;38750 -1;38903 -1;38946 -1;39018 -1;39109 -1;39500 -1;39\
    591 -1;39682 -1;39787 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08814 B10560.0;18519 B10560.49;19643 B10560.3;20066 B10560.34;20978 B10560.4;26447 B10560.101;\
    26881 B10560.7;28192 B10560.36;30804 B10560.8;26757 B10560.51;27095 B10560.11;30917 B10560.38;\
    31062 B10560.12;36800 B10560.102;36892 B10560.15;37899 B10560.40;37959 B10560.16;28483 B10560.\
    53;32647 B10560.19;29757 B10560.42;33230 B10560.20;37057 B10560.103;38724 B10560.110;37130 B10\
    560.44;38750 B10560.24;38903 B10560.114;38946 B10560.112;39018 B10560.46;39109 B10560.28;3950\
    0 B10560.56;39591 B10560.31;39682 B10560.48;39787 B10560.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08810 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-25213) 67108864, degreeTerms% "08810 1;08813 -\
    1;21872 -1;22791 -1;24803 -1;26812 -1;26447 -1;26881 -1;28192 -1;30804 -1;28153 -1;30563 -1;34\
    866 -1;36845 -1;36800 -1;36892 -1;37899 -1;37959 -1;32216 -1;38148 -1;35004 -1;38184 -1;37057 \
    -1;38724 -1;37130 -1;38750 -1;39175 -1;39253 -1;39331 -1;39422 -1;39500 -1;39591 -1;39682 -1;3\
    9787 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08813 B10560.0;21872 B10560.57;22791 B10560.5;24803 B10560.35;26812 B10560.6;26447 B10560.101;\
    26881 B10560.7;28192 B10560.36;30804 B10560.8;28153 B10560.58;30563 B10560.13;34866 B10560.39;\
    36845 B10560.14;36800 B10560.102;36892 B10560.15;37899 B10560.40;37959 B10560.16;32216 B10560.\
    59;38148 B10560.100;35004 B10560.43;38184 B10560.22;37057 B10560.103;38724 B10560.110;37130 B1\
    0560.44;38750 B10560.24;39175 B10560.60;39253 B10560.29;39331 B10560.47;39422 B10560.30;39500 \
    B10560.56;39591 B10560.31;39682 B10560.48;39787 B10560.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10576
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10592


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08810 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-41921) 8388608, degreeTerms% "08810 1;0881\
    2 -1;22544 -1;23005 -1;26577 -1;27039 -1;26757 -1;27095 -1;30917 -1;31062 -1;28153 -1;3056\
    3 -1;34866 -1;36845 -1;36800 -1;36892 -1;37899 -1;37959 -1;38284 -1;38340 -1;38824 -1;3886\
    7 -1;38903 -1;38946 -1;39018 -1;39109 -1;39175 -1;39253 -1;39331 -1;39422 -1;39500 -1;3959\
    1 -1;39682 -1;39787 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08812 B10560.0;22544 B10560.61;23005 B10560.9;26577 B10560.37;27039 B10560.10;26757 B10560.51;\
    27095 B10560.11;30917 B10560.38;31062 B10560.12;28153 B10560.58;30563 B10560.13;34866 B10560.3\
    9;36845 B10560.14;36800 B10560.102;36892 B10560.15;37899 B10560.40;37959 B10560.16;38284 B1056\
    0.66;38340 B10560.25;38824 B10560.113;38867 B10560.111;38903 B10560.114;38946 B10560.112;3901\
    8 B10560.46;39109 B10560.28;39175 B10560.60;39253 B10560.29;39331 B10560.47;39422 B10560.30;39\
    500 B10560.56;39591 B10560.31;39682 B10560.48;39787 B10560.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08810 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2309209) 67108864, degreeTerms% "08810 1;08\
    811 -1;26515 -1;32084 -1;27637 -1;32268 -1;28483 -1;32647 -1;29757 -1;33230 -1;32216 -1;38\
    148 -1;35004 -1;38184 -1;37057 -1;38724 -1;37130 -1;38750 -1;38284 -1;38340 -1;38824 -1;38\
    867 -1;38903 -1;38946 -1;39018 -1;39109 -1;39175 -1;39253 -1;39331 -1;39422 -1;39500 -1;39\
    591 -1;39682 -1;39787 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08811 B10560.0;26515 B10560.63;32084 B10560.17;27637 B10560.41;32268 B10560.18;28483 B105\
      60.53;32647 B10560.19;29757 B10560.42;33230 B10560.20;32216 B10560.59;38148 B10560.100;3\
      5004 B10560.43;38184 B10560.22;37057 B10560.103;38724 B10560.110;37130 B10560.44;38750 B\
      10560.24;38284 B10560.66;38340 B10560.25;38824 B10560.113;38867 B10560.111;38903 B10560.\
      114;38946 B10560.112;39018 B10560.46;39109 B10560.28;39175 B10560.60;39253 B10560.29;393\
      31 B10560.47;39422 B10560.30;39500 B10560.56;39591 B10560.31;39682 B10560.48;39787 B1056\
      0.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02843 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1522903) 67108864, degreeTerms% "02843 1;02845 \
    -1;08823 -1;10081 -1;10457 -1;11278 -1;12610 -1;13160 -1;13644 -1;14072 -1;13510 -1;14613 -1;1\
    4705 -1;14909 -1;14728 -1;14963 -1;15147 -1;15309 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02845 B10560.67;08823 B10560.68;10081 B10560.69;10457 B10560.70;11278 B10560.71;12610 B10560.7\
    2;13160 B10560.73;13644 B10560.74;14072 B10560.75;13510 B10560.115;14613 B10560.116;14705 B105\
    60.78;14909 B10560.79;14728 B10560.80;14963 B10560.105;15147 B10560.82;15309 B10560.83"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02843 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-149955) 16777216, degreeTerms% "02843 1;02857 -\
    1;05708 -1;10081 -1;07888 -1;11278 -1;07918 -1;13160 -1;10754 -1;14072 -1;10065 -1;14613 -1;13\
    196 -1;14909 -1;11308 -1;14963 -1;14116 -1;15309 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02857 B10560.67;05708 B10560.84;07888 B10560.85;07918 B10560.86;10754 B10560.87;10081 B10560.6\
    9;11278 B10560.71;13160 B10560.73;14072 B10560.75;10065 B10560.117;13196 B10560.89;11308 B1056\
    0.90;14116 B10560.91;14613 B10560.116;14909 B10560.79;14963 B10560.105;15309 B10560.83"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02843 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-86353) 33554432, degreeTerms% "02843 1;0285\
    2 -1;06448 -1;10457 -1;07888 -1;11278 -1;10235 -1;13644 -1;10754 -1;14072 -1;12651 -1;1470\
    5 -1;13196 -1;14909 -1;13669 -1;15147 -1;14116 -1;15309 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02852 B10560.67;06448 B10560.92;07888 B10560.85;10235 B10560.93;10754 B10560.87;10457 B10560.7\
    0;11278 B10560.71;13644 B10560.74;14072 B10560.75;12651 B10560.94;13196 B10560.89;13669 B10560\
    .95;14116 B10560.91;14705 B10560.78;14909 B10560.79;15147 B10560.82;15309 B10560.83"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02843 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-643261) 8388608, degreeTerms% "02843 1;0284\
    8 -1;06594 -1;12610 -1;07918 -1;13160 -1;10235 -1;13644 -1;10754 -1;14072 -1;10629 -1;1472\
    8 -1;11308 -1;14963 -1;13669 -1;15147 -1;14116 -1;15309 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02848 B10560.67;06594 B10560.96;07918 B10560.86;10235 B10560.93;10754 B10560.87;12610 B10560.7\
    2;13160 B10560.73;13644 B10560.74;14072 B10560.75;10629 B10560.97;11308 B10560.90;13669 B10560\
    .95;14116 B10560.91;14728 B10560.80;14963 B10560.105;15147 B10560.82;15309 B10560.83"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02843 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-116533) 33554432, degreeTerms% "02843 1;02844 -\
    1;08686 -1;13510 -1;10065 -1;14613 -1;12651 -1;14705 -1;13196 -1;14909 -1;10629 -1;14728 -1;11\
    308 -1;14963 -1;13669 -1;15147 -1;14116 -1;15309 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02844 B10560.67;08686 B10560.98;10065 B10560.117;12651 B10560.94;13196 B10560.89;10629 B10560.\
    97;11308 B10560.90;13669 B10560.95;14116 B10560.91;13510 B10560.115;14613 B10560.116;14705 B10\
    560.78;14909 B10560.79;14728 B10560.80;14963 B10560.105;15147 B10560.82;15309 B10560.83"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08817 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-541905) 67108864, degreeTerms% "08817 1;08823 -\
    1;17810 -1;19586 -1;19644 -1;20979 -1;22804 -1;26814 -1;26882 -1;30805 -1;22992 -1;27037 -1;27\
    094 -1;31061 -1;30578 -1;36851 -1;36893 -1;37960 -1;32085 -1;32269 -1;32648 -1;33231 -1;38149 \
    -1;38185 -1;38725 -1;38751 -1;38339 -1;38867 -1;38947 -1;39110 -1;39254 -1;39423 -1;39592 -1;3\
    9788 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08823 B10560.0;17810 B10560.1;19586 B10560.2;19644 B10560.3;20979 B10560.4;22804 B10560.5;2681\
    4 B10560.6;26882 B10560.7;30805 B10560.8;22992 B10560.9;27037 B10560.10;27094 B10560.11;31061 \
    B10560.12;30578 B10560.13;36851 B10560.14;36893 B10560.15;37960 B10560.16;32085 B10560.17;3226\
    9 B10560.18;32648 B10560.19;33231 B10560.20;38149 B10560.100;38185 B10560.22;38725 B10560.110;\
    38751 B10560.24;38339 B10560.25;38867 B10560.26;38947 B10560.112;39110 B10560.28;39254 B10560.\
    29;39423 B10560.30;39592 B10560.31;39788 B10560.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08817 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-496215) 67108864, degreeTerms% "08817 1;08822 -\
    1;18166 -1;19586 -1;20067 -1;20979 -1;24821 -1;26814 -1;28194 -1;30805 -1;26570 -1;27037 -1;30\
    916 -1;31061 -1;34873 -1;36851 -1;37900 -1;37960 -1;27639 -1;32269 -1;29758 -1;33231 -1;35012 \
    -1;38185 -1;37131 -1;38751 -1;38824 -1;38867 -1;39019 -1;39110 -1;39332 -1;39423 -1;39683 -1;3\
    9788 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08822 B10560.0;18166 B10560.33;19586 B10560.2;20067 B10560.34;20979 B10560.4;24821 B10560\
      .35;26814 B10560.6;28194 B10560.36;30805 B10560.8;26570 B10560.37;27037 B10560.10;30916 \
      B10560.38;31061 B10560.12;34873 B10560.39;36851 B10560.14;37900 B10560.40;37960 B10560.1\
      6;27639 B10560.41;32269 B10560.18;29758 B10560.42;33231 B10560.20;35012 B10560.43;38185 \
      B10560.22;37131 B10560.44;38751 B10560.24;38824 B10560.45;38867 B10560.26;39019 B10560.4\
      6;39110 B10560.28;39332 B10560.47;39423 B10560.30;39683 B10560.48;39788 B10560.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08817 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-2264881) 67108864, degreeTerms% "08817 1;08\
    821 -1;18520 -1;19644 -1;20067 -1;20979 -1;26448 -1;26882 -1;28194 -1;30805 -1;26755 -1;27\
    094 -1;30916 -1;31061 -1;36801 -1;36893 -1;37900 -1;37960 -1;28484 -1;32648 -1;29758 -1;33\
    231 -1;37058 -1;38725 -1;37131 -1;38751 -1;38904 -1;38947 -1;39019 -1;39110 -1;39501 -1;39\
    592 -1;39683 -1;39788 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08821 B10560.0;18520 B10560.49;19644 B10560.3;20067 B10560.34;20979 B10560.4;26448 B10560.101;\
    26882 B10560.7;28194 B10560.36;30805 B10560.8;26755 B10560.51;27094 B10560.11;30916 B10560.38;\
    31061 B10560.12;36801 B10560.102;36893 B10560.15;37900 B10560.40;37960 B10560.16;28484 B10560.\
    53;32648 B10560.19;29758 B10560.42;33231 B10560.20;37058 B10560.103;38725 B10560.110;37131 B10\
    560.44;38751 B10560.24;38904 B10560.114;38947 B10560.112;39019 B10560.46;39110 B10560.28;3950\
    1 B10560.56;39592 B10560.31;39683 B10560.48;39788 B10560.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08817 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-3223587) 67108864, degreeTerms% "08817 1;0\
    8820 -1;21898 -1;22804 -1;24821 -1;26814 -1;26448 -1;26882 -1;28194 -1;30805 -1;28174 -1;3\
    0578 -1;34873 -1;36851 -1;36801 -1;36893 -1;37900 -1;37960 -1;32256 -1;38149 -1;35012 -1;3\
    8185 -1;37058 -1;38725 -1;37131 -1;38751 -1;39176 -1;39254 -1;39332 -1;39423 -1;39501 -1;3\
    9592 -1;39683 -1;39788 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08820 B10560.0;21898 B10560.57;22804 B10560.5;24821 B10560.35;26814 B10560.6;26448 B10560.101;\
    26882 B10560.7;28194 B10560.36;30805 B10560.8;28174 B10560.58;30578 B10560.13;34873 B10560.39;\
    36851 B10560.14;36801 B10560.102;36893 B10560.15;37900 B10560.40;37960 B10560.16;32256 B10560.\
    59;38149 B10560.100;35012 B10560.43;38185 B10560.22;37058 B10560.103;38725 B10560.110;37131 B1\
    0560.44;38751 B10560.24;39176 B10560.60;39254 B10560.29;39332 B10560.47;39423 B10560.30;39501 \
    B10560.56;39592 B10560.31;39683 B10560.48;39788 B10560.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08817 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-794445) 67108864, degreeTerms% "08817 1;08\
    819 -1;22529 -1;22992 -1;26570 -1;27037 -1;26755 -1;27094 -1;30916 -1;31061 -1;28174 -1;30\
    578 -1;34873 -1;36851 -1;36801 -1;36893 -1;37900 -1;37960 -1;38263 -1;38339 -1;38824 -1;38\
    867 -1;38904 -1;38947 -1;39019 -1;39110 -1;39176 -1;39254 -1;39332 -1;39423 -1;39501 -1;39\
    592 -1;39683 -1;39788 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08819 B10560.0;22529 B10560.65;22992 B10560.9;26570 B10560.37;27037 B10560.10;26755 B10560.51;\
    27094 B10560.11;30916 B10560.38;31061 B10560.12;28174 B10560.58;30578 B10560.13;34873 B10560.3\
    9;36851 B10560.14;36801 B10560.102;36893 B10560.15;37900 B10560.40;37960 B10560.16;38263 B1056\
    0.66;38339 B10560.25;38824 B10560.45;38867 B10560.26;38904 B10560.114;38947 B10560.112;39019 B\
    10560.46;39110 B10560.28;39176 B10560.60;39254 B10560.29;39332 B10560.47;39423 B10560.30;3950\
    1 B10560.56;39592 B10560.31;39683 B10560.48;39788 B10560.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08817 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-2515523) 67108864, degreeTerms% "08817 1;0\
    8818 -1;26517 -1;32085 -1;27639 -1;32269 -1;28484 -1;32648 -1;29758 -1;33231 -1;32256 -1;3\
    8149 -1;35012 -1;38185 -1;37058 -1;38725 -1;37131 -1;38751 -1;38263 -1;38339 -1;38824 -1;3\
    8867 -1;38904 -1;38947 -1;39019 -1;39110 -1;39176 -1;39254 -1;39332 -1;39423 -1;39501 -1;3\
    9592 -1;39683 -1;39788 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08818 B10560.0;26517 B10560.63;32085 B10560.17;27639 B10560.41;32269 B10560.18;28484 B105\
      60.53;32648 B10560.19;29758 B10560.42;33231 B10560.20;32256 B10560.59;38149 B10560.100;3\
      5012 B10560.43;38185 B10560.22;37058 B10560.103;38725 B10560.110;37131 B10560.44;38751 B\
      10560.24;38263 B10560.66;38339 B10560.25;38824 B10560.45;38867 B10560.26;38904 B10560.11\
      4;38947 B10560.112;39019 B10560.46;39110 B10560.28;39176 B10560.60;39254 B10560.29;3933\
      2 B10560.47;39423 B10560.30;39501 B10560.56;39592 B10560.31;39683 B10560.48;39788 B10560\
      .32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02864 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-85103) 8388608, degreeTerms% "02864 1;0286\
    6 -1;08830 -1;10088 -1;10422 -1;11285 -1;12617 -1;13166 -1;13631 -1;14078 -1;13617 -1;1461\
    8 -1;14706 -1;14923 -1;14795 -1;14996 -1;15178 -1;15340 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02866 B10560.67;08830 B10560.68;10088 B10560.69;10422 B10560.70;11285 B10560.71;12617 B10560.7\
    2;13166 B10560.73;13631 B10560.118;14078 B10560.75;13617 B10560.76;14618 B10560.77;14706 B1056\
    0.119;14923 B10560.79;14795 B10560.80;14996 B10560.81;15178 B10560.82;15340 B10560.83"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02864 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-798757) 67108864, degreeTerms% "02864 1;02878 \
    -1;05722 -1;10088 -1;07894 -1;11285 -1;07931 -1;13166 -1;10761 -1;14078 -1;10125 -1;14618 -1;1\
    3209 -1;14923 -1;11361 -1;14996 -1;14130 -1;15340 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02878 B10560.67;05722 B10560.84;07894 B10560.85;07931 B10560.86;10761 B10560.87;10088 B10560.6\
    9;11285 B10560.71;13166 B10560.73;14078 B10560.75;10125 B10560.88;13209 B10560.89;11361 B10560\
    .90;14130 B10560.91;14618 B10560.77;14923 B10560.79;14996 B10560.81;15340 B10560.83"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02864 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1135083) 33554432, degreeTerms% "02864 1;0\
    2873 -1;06413 -1;10422 -1;07894 -1;11285 -1;10223 -1;13631 -1;10761 -1;14078 -1;12652 -1;1\
    4706 -1;13209 -1;14923 -1;13683 -1;15178 -1;14130 -1;15340 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02873 B10560.67;06413 B10560.92;07894 B10560.85;10223 B10560.120;10761 B10560.87;10422 B10560.\
    70;11285 B10560.71;13631 B10560.118;14078 B10560.75;12652 B10560.121;13209 B10560.89;13683 B10\
    560.95;14130 B10560.91;14706 B10560.119;14923 B10560.79;15178 B10560.82;15340 B10560.83"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10592
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10608


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02864 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-374315) 33554432, degreeTerms% "02864 1;02869 -\
    1;06482 -1;12617 -1;07931 -1;13166 -1;10223 -1;13631 -1;10761 -1;14078 -1;10503 -1;14795 -1;11\
    361 -1;14996 -1;13683 -1;15178 -1;14130 -1;15340 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02869 B10560.67;06482 B10560.96;07931 B10560.86;10223 B10560.120;10761 B10560.87;12617 B10560.\
    72;13166 B10560.73;13631 B10560.118;14078 B10560.75;10503 B10560.97;11361 B10560.90;13683 B105\
    60.95;14130 B10560.91;14795 B10560.80;14996 B10560.81;15178 B10560.82;15340 B10560.83"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02864 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-406111) 33554432, degreeTerms% "02864 1;02865 -\
    1;08854 -1;13617 -1;10125 -1;14618 -1;12652 -1;14706 -1;13209 -1;14923 -1;10503 -1;14795 -1;11\
    361 -1;14996 -1;13683 -1;15178 -1;14130 -1;15340 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02865 B10560.67;08854 B10560.98;10125 B10560.88;12652 B10560.121;13209 B10560.89;10503 B10560.\
    97;11361 B10560.90;13683 B10560.95;14130 B10560.91;13617 B10560.76;14618 B10560.77;14706 B1056\
    0.119;14923 B10560.79;14795 B10560.80;14996 B10560.81;15178 B10560.82;15340 B10560.83"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08824 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (813819) 67108864, degreeTerms% "08824 1;0883\
    0 -1;17811 -1;19588 -1;19640 -1;20980 -1;22796 -1;26815 -1;26878 -1;30806 -1;23006 -1;2704\
    1 -1;27093 -1;31065 -1;30569 -1;36854 -1;36890 -1;37964 -1;32086 -1;32270 -1;32644 -1;3323\
    3 -1;38150 -1;38186 -1;38724 -1;38753 -1;38342 -1;38868 -1;38947 -1;39111 -1;39255 -1;3942\
    4 -1;39593 -1;39789 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08830 B10560.0;17811 B10560.1;19588 B10560.2;19640 B10560.3;20980 B10560.4;22796 B10560.5;2681\
    5 B10560.6;26878 B10560.7;30806 B10560.8;23006 B10560.9;27041 B10560.10;27093 B10560.11;31065 \
    B10560.12;30569 B10560.13;36854 B10560.99;36890 B10560.15;37964 B10560.16;32086 B10560.17;3227\
    0 B10560.18;32644 B10560.19;33233 B10560.20;38150 B10560.100;38186 B10560.22;38724 B10560.23;3\
    8753 B10560.24;38342 B10560.25;38868 B10560.111;38947 B10560.27;39111 B10560.28;39255 B10560.2\
    9;39424 B10560.30;39593 B10560.31;39789 B10560.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08824 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-993919) 67108864, degreeTerms% "08824 1;08829 -\
    1;18170 -1;19588 -1;20068 -1;20980 -1;24824 -1;26815 -1;28195 -1;30806 -1;26581 -1;27041 -1;30\
    919 -1;31065 -1;34887 -1;36854 -1;37902 -1;37964 -1;27640 -1;32270 -1;29760 -1;33233 -1;35014 \
    -1;38186 -1;37133 -1;38753 -1;38825 -1;38868 -1;39020 -1;39111 -1;39333 -1;39424 -1;39684 -1;3\
    9789 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08829 B10560.0;18170 B10560.33;19588 B10560.2;20068 B10560.34;20980 B10560.4;24824 B10560\
      .35;26815 B10560.6;28195 B10560.36;30806 B10560.8;26581 B10560.37;27041 B10560.10;30919 \
      B10560.38;31065 B10560.12;34887 B10560.39;36854 B10560.99;37902 B10560.40;37964 B10560.1\
      6;27640 B10560.41;32270 B10560.18;29760 B10560.42;33233 B10560.20;35014 B10560.43;38186 \
      B10560.22;37133 B10560.44;38753 B10560.24;38825 B10560.113;38868 B10560.111;39020 B10560\
      .46;39111 B10560.28;39333 B10560.47;39424 B10560.30;39684 B10560.48;39789 B10560.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08824 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-2426649) 67108864, degreeTerms% "08824 1;08\
    828 -1;18513 -1;19640 -1;20068 -1;20980 -1;26444 -1;26878 -1;28195 -1;30806 -1;26753 -1;27\
    093 -1;30919 -1;31065 -1;36798 -1;36890 -1;37902 -1;37964 -1;28479 -1;32644 -1;29760 -1;33\
    233 -1;37057 -1;38724 -1;37133 -1;38753 -1;38904 -1;38947 -1;39020 -1;39111 -1;39502 -1;39\
    593 -1;39684 -1;39789 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08828 B10560.0;18513 B10560.49;19640 B10560.3;20068 B10560.34;20980 B10560.4;26444 B10560.101;\
    26878 B10560.7;28195 B10560.36;30806 B10560.8;26753 B10560.51;27093 B10560.11;30919 B10560.38;\
    31065 B10560.12;36798 B10560.102;36890 B10560.15;37902 B10560.40;37964 B10560.16;28479 B10560.\
    53;32644 B10560.19;29760 B10560.42;33233 B10560.20;37057 B10560.54;38724 B10560.23;37133 B1056\
    0.44;38753 B10560.24;38904 B10560.55;38947 B10560.27;39020 B10560.46;39111 B10560.28;39502 B10\
    560.56;39593 B10560.31;39684 B10560.48;39789 B10560.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08824 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1079043) 33554432, degreeTerms% "08824 1;08\
    827 -1;21879 -1;22796 -1;24824 -1;26815 -1;26444 -1;26878 -1;28195 -1;30806 -1;28161 -1;30\
    569 -1;34887 -1;36854 -1;36798 -1;36890 -1;37902 -1;37964 -1;32225 -1;38150 -1;35014 -1;38\
    186 -1;37057 -1;38724 -1;37133 -1;38753 -1;39177 -1;39255 -1;39333 -1;39424 -1;39502 -1;39\
    593 -1;39684 -1;39789 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08827 B10560.0;21879 B10560.57;22796 B10560.5;24824 B10560.35;26815 B10560.6;26444 B10560.101;\
    26878 B10560.7;28195 B10560.36;30806 B10560.8;28161 B10560.58;30569 B10560.13;34887 B10560.39;\
    36854 B10560.99;36798 B10560.102;36890 B10560.15;37902 B10560.40;37964 B10560.16;32225 B10560.\
    59;38150 B10560.100;35014 B10560.43;38186 B10560.22;37057 B10560.54;38724 B10560.23;37133 B105\
    60.44;38753 B10560.24;39177 B10560.60;39255 B10560.29;39333 B10560.47;39424 B10560.30;39502 B1\
    0560.56;39593 B10560.31;39684 B10560.48;39789 B10560.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08824 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-111861) 8388608, degreeTerms% "08824 1;0882\
    6 -1;22545 -1;23006 -1;26581 -1;27041 -1;26753 -1;27093 -1;30919 -1;31065 -1;28161 -1;3056\
    9 -1;34887 -1;36854 -1;36798 -1;36890 -1;37902 -1;37964 -1;38285 -1;38342 -1;38825 -1;3886\
    8 -1;38904 -1;38947 -1;39020 -1;39111 -1;39177 -1;39255 -1;39333 -1;39424 -1;39502 -1;3959\
    3 -1;39684 -1;39789 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08826 B10560.0;22545 B10560.61;23006 B10560.9;26581 B10560.37;27041 B10560.10;26753 B10560.51;\
    27093 B10560.11;30919 B10560.38;31065 B10560.12;28161 B10560.58;30569 B10560.13;34887 B10560.3\
    9;36854 B10560.99;36798 B10560.102;36890 B10560.15;37902 B10560.40;37964 B10560.16;38285 B1056\
    0.62;38342 B10560.25;38825 B10560.113;38868 B10560.111;38904 B10560.55;38947 B10560.27;39020 B\
    10560.46;39111 B10560.28;39177 B10560.60;39255 B10560.29;39333 B10560.47;39424 B10560.30;3950\
    2 B10560.56;39593 B10560.31;39684 B10560.48;39789 B10560.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08824 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-986871) 67108864, degreeTerms% "08824 1;08825 -\
    1;26518 -1;32086 -1;27640 -1;32270 -1;28479 -1;32644 -1;29760 -1;33233 -1;32225 -1;38150 -1;35\
    014 -1;38186 -1;37057 -1;38724 -1;37133 -1;38753 -1;38285 -1;38342 -1;38825 -1;38868 -1;38904 \
    -1;38947 -1;39020 -1;39111 -1;39177 -1;39255 -1;39333 -1;39424 -1;39502 -1;39593 -1;39684 -1;3\
    9789 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08825 B10560.0;26518 B10560.63;32086 B10560.17;27640 B10560.41;32270 B10560.18;28479 B105\
      60.53;32644 B10560.19;29760 B10560.42;33233 B10560.20;32225 B10560.59;38150 B10560.100;3\
      5014 B10560.43;38186 B10560.22;37057 B10560.54;38724 B10560.23;37133 B10560.44;38753 B10\
      560.24;38285 B10560.62;38342 B10560.25;38825 B10560.113;38868 B10560.111;38904 B10560.55\
      \x3b38947 B10560.27;39020 B10560.46;39111 B10560.28;39177 B10560.60;39255 B10560.29;3933\
      3 B10560.47;39424 B10560.30;39502 B10560.56;39593 B10560.31;39684 B10560.48;39789 B10560\
      .32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02885 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1571041) 67108864, degreeTerms% "02885 1;02887 \
    -1;08837 -1;10095 -1;10436 -1;11291 -1;12624 -1;13172 -1;13645 -1;14085 -1;13557 -1;14619 -1;1\
    4699 -1;14930 -1;14820 -1;15010 -1;15185 -1;15347 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02887 B10560.67;08837 B10560.68;10095 B10560.69;10436 B10560.70;11291 B10560.71;12624 B10560.7\
    2;13172 B10560.73;13645 B10560.118;14085 B10560.75;13557 B10560.115;14619 B10560.122;14699 B10\
    560.119;14930 B10560.79;14820 B10560.80;15010 B10560.81;15185 B10560.82;15347 B10560.83"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02885 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-196789) 33554432, degreeTerms% "02885 1;02899 -\
    1;05729 -1;10095 -1;07901 -1;11291 -1;07944 -1;13172 -1;10775 -1;14085 -1;10126 -1;14619 -1;13\
    221 -1;14930 -1;11382 -1;15010 -1;14158 -1;15347 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02899 B10560.67;05729 B10560.84;07901 B10560.85;07944 B10560.86;10775 B10560.87;10095 B10560.6\
    9;11291 B10560.71;13172 B10560.73;14085 B10560.75;10126 B10560.117;13221 B10560.89;11382 B1056\
    0.90;14158 B10560.91;14619 B10560.122;14930 B10560.79;15010 B10560.81;15347 B10560.83"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02885 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-266697) 33554432, degreeTerms% "02885 1;02894 \
    -1;06420 -1;10436 -1;07901 -1;11291 -1;10236 -1;13645 -1;10775 -1;14085 -1;12595 -1;14699 -1;1\
    3221 -1;14930 -1;13709 -1;15185 -1;14158 -1;15347 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02894 B10560.67;06420 B10560.92;07901 B10560.85;10236 B10560.120;10775 B10560.87;10436 B10560.\
    70;11291 B10560.71;13645 B10560.118;14085 B10560.75;12595 B10560.121;13221 B10560.89;13709 B10\
    560.95;14158 B10560.91;14699 B10560.119;14930 B10560.79;15185 B10560.82;15347 B10560.83"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02885 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-4309019) 67108864, degreeTerms% "02885 1;0\
    2890 -1;06608 -1;12624 -1;07944 -1;13172 -1;10236 -1;13645 -1;10775 -1;14085 -1;10671 -1;1\
    4820 -1;11382 -1;15010 -1;13709 -1;15185 -1;14158 -1;15347 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02890 B10560.67;06608 B10560.96;07944 B10560.86;10236 B10560.120;10775 B10560.87;12624 B10560.\
    72;13172 B10560.73;13645 B10560.118;14085 B10560.75;10671 B10560.97;11382 B10560.90;13709 B105\
    60.95;14158 B10560.91;14820 B10560.80;15010 B10560.81;15185 B10560.82;15347 B10560.83"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02885 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-40153) 2097152, degreeTerms% "02885 1;0288\
    6 -1;08735 -1;13557 -1;10126 -1;14619 -1;12595 -1;14699 -1;13221 -1;14930 -1;10671 -1;1482\
    0 -1;11382 -1;15010 -1;13709 -1;15185 -1;14158 -1;15347 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02886 B10560.67;08735 B10560.98;10126 B10560.117;12595 B10560.121;13221 B10560.89;10671 B10560\
    .97;11382 B10560.90;13709 B10560.95;14158 B10560.91;13557 B10560.115;14619 B10560.122;14699 B1\
    0560.119;14930 B10560.79;14820 B10560.80;15010 B10560.81;15185 B10560.82;15347 B10560.83"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08831 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-329957) 8388608, degreeTerms% "08831 1;08837 -\
    1;17812 -1;19589 -1;19641 -1;20981 -1;22805 -1;26816 -1;26880 -1;30807 -1;22997 -1;27040 -1;27\
    091 -1;31064 -1;30581 -1;36855 -1;36891 -1;37965 -1;32087 -1;32271 -1;32645 -1;33234 -1;38151 \
    -1;38187 -1;38725 -1;38754 -1;38341 -1;38868 -1;38946 -1;39112 -1;39256 -1;39425 -1;39594 -1;3\
    9790 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08837 B10560.0;17812 B10560.1;19589 B10560.2;19641 B10560.3;20981 B10560.4;22805 B10560.5\
      \x3b26816 B10560.6;26880 B10560.7;30807 B10560.8;22997 B10560.9;27040 B10560.10;27091 B1\
      0560.11;31064 B10560.12;30581 B10560.13;36855 B10560.99;36891 B10560.15;37965 B10560.16;\
      32087 B10560.17;32271 B10560.18;32645 B10560.19;33234 B10560.20;38151 B10560.100;38187 B\
      10560.22;38725 B10560.23;38754 B10560.24;38341 B10560.25;38868 B10560.26;38946 B10560.27\
      \x3b39112 B10560.28;39256 B10560.29;39425 B10560.30;39594 B10560.31;39790 B10560.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08831 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1192901) 67108864, degreeTerms% "08831 1;0\
    8836 -1;18171 -1;19589 -1;20069 -1;20981 -1;24827 -1;26816 -1;28197 -1;30807 -1;26579 -1;2\
    7040 -1;30918 -1;31064 -1;34889 -1;36855 -1;37903 -1;37965 -1;27641 -1;32271 -1;29761 -1;3\
    3234 -1;35017 -1;38187 -1;37134 -1;38754 -1;38825 -1;38868 -1;39021 -1;39112 -1;39334 -1;3\
    9425 -1;39685 -1;39790 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08836 B10560.0;18171 B10560.33;19589 B10560.2;20069 B10560.34;20981 B10560.4;24827 B10560\
      .35;26816 B10560.6;28197 B10560.36;30807 B10560.8;26579 B10560.37;27040 B10560.10;30918 \
      B10560.38;31064 B10560.12;34889 B10560.39;36855 B10560.99;37903 B10560.40;37965 B10560.1\
      6;27641 B10560.41;32271 B10560.18;29761 B10560.42;33234 B10560.20;35017 B10560.43;38187 \
      B10560.22;37134 B10560.44;38754 B10560.24;38825 B10560.45;38868 B10560.26;39021 B10560.4\
      6;39112 B10560.28;39334 B10560.47;39425 B10560.30;39685 B10560.48;39790 B10560.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08831 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-48473) 1048576, degreeTerms% "08831 1;0883\
    5 -1;18514 -1;19641 -1;20069 -1;20981 -1;26446 -1;26880 -1;28197 -1;30807 -1;26746 -1;2709\
    1 -1;30918 -1;31064 -1;36799 -1;36891 -1;37903 -1;37965 -1;28481 -1;32645 -1;29761 -1;3323\
    4 -1;37058 -1;38725 -1;37134 -1;38754 -1;38903 -1;38946 -1;39021 -1;39112 -1;39503 -1;3959\
    4 -1;39685 -1;39790 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08835 B10560.0;18514 B10560.49;19641 B10560.3;20069 B10560.34;20981 B10560.4;26446 B10560.101;\
    26880 B10560.7;28197 B10560.36;30807 B10560.8;26746 B10560.51;27091 B10560.11;30918 B10560.38;\
    31064 B10560.12;36799 B10560.102;36891 B10560.15;37903 B10560.40;37965 B10560.16;28481 B10560.\
    53;32645 B10560.19;29761 B10560.42;33234 B10560.20;37058 B10560.54;38725 B10560.23;37134 B1056\
    0.44;38754 B10560.24;38903 B10560.55;38946 B10560.27;39021 B10560.46;39112 B10560.28;39503 B10\
    560.56;39594 B10560.31;39685 B10560.48;39790 B10560.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10608
end
end

/- ENReplay.Batches.Degree.B0166 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows10624


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08831 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1709001) 67108864, degreeTerms% "08831 1;08\
    834 -1;21899 -1;22805 -1;24827 -1;26816 -1;26446 -1;26880 -1;28197 -1;30807 -1;28179 -1;30\
    581 -1;34889 -1;36855 -1;36799 -1;36891 -1;37903 -1;37965 -1;32258 -1;38151 -1;35017 -1;38\
    187 -1;37058 -1;38725 -1;37134 -1;38754 -1;39178 -1;39256 -1;39334 -1;39425 -1;39503 -1;39\
    594 -1;39685 -1;39790 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08834 B10560.0;21899 B10560.57;22805 B10560.5;24827 B10560.35;26816 B10560.6;26446 B10560.101;\
    26880 B10560.7;28197 B10560.36;30807 B10560.8;28179 B10560.58;30581 B10560.13;34889 B10560.39;\
    36855 B10560.99;36799 B10560.102;36891 B10560.15;37903 B10560.40;37965 B10560.16;32258 B10560.\
    59;38151 B10560.100;35017 B10560.43;38187 B10560.22;37058 B10560.54;38725 B10560.23;37134 B105\
    60.44;38754 B10560.24;39178 B10560.60;39256 B10560.29;39334 B10560.47;39425 B10560.30;39503 B1\
    0560.56;39594 B10560.31;39685 B10560.48;39790 B10560.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08831 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1253701) 67108864, degreeTerms% "08831 1;08\
    833 -1;22536 -1;22997 -1;26579 -1;27040 -1;26746 -1;27091 -1;30918 -1;31064 -1;28179 -1;30\
    581 -1;34889 -1;36855 -1;36799 -1;36891 -1;37903 -1;37965 -1;38271 -1;38341 -1;38825 -1;38\
    868 -1;38903 -1;38946 -1;39021 -1;39112 -1;39178 -1;39256 -1;39334 -1;39425 -1;39503 -1;39\
    594 -1;39685 -1;39790 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08833 B10560.0;22536 B10560.65;22997 B10560.9;26579 B10560.37;27040 B10560.10;26746 B10560.51;\
    27091 B10560.11;30918 B10560.38;31064 B10560.12;28179 B10560.58;30581 B10560.13;34889 B10560.3\
    9;36855 B10560.99;36799 B10560.102;36891 B10560.15;37903 B10560.40;37965 B10560.16;38271 B1056\
    0.66;38341 B10560.25;38825 B10560.45;38868 B10560.26;38903 B10560.55;38946 B10560.27;39021 B10\
    560.46;39112 B10560.28;39178 B10560.60;39256 B10560.29;39334 B10560.47;39425 B10560.30;39503 B\
    10560.56;39594 B10560.31;39685 B10560.48;39790 B10560.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08831 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2738897) 67108864, degreeTerms% "08831 1;08\
    832 -1;26519 -1;32087 -1;27641 -1;32271 -1;28481 -1;32645 -1;29761 -1;33234 -1;32258 -1;38\
    151 -1;35017 -1;38187 -1;37058 -1;38725 -1;37134 -1;38754 -1;38271 -1;38341 -1;38825 -1;38\
    868 -1;38903 -1;38946 -1;39021 -1;39112 -1;39178 -1;39256 -1;39334 -1;39425 -1;39503 -1;39\
    594 -1;39685 -1;39790 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08832 B10560.0;26519 B10560.63;32087 B10560.17;27641 B10560.41;32271 B10560.18;28481 B105\
      60.53;32645 B10560.19;29761 B10560.42;33234 B10560.20;32258 B10560.59;38151 B10560.100;3\
      5017 B10560.43;38187 B10560.22;37058 B10560.54;38725 B10560.23;37134 B10560.44;38754 B10\
      560.24;38271 B10560.66;38341 B10560.25;38825 B10560.45;38868 B10560.26;38903 B10560.55;3\
      8946 B10560.27;39021 B10560.46;39112 B10560.28;39178 B10560.60;39256 B10560.29;39334 B10\
      560.47;39425 B10560.30;39503 B10560.56;39594 B10560.31;39685 B10560.48;39790 B10560.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02786 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-260807) 33554432, degreeTerms% "02786 1;02787 -\
    1;08844 -1;10115 -1;10660 -1;11344 -1;12648 -1;13191 -1;13663 -1;14104 -1;13604 -1;14601 -1;14\
    783 -1;14957 -1;14685 -1;14881 -1;15127 -1;15289 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02787 B10560.67;08844 B10560.98;10115 B10560.88;12648 B10560.94;13191 B10560.104;10660 B10560.\
    97;11344 B10560.90;13663 B10560.95;14104 B10560.91;13604 B10560.76;14601 B10560.77;14685 B1056\
    0.78;14881 B10560.79;14783 B10560.80;14957 B10560.81;15127 B10560.82;15289 B10560.83"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02786 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-362395) 67108864, degreeTerms% "02786 1;02801 -\
    1;05688 -1;10115 -1;07913 -1;11344 -1;07868 -1;13191 -1;10727 -1;14104 -1;10052 -1;14601 -1;13\
    140 -1;14957 -1;11257 -1;14881 -1;14052 -1;15289 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02801 B10560.67;05688 B10560.84;07868 B10560.106;07913 B10560.107;10727 B10560.87;10052 B10560\
    .69;11257 B10560.71;13140 B10560.108;14052 B10560.75;10115 B10560.88;13191 B10560.104;11344 B1\
    0560.90;14104 B10560.91;14601 B10560.77;14881 B10560.79;14957 B10560.81;15289 B10560.83"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02786 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-132621) 67108864, degreeTerms% "02786 1;02792 -\
    1;06588 -1;10660 -1;07913 -1;11344 -1;10217 -1;13663 -1;10727 -1;14104 -1;12587 -1;14783 -1;13\
    140 -1;14957 -1;13624 -1;15127 -1;14052 -1;15289 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02792 B10560.67;06588 B10560.96;07913 B10560.107;10217 B10560.93;10727 B10560.87;12587 B10560.\
    72;13140 B10560.108;13624 B10560.74;14052 B10560.75;10660 B10560.97;11344 B10560.90;13663 B105\
    60.95;14104 B10560.91;14783 B10560.80;14957 B10560.81;15127 B10560.82;15289 B10560.83"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02786 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-437257) 67108864, degreeTerms% "02786 1;02796 -\
    1;06405 -1;12648 -1;07868 -1;13191 -1;10217 -1;13663 -1;10727 -1;14104 -1;10412 -1;14685 -1;11\
    257 -1;14881 -1;13624 -1;15127 -1;14052 -1;15289 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02796 B10560.67;06405 B10560.92;07868 B10560.106;10217 B10560.93;10727 B10560.87;10412 B10560.\
    70;11257 B10560.71;13624 B10560.74;14052 B10560.75;12648 B10560.94;13191 B10560.104;13663 B105\
    60.95;14104 B10560.91;14685 B10560.78;14881 B10560.79;15127 B10560.82;15289 B10560.83"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02786 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-814255) 33554432, degreeTerms% "02786 1;02789 -\
    1;08805 -1;13604 -1;10052 -1;14601 -1;12587 -1;14783 -1;13140 -1;14957 -1;10412 -1;14685 -1;11\
    257 -1;14881 -1;13624 -1;15127 -1;14052 -1;15289 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02789 B10560.67;08805 B10560.68;10052 B10560.69;10412 B10560.70;11257 B10560.71;12587 B10560.7\
    2;13140 B10560.108;13624 B10560.74;14052 B10560.75;13604 B10560.76;14601 B10560.77;14685 B1056\
    0.78;14881 B10560.79;14783 B10560.80;14957 B10560.81;15127 B10560.82;15289 B10560.83"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08838 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-876031) 67108864, degreeTerms% "08838 1;08844 -\
    1;17813 -1;19590 -1;19657 -1;20982 -1;22788 -1;26818 -1;26899 -1;30809 -1;23007 -1;27043 -1;27\
    115 -1;31080 -1;30557 -1;36842 -1;36903 -1;37966 -1;32099 -1;32295 -1;32687 -1;33260 -1;38162 \
    -1;38202 -1;38735 -1;38776 -1;38347 -1;38869 -1;38948 -1;39113 -1;39257 -1;39426 -1;39595 -1;3\
    9791 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08844 B10560.0;17813 B10560.1;19590 B10560.2;19657 B10560.3;20982 B10560.4;22788 B10560.5;2681\
    8 B10560.6;26899 B10560.7;30809 B10560.8;23007 B10560.9;27043 B10560.123;27115 B10560.11;3108\
    0 B10560.12;30557 B10560.13;36842 B10560.14;36903 B10560.15;37966 B10560.16;32099 B10560.17;32\
    295 B10560.18;32687 B10560.19;33260 B10560.20;38162 B10560.100;38202 B10560.22;38735 B10560.11\
    0;38776 B10560.24;38347 B10560.25;38869 B10560.111;38948 B10560.112;39113 B10560.28;39257 B105\
    60.29;39426 B10560.30;39595 B10560.31;39791 B10560.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08838 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (80227) 33554432, degreeTerms% "08838 1;0884\
    3 -1;18172 -1;19590 -1;20079 -1;20982 -1;24801 -1;26818 -1;28211 -1;30809 -1;26582 -1;2704\
    3 -1;30928 -1;31080 -1;34863 -1;36842 -1;37906 -1;37966 -1;27654 -1;32295 -1;29784 -1;3326\
    0 -1;35003 -1;38202 -1;37160 -1;38776 -1;38826 -1;38869 -1;39022 -1;39113 -1;39335 -1;3942\
    6 -1;39686 -1;39791 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08843 B10560.0;18172 B10560.33;19590 B10560.2;20079 B10560.34;20982 B10560.4;24801 B10560.35;2\
    6818 B10560.6;28211 B10560.36;30809 B10560.8;26582 B10560.37;27043 B10560.123;30928 B10560.38;\
    31080 B10560.12;34863 B10560.39;36842 B10560.14;37906 B10560.40;37966 B10560.16;27654 B10560.4\
    1;32295 B10560.18;29784 B10560.42;33260 B10560.20;35003 B10560.43;38202 B10560.22;37160 B10560\
    .44;38776 B10560.24;38826 B10560.113;38869 B10560.111;39022 B10560.46;39113 B10560.28;39335 B1\
    0560.47;39426 B10560.30;39686 B10560.48;39791 B10560.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08838 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-111193) 16777216, degreeTerms% "08838 1;08\
    842 -1;18554 -1;19657 -1;20079 -1;20982 -1;26455 -1;26899 -1;28211 -1;30809 -1;26772 -1;27\
    115 -1;30928 -1;31080 -1;36810 -1;36903 -1;37906 -1;37966 -1;28518 -1;32687 -1;29784 -1;33\
    260 -1;37071 -1;38735 -1;37160 -1;38776 -1;38905 -1;38948 -1;39022 -1;39113 -1;39504 -1;39\
    595 -1;39686 -1;39791 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08842 B10560.0;18554 B10560.49;19657 B10560.3;20079 B10560.34;20982 B10560.4;26455 B10560.101;\
    26899 B10560.7;28211 B10560.36;30809 B10560.8;26772 B10560.51;27115 B10560.11;30928 B10560.38;\
    31080 B10560.12;36810 B10560.102;36903 B10560.15;37906 B10560.40;37966 B10560.16;28518 B10560.\
    53;32687 B10560.19;29784 B10560.42;33260 B10560.20;37071 B10560.103;38735 B10560.110;37160 B10\
    560.44;38776 B10560.24;38905 B10560.114;38948 B10560.112;39022 B10560.46;39113 B10560.28;3950\
    4 B10560.56;39595 B10560.31;39686 B10560.48;39791 B10560.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08838 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-43443) 16777216, degreeTerms% "08838 1;08841 -\
    1;21867 -1;22788 -1;24801 -1;26818 -1;26455 -1;26899 -1;28211 -1;30809 -1;28145 -1;30557 -1;34\
    863 -1;36842 -1;36810 -1;36903 -1;37906 -1;37966 -1;32210 -1;38162 -1;35003 -1;38202 -1;37071 \
    -1;38735 -1;37160 -1;38776 -1;39179 -1;39257 -1;39335 -1;39426 -1;39504 -1;39595 -1;39686 -1;3\
    9791 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08841 B10560.0;21867 B10560.57;22788 B10560.5;24801 B10560.35;26818 B10560.6;26455 B10560.101;\
    26899 B10560.7;28211 B10560.36;30809 B10560.8;28145 B10560.58;30557 B10560.13;34863 B10560.39;\
    36842 B10560.14;36810 B10560.102;36903 B10560.15;37906 B10560.40;37966 B10560.16;32210 B10560.\
    59;38162 B10560.100;35003 B10560.43;38202 B10560.22;37071 B10560.103;38735 B10560.110;37160 B1\
    0560.44;38776 B10560.24;39179 B10560.60;39257 B10560.29;39335 B10560.47;39426 B10560.30;39504 \
    B10560.56;39595 B10560.31;39686 B10560.48;39791 B10560.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08838 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-284107) 67108864, degreeTerms% "08838 1;08\
    840 -1;22543 -1;23007 -1;26582 -1;27043 -1;26772 -1;27115 -1;30928 -1;31080 -1;28145 -1;30\
    557 -1;34863 -1;36842 -1;36810 -1;36903 -1;37906 -1;37966 -1;38283 -1;38347 -1;38826 -1;38\
    869 -1;38905 -1;38948 -1;39022 -1;39113 -1;39179 -1;39257 -1;39335 -1;39426 -1;39504 -1;39\
    595 -1;39686 -1;39791 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08840 B10560.0;22543 B10560.65;23007 B10560.9;26582 B10560.37;27043 B10560.123;26772 B105\
      60.51;27115 B10560.11;30928 B10560.38;31080 B10560.12;28145 B10560.58;30557 B10560.13;34\
      863 B10560.39;36842 B10560.14;36810 B10560.102;36903 B10560.15;37906 B10560.40;37966 B10\
      560.16;38283 B10560.66;38347 B10560.25;38826 B10560.113;38869 B10560.111;38905 B10560.11\
      4;38948 B10560.112;39022 B10560.46;39113 B10560.28;39179 B10560.60;39257 B10560.29;3933\
      5 B10560.47;39426 B10560.30;39504 B10560.56;39595 B10560.31;39686 B10560.48;39791 B10560\
      .32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08838 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1020749) 33554432, degreeTerms% "08838 1;0\
    8839 -1;26521 -1;32099 -1;27654 -1;32295 -1;28518 -1;32687 -1;29784 -1;33260 -1;32210 -1;3\
    8162 -1;35003 -1;38202 -1;37071 -1;38735 -1;37160 -1;38776 -1;38283 -1;38347 -1;38826 -1;3\
    8869 -1;38905 -1;38948 -1;39022 -1;39113 -1;39179 -1;39257 -1;39335 -1;39426 -1;39504 -1;3\
    9595 -1;39686 -1;39791 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08839 B10560.0;26521 B10560.63;32099 B10560.17;27654 B10560.41;32295 B10560.18;28518 B105\
      60.53;32687 B10560.19;29784 B10560.42;33260 B10560.20;32210 B10560.59;38162 B10560.100;3\
      5003 B10560.43;38202 B10560.22;37071 B10560.103;38735 B10560.110;37160 B10560.44;38776 B\
      10560.24;38283 B10560.66;38347 B10560.25;38826 B10560.113;38869 B10560.111;38905 B10560.\
      114;38948 B10560.112;39022 B10560.46;39113 B10560.28;39179 B10560.60;39257 B10560.29;393\
      35 B10560.47;39426 B10560.30;39504 B10560.56;39595 B10560.31;39686 B10560.48;39791 B1056\
      0.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02820 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1157359) 67108864, degreeTerms% "02820 1;0\
    2821 -1;08851 -1;10122 -1;10667 -1;11357 -1;12660 -1;13204 -1;13677 -1;14124 -1;13503 -1;1\
    4607 -1;14790 -1;14969 -1;14689 -1;14893 -1;15139 -1;15301 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02821 B10560.67;08851 B10560.98;10122 B10560.117;12660 B10560.94;13204 B10560.104;10667 B10560\
    .97;11357 B10560.90;13677 B10560.95;14124 B10560.91;13503 B10560.76;14607 B10560.122;14689 B10\
    560.78;14893 B10560.79;14790 B10560.80;14969 B10560.81;15139 B10560.82;15301 B10560.83"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02820 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-373187) 16777216, degreeTerms% "02820 1;02835 \
    -1;05700 -1;10122 -1;07926 -1;11357 -1;07880 -1;13204 -1;10746 -1;14124 -1;10059 -1;14607 -1;1\
    3152 -1;14969 -1;11263 -1;14893 -1;14065 -1;15301 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02835 B10560.67;05700 B10560.84;07880 B10560.106;07926 B10560.107;10746 B10560.87;10059 B10560\
    .69;11263 B10560.71;13152 B10560.108;14065 B10560.75;10122 B10560.117;13204 B10560.104;11357 B\
    10560.90;14124 B10560.91;14607 B10560.122;14893 B10560.79;14969 B10560.81;15301 B10560.83"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10624
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10640


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02820 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-534797) 67108864, degreeTerms% "02820 1;02826 -\
    1;06602 -1;10667 -1;07926 -1;11357 -1;10227 -1;13677 -1;10746 -1;14124 -1;12601 -1;14790 -1;13\
    152 -1;14969 -1;13636 -1;15139 -1;14065 -1;15301 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02826 B10560.67;06602 B10560.96;07926 B10560.107;10227 B10560.93;10746 B10560.87;12601 B10560.\
    72;13152 B10560.108;13636 B10560.74;14065 B10560.75;10667 B10560.97;11357 B10560.90;13677 B105\
    60.95;14124 B10560.91;14790 B10560.80;14969 B10560.81;15139 B10560.82;15301 B10560.83"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02820 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-567969) 33554432, degreeTerms% "02820 1;02830 -\
    1;06440 -1;12660 -1;07880 -1;13204 -1;10227 -1;13677 -1;10746 -1;14124 -1;10440 -1;14689 -1;11\
    263 -1;14893 -1;13636 -1;15139 -1;14065 -1;15301 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02830 B10560.67;06440 B10560.92;07880 B10560.106;10227 B10560.93;10746 B10560.87;10440 B10560.\
    70;11263 B10560.71;13636 B10560.74;14065 B10560.75;12660 B10560.94;13204 B10560.104;13677 B105\
    60.95;14124 B10560.91;14689 B10560.78;14893 B10560.79;15139 B10560.82;15301 B10560.83"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02820 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-251827) 67108864, degreeTerms% "02820 1;02823 -\
    1;08679 -1;13503 -1;10059 -1;14607 -1;12601 -1;14790 -1;13152 -1;14969 -1;10440 -1;14689 -1;11\
    263 -1;14893 -1;13636 -1;15139 -1;14065 -1;15301 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02823 B10560.67;08679 B10560.68;10059 B10560.69;10440 B10560.70;11263 B10560.71;12601 B10560.7\
    2;13152 B10560.108;13636 B10560.74;14065 B10560.75;13503 B10560.76;14607 B10560.122;14689 B105\
    60.78;14893 B10560.79;14790 B10560.80;14969 B10560.81;15139 B10560.82;15301 B10560.83"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08845 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1732177) 67108864, degreeTerms% "08845 1;08\
    851 -1;17814 -1;19591 -1;19658 -1;20984 -1;22792 -1;26820 -1;26900 -1;30811 -1;22993 -1;27\
    038 -1;27113 -1;31075 -1;30560 -1;36843 -1;36904 -1;37967 -1;32100 -1;32296 -1;32688 -1;33\
    261 -1;38163 -1;38203 -1;38736 -1;38777 -1;38344 -1;38870 -1;38949 -1;39114 -1;39258 -1;39\
    427 -1;39596 -1;39792 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08851 B10560.0;17814 B10560.1;19591 B10560.2;19658 B10560.3;20984 B10560.4;22792 B10560.5;2682\
    0 B10560.6;26900 B10560.7;30811 B10560.8;22993 B10560.9;27038 B10560.123;27113 B10560.11;3107\
    5 B10560.12;30560 B10560.13;36843 B10560.14;36904 B10560.15;37967 B10560.16;32100 B10560.17;32\
    296 B10560.18;32688 B10560.19;33261 B10560.20;38163 B10560.100;38203 B10560.22;38736 B10560.11\
    0;38777 B10560.24;38344 B10560.25;38870 B10560.26;38949 B10560.112;39114 B10560.28;39258 B1056\
    0.29;39427 B10560.30;39596 B10560.31;39792 B10560.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08845 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-665071) 33554432, degreeTerms% "08845 1;08850 -\
    1;18173 -1;19591 -1;20080 -1;20984 -1;24804 -1;26820 -1;28213 -1;30811 -1;26571 -1;27038 -1;30\
    923 -1;31075 -1;34864 -1;36843 -1;37907 -1;37967 -1;27656 -1;32296 -1;29785 -1;33261 -1;35005 \
    -1;38203 -1;37161 -1;38777 -1;38827 -1;38870 -1;39023 -1;39114 -1;39336 -1;39427 -1;39687 -1;3\
    9792 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08850 B10560.0;18173 B10560.33;19591 B10560.2;20080 B10560.34;20984 B10560.4;24804 B10560.35;2\
    6820 B10560.6;28213 B10560.36;30811 B10560.8;26571 B10560.37;27038 B10560.123;30923 B10560.38;\
    31075 B10560.12;34864 B10560.39;36843 B10560.14;37907 B10560.40;37967 B10560.16;27656 B10560.4\
    1;32296 B10560.18;29785 B10560.42;33261 B10560.20;35005 B10560.43;38203 B10560.22;37161 B10560\
    .44;38777 B10560.24;38827 B10560.45;38870 B10560.26;39023 B10560.46;39114 B10560.28;39336 B105\
    60.47;39427 B10560.30;39687 B10560.48;39792 B10560.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08845 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1248329) 67108864, degreeTerms% "08845 1;08\
    849 -1;18555 -1;19658 -1;20080 -1;20984 -1;26456 -1;26900 -1;28213 -1;30811 -1;26769 -1;27\
    113 -1;30923 -1;31075 -1;36811 -1;36904 -1;37907 -1;37967 -1;28519 -1;32688 -1;29785 -1;33\
    261 -1;37072 -1;38736 -1;37161 -1;38777 -1;38906 -1;38949 -1;39023 -1;39114 -1;39505 -1;39\
    596 -1;39687 -1;39792 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08849 B10560.0;18555 B10560.49;19658 B10560.3;20080 B10560.34;20984 B10560.4;26456 B10560.101;\
    26900 B10560.7;28213 B10560.36;30811 B10560.8;26769 B10560.51;27113 B10560.11;30923 B10560.38;\
    31075 B10560.12;36811 B10560.102;36904 B10560.15;37907 B10560.40;37967 B10560.16;28519 B10560.\
    53;32688 B10560.19;29785 B10560.42;33261 B10560.20;37072 B10560.103;38736 B10560.110;37161 B10\
    560.44;38777 B10560.24;38906 B10560.114;38949 B10560.112;39023 B10560.46;39114 B10560.28;3950\
    5 B10560.56;39596 B10560.31;39687 B10560.48;39792 B10560.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08845 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1499823) 67108864, degreeTerms% "08845 1;08\
    848 -1;21873 -1;22792 -1;24804 -1;26820 -1;26456 -1;26900 -1;28213 -1;30811 -1;28148 -1;30\
    560 -1;34864 -1;36843 -1;36811 -1;36904 -1;37907 -1;37967 -1;32217 -1;38163 -1;35005 -1;38\
    203 -1;37072 -1;38736 -1;37161 -1;38777 -1;39180 -1;39258 -1;39336 -1;39427 -1;39505 -1;39\
    596 -1;39687 -1;39792 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08848 B10560.0;21873 B10560.57;22792 B10560.5;24804 B10560.35;26820 B10560.6;26456 B10560.101;\
    26900 B10560.7;28213 B10560.36;30811 B10560.8;28148 B10560.58;30560 B10560.13;34864 B10560.39;\
    36843 B10560.14;36811 B10560.102;36904 B10560.15;37907 B10560.40;37967 B10560.16;32217 B10560.\
    59;38163 B10560.100;35005 B10560.43;38203 B10560.22;37072 B10560.103;38736 B10560.110;37161 B1\
    0560.44;38777 B10560.24;39180 B10560.60;39258 B10560.29;39336 B10560.47;39427 B10560.30;39505 \
    B10560.56;39596 B10560.31;39687 B10560.48;39792 B10560.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08845 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1917571) 67108864, degreeTerms% "08845 1;08\
    847 -1;22528 -1;22993 -1;26571 -1;27038 -1;26769 -1;27113 -1;30923 -1;31075 -1;28148 -1;30\
    560 -1;34864 -1;36843 -1;36811 -1;36904 -1;37907 -1;37967 -1;38261 -1;38344 -1;38827 -1;38\
    870 -1;38906 -1;38949 -1;39023 -1;39114 -1;39180 -1;39258 -1;39336 -1;39427 -1;39505 -1;39\
    596 -1;39687 -1;39792 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08847 B10560.0;22528 B10560.65;22993 B10560.9;26571 B10560.37;27038 B10560.123;26769 B105\
      60.51;27113 B10560.11;30923 B10560.38;31075 B10560.12;28148 B10560.58;30560 B10560.13;34\
      864 B10560.39;36843 B10560.14;36811 B10560.102;36904 B10560.15;37907 B10560.40;37967 B10\
      560.16;38261 B10560.66;38344 B10560.25;38827 B10560.45;38870 B10560.26;38906 B10560.114;\
      38949 B10560.112;39023 B10560.46;39114 B10560.28;39180 B10560.60;39258 B10560.29;39336 B\
      10560.47;39427 B10560.30;39505 B10560.56;39596 B10560.31;39687 B10560.48;39792 B10560.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08845 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-3343663) 67108864, degreeTerms% "08845 1;08\
    846 -1;26523 -1;32100 -1;27656 -1;32296 -1;28519 -1;32688 -1;29785 -1;33261 -1;32217 -1;38\
    163 -1;35005 -1;38203 -1;37072 -1;38736 -1;37161 -1;38777 -1;38261 -1;38344 -1;38827 -1;38\
    870 -1;38906 -1;38949 -1;39023 -1;39114 -1;39180 -1;39258 -1;39336 -1;39427 -1;39505 -1;39\
    596 -1;39687 -1;39792 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08846 B10560.0;26523 B10560.63;32100 B10560.17;27656 B10560.41;32296 B10560.18;28519 B105\
      60.53;32688 B10560.19;29785 B10560.42;33261 B10560.20;32217 B10560.59;38163 B10560.100;3\
      5005 B10560.43;38203 B10560.22;37072 B10560.103;38736 B10560.110;37161 B10560.44;38777 B\
      10560.24;38261 B10560.66;38344 B10560.25;38827 B10560.45;38870 B10560.26;38906 B10560.11\
      4;38949 B10560.112;39023 B10560.46;39114 B10560.28;39180 B10560.60;39258 B10560.29;3933\
      6 B10560.47;39427 B10560.30;39505 B10560.56;39596 B10560.31;39687 B10560.48;39792 B10560\
      .32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02862 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-299503) 33554432, degreeTerms% "02862 1;02863 -\
    1;08858 -1;10128 -1;10506 -1;11364 -1;12655 -1;13210 -1;13684 -1;14131 -1;13616 -1;14616 -1;14\
    797 -1;14997 -1;14704 -1;14921 -1;15177 -1;15339 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02863 B10560.67;08858 B10560.98;10128 B10560.88;12655 B10560.121;13210 B10560.104;10506 B10560\
    .97;11364 B10560.90;13684 B10560.95;14131 B10560.91;13616 B10560.76;14616 B10560.77;14704 B105\
    60.119;14921 B10560.79;14797 B10560.80;14997 B10560.81;15177 B10560.82;15339 B10560.83"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02862 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1126591) 67108864, degreeTerms% "02862 1;0\
    2877 -1;05721 -1;10128 -1;07932 -1;11364 -1;07893 -1;13210 -1;10760 -1;14131 -1;10085 -1;1\
    4616 -1;13165 -1;14997 -1;11282 -1;14921 -1;14077 -1;15339 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02877 B10560.67;05721 B10560.84;07893 B10560.106;07932 B10560.107;10760 B10560.87;10085 B10560\
    .69;11282 B10560.71;13165 B10560.108;14077 B10560.75;10128 B10560.88;13210 B10560.104;11364 B1\
    0560.90;14131 B10560.91;14616 B10560.77;14921 B10560.79;14997 B10560.81;15339 B10560.83"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02862 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-96941) 16777216, degreeTerms% "02862 1;02868 -\
    1;06483 -1;10506 -1;07932 -1;11364 -1;10222 -1;13684 -1;10760 -1;14131 -1;12615 -1;14797 -1;13\
    165 -1;14997 -1;13629 -1;15177 -1;14077 -1;15339 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02868 B10560.67;06483 B10560.96;07932 B10560.107;10222 B10560.120;10760 B10560.87;12615 B10560\
    .72;13165 B10560.108;13629 B10560.118;14077 B10560.75;10506 B10560.97;11364 B10560.90;13684 B1\
    0560.95;14131 B10560.91;14797 B10560.80;14997 B10560.81;15177 B10560.82;15339 B10560.83"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02862 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (163747) 33554432, degreeTerms% "02862 1;02872 -\
    1;06412 -1;12655 -1;07893 -1;13210 -1;10222 -1;13684 -1;10760 -1;14131 -1;10419 -1;14704 -1;11\
    282 -1;14921 -1;13629 -1;15177 -1;14077 -1;15339 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02872 B10560.67;06412 B10560.92;07893 B10560.106;10222 B10560.120;10760 B10560.87;10419 B10560\
    .70;11282 B10560.71;13629 B10560.118;14077 B10560.75;12655 B10560.121;13210 B10560.104;13684 B\
    10560.95;14131 B10560.91;14704 B10560.119;14921 B10560.79;15177 B10560.82;15339 B10560.83"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02862 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (261239) 67108864, degreeTerms% "02862 1;02865 -\
    1;08826 -1;13616 -1;10085 -1;14616 -1;12615 -1;14797 -1;13165 -1;14997 -1;10419 -1;14704 -1;11\
    282 -1;14921 -1;13629 -1;15177 -1;14077 -1;15339 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02865 B10560.67;08826 B10560.68;10085 B10560.69;10419 B10560.70;11282 B10560.71;12615 B10560.7\
    2;13165 B10560.108;13629 B10560.118;14077 B10560.75;13616 B10560.76;14616 B10560.77;14704 B105\
    60.119;14921 B10560.79;14797 B10560.80;14997 B10560.81;15177 B10560.82;15339 B10560.83"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08852 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-424457) 33554432, degreeTerms% "08852 1;08\
    858 -1;17815 -1;19593 -1;19648 -1;20985 -1;22789 -1;26821 -1;26887 -1;30812 -1;23008 -1;27\
    047 -1;27110 -1;31083 -1;30558 -1;36847 -1;36898 -1;37970 -1;32101 -1;32297 -1;32666 -1;33\
    263 -1;38164 -1;38204 -1;38737 -1;38778 -1;38349 -1;38871 -1;38950 -1;39115 -1;39259 -1;39\
    428 -1;39597 -1;39793 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08858 B10560.0;17815 B10560.1;19593 B10560.2;19648 B10560.3;20985 B10560.4;22789 B10560.5\
      \x3b26821 B10560.6;26887 B10560.7;30812 B10560.8;23008 B10560.9;27047 B10560.123;27110 B\
      10560.11;31083 B10560.12;30558 B10560.13;36847 B10560.14;36898 B10560.15;37970 B10560.16\
      \x3b32101 B10560.17;32297 B10560.18;32666 B10560.19;33263 B10560.20;38164 B10560.100;382\
      04 B10560.22;38737 B10560.23;38778 B10560.24;38349 B10560.25;38871 B10560.111;38950 B105\
      60.112;39115 B10560.28;39259 B10560.29;39428 B10560.30;39597 B10560.31;39793 B10560.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08852 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1599525) 67108864, degreeTerms% "08852 1;0\
    8857 -1;18177 -1;19593 -1;20081 -1;20985 -1;24807 -1;26821 -1;28214 -1;30812 -1;26586 -1;2\
    7047 -1;30930 -1;31083 -1;34868 -1;36847 -1;37909 -1;37970 -1;27657 -1;32297 -1;29787 -1;3\
    3263 -1;35007 -1;38204 -1;37163 -1;38778 -1;38828 -1;38871 -1;39024 -1;39115 -1;39337 -1;3\
    9428 -1;39688 -1;39793 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08857 B10560.0;18177 B10560.33;19593 B10560.2;20081 B10560.34;20985 B10560.4;24807 B10560.35;2\
    6821 B10560.6;28214 B10560.36;30812 B10560.8;26586 B10560.37;27047 B10560.123;30930 B10560.38;\
    31083 B10560.12;34868 B10560.39;36847 B10560.14;37909 B10560.40;37970 B10560.16;27657 B10560.4\
    1;32297 B10560.18;29787 B10560.42;33263 B10560.20;35007 B10560.43;38204 B10560.22;37163 B10560\
    .44;38778 B10560.24;38828 B10560.113;38871 B10560.111;39024 B10560.46;39115 B10560.28;39337 B1\
    0560.47;39428 B10560.30;39688 B10560.48;39793 B10560.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10640
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10656


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08852 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-120725) 8388608, degreeTerms% "08852 1;0885\
    6 -1;18527 -1;19648 -1;20081 -1;20985 -1;26447 -1;26887 -1;28214 -1;30812 -1;26762 -1;2711\
    0 -1;30930 -1;31083 -1;36800 -1;36898 -1;37909 -1;37970 -1;28492 -1;32666 -1;29787 -1;3326\
    3 -1;37073 -1;38737 -1;37163 -1;38778 -1;38907 -1;38950 -1;39024 -1;39115 -1;39506 -1;3959\
    7 -1;39688 -1;39793 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08856 B10560.0;18527 B10560.49;19648 B10560.3;20081 B10560.34;20985 B10560.4;26447 B10560\
      .50;26887 B10560.7;28214 B10560.36;30812 B10560.8;26762 B10560.51;27110 B10560.11;30930 \
      B10560.38;31083 B10560.12;36800 B10560.52;36898 B10560.15;37909 B10560.40;37970 B10560.1\
      6;28492 B10560.53;32666 B10560.19;29787 B10560.42;33263 B10560.20;37073 B10560.103;3873\
      7 B10560.23;37163 B10560.44;38778 B10560.24;38907 B10560.114;38950 B10560.112;39024 B105\
      60.46;39115 B10560.28;39506 B10560.56;39597 B10560.31;39688 B10560.48;39793 B10560.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08852 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-787231) 33554432, degreeTerms% "08852 1;08855 -\
    1;21868 -1;22789 -1;24807 -1;26821 -1;26447 -1;26887 -1;28214 -1;30812 -1;28146 -1;30558 -1;34\
    868 -1;36847 -1;36800 -1;36898 -1;37909 -1;37970 -1;32211 -1;38164 -1;35007 -1;38204 -1;37073 \
    -1;38737 -1;37163 -1;38778 -1;39181 -1;39259 -1;39337 -1;39428 -1;39506 -1;39597 -1;39688 -1;3\
    9793 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08855 B10560.0;21868 B10560.57;22789 B10560.5;24807 B10560.35;26821 B10560.6;26447 B10560\
      .50;26887 B10560.7;28214 B10560.36;30812 B10560.8;28146 B10560.58;30558 B10560.13;34868 \
      B10560.39;36847 B10560.14;36800 B10560.52;36898 B10560.15;37909 B10560.40;37970 B10560.1\
      6;32211 B10560.59;38164 B10560.100;35007 B10560.43;38204 B10560.22;37073 B10560.103;3873\
      7 B10560.23;37163 B10560.44;38778 B10560.24;39181 B10560.60;39259 B10560.29;39337 B10560\
      .47;39428 B10560.30;39506 B10560.56;39597 B10560.31;39688 B10560.48;39793 B10560.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08852 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1520047) 67108864, degreeTerms% "08852 1;08\
    854 -1;22545 -1;23008 -1;26586 -1;27047 -1;26762 -1;27110 -1;30930 -1;31083 -1;28146 -1;30\
    558 -1;34868 -1;36847 -1;36800 -1;36898 -1;37909 -1;37970 -1;38285 -1;38349 -1;38828 -1;38\
    871 -1;38907 -1;38950 -1;39024 -1;39115 -1;39181 -1;39259 -1;39337 -1;39428 -1;39506 -1;39\
    597 -1;39688 -1;39793 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08854 B10560.0;22545 B10560.65;23008 B10560.9;26586 B10560.37;27047 B10560.123;26762 B105\
      60.51;27110 B10560.11;30930 B10560.38;31083 B10560.12;28146 B10560.58;30558 B10560.13;34\
      868 B10560.39;36847 B10560.14;36800 B10560.52;36898 B10560.15;37909 B10560.40;37970 B105\
      60.16;38285 B10560.66;38349 B10560.25;38828 B10560.113;38871 B10560.111;38907 B10560.114\
      \x3b38950 B10560.112;39024 B10560.46;39115 B10560.28;39181 B10560.60;39259 B10560.29;393\
      37 B10560.47;39428 B10560.30;39506 B10560.56;39597 B10560.31;39688 B10560.48;39793 B1056\
      0.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08852 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1399911) 33554432, degreeTerms% "08852 1;08\
    853 -1;26524 -1;32101 -1;27657 -1;32297 -1;28492 -1;32666 -1;29787 -1;33263 -1;32211 -1;38\
    164 -1;35007 -1;38204 -1;37073 -1;38737 -1;37163 -1;38778 -1;38285 -1;38349 -1;38828 -1;38\
    871 -1;38907 -1;38950 -1;39024 -1;39115 -1;39181 -1;39259 -1;39337 -1;39428 -1;39506 -1;39\
    597 -1;39688 -1;39793 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08853 B10560.0;26524 B10560.63;32101 B10560.17;27657 B10560.41;32297 B10560.18;28492 B105\
      60.53;32666 B10560.19;29787 B10560.42;33263 B10560.20;32211 B10560.59;38164 B10560.100;3\
      5007 B10560.43;38204 B10560.22;37073 B10560.103;38737 B10560.23;37163 B10560.44;38778 B1\
      0560.24;38285 B10560.66;38349 B10560.25;38828 B10560.113;38871 B10560.111;38907 B10560.1\
      14;38950 B10560.112;39024 B10560.46;39115 B10560.28;39181 B10560.60;39259 B10560.29;3933\
      7 B10560.47;39428 B10560.30;39506 B10560.56;39597 B10560.31;39688 B10560.48;39793 B10560\
      .32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02904 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1363731) 33554432, degreeTerms% "02904 1;02905 \
    -1;08865 -1;10135 -1;10597 -1;11378 -1;12667 -1;13216 -1;13696 -1;14145 -1;13550 -1;14629 -1;1\
    4803 -1;15004 -1;14715 -1;14949 -1;15191 -1;15353 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02905 B10560.67;08865 B10560.98;10135 B10560.88;12667 B10560.94;13216 B10560.104;10597 B10560.\
    97;11378 B10560.90;13696 B10560.95;14145 B10560.91;13550 B10560.76;14629 B10560.122;14715 B105\
    60.119;14949 B10560.79;14803 B10560.80;15004 B10560.81;15191 B10560.82;15353 B10560.83"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02904 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-678929) 33554432, degreeTerms% "02904 1;02919 -\
    1;05735 -1;10135 -1;07939 -1;11378 -1;07906 -1;13216 -1;10788 -1;14145 -1;10099 -1;14629 -1;13\
    177 -1;15004 -1;11295 -1;14949 -1;14096 -1;15353 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02919 B10560.67;05735 B10560.84;07906 B10560.106;07939 B10560.107;10788 B10560.87;10099 B10560\
    .69;11295 B10560.71;13177 B10560.108;14096 B10560.75;10135 B10560.88;13216 B10560.104;11378 B1\
    0560.90;14145 B10560.91;14629 B10560.122;14949 B10560.79;15004 B10560.81;15353 B10560.83"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02904 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1185817) 67108864, degreeTerms% "02904 1;02910 \
    -1;06525 -1;10597 -1;07939 -1;11378 -1;10241 -1;13696 -1;10788 -1;14145 -1;12629 -1;14803 -1;1\
    3177 -1;15004 -1;13650 -1;15191 -1;14096 -1;15353 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02910 B10560.67;06525 B10560.96;07939 B10560.107;10241 B10560.120;10788 B10560.87;12629 B10560\
    .72;13177 B10560.108;13650 B10560.118;14096 B10560.75;10597 B10560.97;11378 B10560.90;13696 B1\
    0560.95;14145 B10560.91;14803 B10560.80;15004 B10560.81;15191 B10560.82;15353 B10560.83"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02904 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-74791) 16777216, degreeTerms% "02904 1;0291\
    4 -1;06454 -1;12667 -1;07906 -1;13216 -1;10241 -1;13696 -1;10788 -1;14145 -1;10461 -1;1471\
    5 -1;11295 -1;14949 -1;13650 -1;15191 -1;14096 -1;15353 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02914 B10560.67;06454 B10560.92;07906 B10560.106;10241 B10560.120;10788 B10560.87;10461 B10560\
    .70;11295 B10560.71;13650 B10560.118;14096 B10560.75;12667 B10560.94;13216 B10560.104;13696 B1\
    0560.95;14145 B10560.91;14715 B10560.119;14949 B10560.79;15191 B10560.82;15353 B10560.83"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02904 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-2900263) 67108864, degreeTerms% "02904 1;02907 \
    -1;08728 -1;13550 -1;10099 -1;14629 -1;12629 -1;14803 -1;13177 -1;15004 -1;10461 -1;14715 -1;1\
    1295 -1;14949 -1;13650 -1;15191 -1;14096 -1;15353 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02907 B10560.67;08728 B10560.68;10099 B10560.69;10461 B10560.70;11295 B10560.71;12629 B10560.7\
    2;13177 B10560.108;13650 B10560.118;14096 B10560.75;13550 B10560.76;14629 B10560.122;14715 B10\
    560.119;14949 B10560.79;14803 B10560.80;15004 B10560.81;15191 B10560.82;15353 B10560.83"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08859 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-470991) 33554432, degreeTerms% "08859 1;08865 -\
    1;17816 -1;19594 -1;19652 -1;20987 -1;22793 -1;26822 -1;26896 -1;30814 -1;22998 -1;27045 -1;27\
    101 -1;31082 -1;30561 -1;36849 -1;36901 -1;37971 -1;32102 -1;32298 -1;32674 -1;33264 -1;38165 \
    -1;38205 -1;38738 -1;38779 -1;38348 -1;38872 -1;38951 -1;39116 -1;39260 -1;39429 -1;39598 -1;3\
    9794 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08865 B10560.0;17816 B10560.1;19594 B10560.2;19652 B10560.3;20987 B10560.4;22793 B10560.5;2682\
    2 B10560.6;26896 B10560.7;30814 B10560.8;22998 B10560.9;27045 B10560.123;27101 B10560.11;3108\
    2 B10560.12;30561 B10560.13;36849 B10560.14;36901 B10560.15;37971 B10560.16;32102 B10560.17;32\
    298 B10560.18;32674 B10560.19;33264 B10560.20;38165 B10560.100;38205 B10560.22;38738 B10560.11\
    0;38779 B10560.24;38348 B10560.25;38872 B10560.111;38951 B10560.27;39116 B10560.28;39260 B1056\
    0.29;39429 B10560.30;39598 B10560.31;39794 B10560.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08859 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1145023) 67108864, degreeTerms% "08859 1;0\
    8864 -1;18178 -1;19594 -1;20082 -1;20987 -1;24810 -1;26822 -1;28216 -1;30814 -1;26584 -1;2\
    7045 -1;30929 -1;31082 -1;34869 -1;36849 -1;37910 -1;37971 -1;27658 -1;32298 -1;29788 -1;3\
    3264 -1;35010 -1;38205 -1;37164 -1;38779 -1;38829 -1;38872 -1;39025 -1;39116 -1;39338 -1;3\
    9429 -1;39689 -1;39794 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08864 B10560.0;18178 B10560.33;19594 B10560.2;20082 B10560.34;20987 B10560.4;24810 B10560.35;2\
    6822 B10560.6;28216 B10560.36;30814 B10560.8;26584 B10560.37;27045 B10560.123;30929 B10560.38;\
    31082 B10560.12;34869 B10560.39;36849 B10560.14;37910 B10560.40;37971 B10560.16;27658 B10560.4\
    1;32298 B10560.18;29788 B10560.42;33264 B10560.20;35010 B10560.43;38205 B10560.22;37164 B10560\
    .44;38779 B10560.24;38829 B10560.113;38872 B10560.111;39025 B10560.46;39116 B10560.28;39338 B1\
    0560.47;39429 B10560.30;39689 B10560.48;39794 B10560.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08859 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2486201) 67108864, degreeTerms% "08859 1;0\
    8863 -1;18534 -1;19652 -1;20082 -1;20987 -1;26452 -1;26896 -1;28216 -1;30814 -1;26751 -1;2\
    7101 -1;30929 -1;31082 -1;36806 -1;36901 -1;37910 -1;37971 -1;28507 -1;32674 -1;29788 -1;3\
    3264 -1;37074 -1;38738 -1;37164 -1;38779 -1;38908 -1;38951 -1;39025 -1;39116 -1;39507 -1;3\
    9598 -1;39689 -1;39794 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08863 B10560.0;18534 B10560.49;19652 B10560.3;20082 B10560.34;20987 B10560.4;26452 B10560\
      .50;26896 B10560.7;28216 B10560.36;30814 B10560.8;26751 B10560.51;27101 B10560.11;30929 \
      B10560.38;31082 B10560.12;36806 B10560.52;36901 B10560.15;37910 B10560.40;37971 B10560.1\
      6;28507 B10560.53;32674 B10560.19;29788 B10560.42;33264 B10560.20;37074 B10560.103;3873\
      8 B10560.110;37164 B10560.44;38779 B10560.24;38908 B10560.55;38951 B10560.27;39025 B1056\
      0.46;39116 B10560.28;39507 B10560.56;39598 B10560.31;39689 B10560.48;39794 B10560.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08859 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-421195) 33554432, degreeTerms% "08859 1;08\
    862 -1;21874 -1;22793 -1;24810 -1;26822 -1;26452 -1;26896 -1;28216 -1;30814 -1;28149 -1;30\
    561 -1;34869 -1;36849 -1;36806 -1;36901 -1;37910 -1;37971 -1;32219 -1;38165 -1;35010 -1;38\
    205 -1;37074 -1;38738 -1;37164 -1;38779 -1;39182 -1;39260 -1;39338 -1;39429 -1;39507 -1;39\
    598 -1;39689 -1;39794 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08862 B10560.0;21874 B10560.57;22793 B10560.5;24810 B10560.35;26822 B10560.6;26452 B10560\
      .50;26896 B10560.7;28216 B10560.36;30814 B10560.8;28149 B10560.58;30561 B10560.13;34869 \
      B10560.39;36849 B10560.14;36806 B10560.52;36901 B10560.15;37910 B10560.40;37971 B10560.1\
      6;32219 B10560.59;38165 B10560.100;35010 B10560.43;38205 B10560.22;37074 B10560.103;3873\
      8 B10560.110;37164 B10560.44;38779 B10560.24;39182 B10560.60;39260 B10560.29;39338 B1056\
      0.47;39429 B10560.30;39507 B10560.56;39598 B10560.31;39689 B10560.48;39794 B10560.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08859 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-677353) 33554432, degreeTerms% "08859 1;08\
    861 -1;22535 -1;22998 -1;26584 -1;27045 -1;26751 -1;27101 -1;30929 -1;31082 -1;28149 -1;30\
    561 -1;34869 -1;36849 -1;36806 -1;36901 -1;37910 -1;37971 -1;38270 -1;38348 -1;38829 -1;38\
    872 -1;38908 -1;38951 -1;39025 -1;39116 -1;39182 -1;39260 -1;39338 -1;39429 -1;39507 -1;39\
    598 -1;39689 -1;39794 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08861 B10560.0;22535 B10560.65;22998 B10560.9;26584 B10560.37;27045 B10560.123;26751 B105\
      60.51;27101 B10560.11;30929 B10560.38;31082 B10560.12;28149 B10560.58;30561 B10560.13;34\
      869 B10560.39;36849 B10560.14;36806 B10560.52;36901 B10560.15;37910 B10560.40;37971 B105\
      60.16;38270 B10560.66;38348 B10560.25;38829 B10560.113;38872 B10560.111;38908 B10560.55;\
      38951 B10560.27;39025 B10560.46;39116 B10560.28;39182 B10560.60;39260 B10560.29;39338 B1\
      0560.47;39429 B10560.30;39507 B10560.56;39598 B10560.31;39689 B10560.48;39794 B10560.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08859 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1783221) 33554432, degreeTerms% "08859 1;0\
    8860 -1;26525 -1;32102 -1;27658 -1;32298 -1;28507 -1;32674 -1;29788 -1;33264 -1;32219 -1;3\
    8165 -1;35010 -1;38205 -1;37074 -1;38738 -1;37164 -1;38779 -1;38270 -1;38348 -1;38829 -1;3\
    8872 -1;38908 -1;38951 -1;39025 -1;39116 -1;39182 -1;39260 -1;39338 -1;39429 -1;39507 -1;3\
    9598 -1;39689 -1;39794 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08860 B10560.0;26525 B10560.63;32102 B10560.17;27658 B10560.41;32298 B10560.18;28507 B105\
      60.53;32674 B10560.19;29788 B10560.42;33264 B10560.20;32219 B10560.59;38165 B10560.100;3\
      5010 B10560.43;38205 B10560.22;37074 B10560.103;38738 B10560.110;37164 B10560.44;38779 B\
      10560.24;38270 B10560.66;38348 B10560.25;38829 B10560.113;38872 B10560.111;38908 B10560.\
      55;38951 B10560.27;39025 B10560.46;39116 B10560.28;39182 B10560.60;39260 B10560.29;3933\
      8 B10560.47;39429 B10560.30;39507 B10560.56;39598 B10560.31;39689 B10560.48;39794 B10560\
      .32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02925 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (209563) 67108864, degreeTerms% "02925 1;02926 -\
    1;08872 -1;10143 -1;10688 -1;11398 -1;12713 -1;13290 -1;13771 -1;14211 -1;13463 -1;14602 -1;14\
    829 -1;15018 -1;14721 -1;14956 -1;15198 -1;15360 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02926 B10560.67;08872 B10560.98;10143 B10560.117;12713 B10560.94;13290 B10560.104;10688 B10560\
    .97;11398 B10560.90;13771 B10560.95;14211 B10560.91;13463 B10560.76;14602 B10560.124;14721 B10\
    560.78;14956 B10560.79;14829 B10560.80;15018 B10560.81;15198 B10560.82;15360 B10560.83"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10656
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10672


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02925 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-444027) 67108864, degreeTerms% "02925 1;02940 -\
    1;05742 -1;10143 -1;07984 -1;11398 -1;07950 -1;13290 -1;10826 -1;14211 -1;10053 -1;14602 -1;13\
    234 -1;15018 -1;11302 -1;14956 -1;14172 -1;15360 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02940 B10560.67;05742 B10560.84;07950 B10560.106;07984 B10560.107;10826 B10560.87;10053 B10560\
    .125;11302 B10560.71;13234 B10560.108;14172 B10560.75;10143 B10560.117;13290 B10560.104;11398 \
    B10560.90;14211 B10560.91;14602 B10560.124;14956 B10560.79;15018 B10560.81;15360 B10560.83"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02925 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-509695) 33554432, degreeTerms% "02925 1;02931 -\
    1;06637 -1;10688 -1;07984 -1;11398 -1;10248 -1;13771 -1;10826 -1;14211 -1;12672 -1;14829 -1;13\
    234 -1;15018 -1;13723 -1;15198 -1;14172 -1;15360 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02931 B10560.67;06637 B10560.96;07984 B10560.107;10248 B10560.93;10826 B10560.87;12672 B10560.\
    72;13234 B10560.108;13723 B10560.74;14172 B10560.75;10688 B10560.97;11398 B10560.90;13771 B105\
    60.95;14211 B10560.91;14829 B10560.80;15018 B10560.81;15198 B10560.82;15360 B10560.83"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02925 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (56669) 16777216, degreeTerms% "02925 1;02935 -1;\
    06615 -1;12713 -1;07950 -1;13290 -1;10248 -1;13771 -1;10826 -1;14211 -1;10622 -1;14721 -1;1130\
    2 -1;14956 -1;13723 -1;15198 -1;14172 -1;15360 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02935 B10560.67;06615 B10560.92;07950 B10560.106;10248 B10560.93;10826 B10560.87;10622 B10560.\
    70;11302 B10560.71;13723 B10560.74;14172 B10560.75;12713 B10560.94;13290 B10560.104;13771 B105\
    60.95;14211 B10560.91;14721 B10560.78;14956 B10560.79;15198 B10560.82;15360 B10560.83"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02925 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (527) 131072, degreeTerms% "02925 1;02928 -1;\
    08658 -1;13463 -1;10053 -1;14602 -1;12672 -1;14829 -1;13234 -1;15018 -1;10622 -1;14721 -1;\
    11302 -1;14956 -1;13723 -1;15198 -1;14172 -1;15360 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02928 B10560.67;08658 B10560.68;10053 B10560.125;10622 B10560.70;11302 B10560.71;12672 B10560.\
    72;13234 B10560.108;13723 B10560.74;14172 B10560.75;13463 B10560.76;14602 B10560.124;14721 B10\
    560.78;14956 B10560.79;14829 B10560.80;15018 B10560.81;15198 B10560.82;15360 B10560.83"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08866 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-793869) 67108864, degreeTerms% "08866 1;08872 -\
    1;17817 -1;19595 -1;19659 -1;20988 -1;22806 -1;26829 -1;26902 -1;30816 -1;22989 -1;27036 -1;27\
    112 -1;31074 -1;30575 -1;36850 -1;36907 -1;37972 -1;32106 -1;32303 -1;32693 -1;33269 -1;38170 \
    -1;38209 -1;38743 -1;38784 -1;38343 -1;38869 -1;38952 -1;39117 -1;39261 -1;39430 -1;39599 -1;3\
    9795 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08872 B10560.0;17817 B10560.1;19595 B10560.2;19659 B10560.3;20988 B10560.4;22806 B10560.5;2682\
    9 B10560.6;26902 B10560.7;30816 B10560.8;22989 B10560.9;27036 B10560.123;27112 B10560.11;3107\
    4 B10560.12;30575 B10560.13;36850 B10560.14;36907 B10560.15;37972 B10560.16;32106 B10560.17;32\
    303 B10560.18;32693 B10560.19;33269 B10560.20;38170 B10560.100;38209 B10560.22;38743 B10560.11\
    0;38784 B10560.24;38343 B10560.25;38869 B10560.26;38952 B10560.112;39117 B10560.28;39261 B1056\
    0.29;39430 B10560.30;39599 B10560.31;39795 B10560.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08866 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-533513) 67108864, degreeTerms% "08866 1;08871 -\
    1;18179 -1;19595 -1;20085 -1;20988 -1;24828 -1;26829 -1;28228 -1;30816 -1;26569 -1;27036 -1;30\
    921 -1;31074 -1;34871 -1;36850 -1;37911 -1;37972 -1;27669 -1;32303 -1;29792 -1;33269 -1;35018 \
    -1;38209 -1;37169 -1;38784 -1;38826 -1;38869 -1;39026 -1;39117 -1;39339 -1;39430 -1;39690 -1;3\
    9795 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08871 B10560.0;18179 B10560.33;19595 B10560.2;20085 B10560.34;20988 B10560.4;24828 B10560.35;2\
    6829 B10560.6;28228 B10560.36;30816 B10560.8;26569 B10560.37;27036 B10560.123;30921 B10560.38;\
    31074 B10560.12;34871 B10560.39;36850 B10560.14;37911 B10560.40;37972 B10560.16;27669 B10560.4\
    1;32303 B10560.18;29792 B10560.42;33269 B10560.20;35018 B10560.43;38209 B10560.22;37169 B10560\
    .44;38784 B10560.24;38826 B10560.45;38869 B10560.26;39026 B10560.46;39117 B10560.28;39339 B105\
    60.47;39430 B10560.30;39690 B10560.48;39795 B10560.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08866 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-182143) 33554432, degreeTerms% "08866 1;08870 -\
    1;18556 -1;19659 -1;20085 -1;20988 -1;26457 -1;26902 -1;28228 -1;30816 -1;26767 -1;27112 -1;30\
    921 -1;31074 -1;36813 -1;36907 -1;37911 -1;37972 -1;28523 -1;32693 -1;29792 -1;33269 -1;37079 \
    -1;38743 -1;37169 -1;38784 -1;38909 -1;38952 -1;39026 -1;39117 -1;39508 -1;39599 -1;39690 -1;3\
    9795 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08870 B10560.0;18556 B10560.49;19659 B10560.3;20085 B10560.34;20988 B10560.4;26457 B10560.101;\
    26902 B10560.7;28228 B10560.36;30816 B10560.8;26767 B10560.51;27112 B10560.11;30921 B10560.38;\
    31074 B10560.12;36813 B10560.102;36907 B10560.15;37911 B10560.40;37972 B10560.16;28523 B10560.\
    53;32693 B10560.19;29792 B10560.42;33269 B10560.20;37079 B10560.103;38743 B10560.110;37169 B10\
    560.44;38784 B10560.24;38909 B10560.114;38952 B10560.112;39026 B10560.46;39117 B10560.28;3950\
    8 B10560.56;39599 B10560.31;39690 B10560.48;39795 B10560.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08866 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-59231) 8388608, degreeTerms% "08866 1;0886\
    9 -1;21900 -1;22806 -1;24828 -1;26829 -1;26457 -1;26902 -1;28228 -1;30816 -1;28169 -1;3057\
    5 -1;34871 -1;36850 -1;36813 -1;36907 -1;37911 -1;37972 -1;32259 -1;38170 -1;35018 -1;3820\
    9 -1;37079 -1;38743 -1;37169 -1;38784 -1;39183 -1;39261 -1;39339 -1;39430 -1;39508 -1;3959\
    9 -1;39690 -1;39795 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08869 B10560.0;21900 B10560.57;22806 B10560.5;24828 B10560.35;26829 B10560.6;26457 B10560.101;\
    26902 B10560.7;28228 B10560.36;30816 B10560.8;28169 B10560.58;30575 B10560.13;34871 B10560.39;\
    36850 B10560.14;36813 B10560.102;36907 B10560.15;37911 B10560.40;37972 B10560.16;32259 B10560.\
    59;38170 B10560.100;35018 B10560.43;38209 B10560.22;37079 B10560.103;38743 B10560.110;37169 B1\
    0560.44;38784 B10560.24;39183 B10560.60;39261 B10560.29;39339 B10560.47;39430 B10560.30;39508 \
    B10560.56;39599 B10560.31;39690 B10560.48;39795 B10560.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08866 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-125221) 8388608, degreeTerms% "08866 1;0886\
    8 -1;22522 -1;22989 -1;26569 -1;27036 -1;26767 -1;27112 -1;30921 -1;31074 -1;28169 -1;3057\
    5 -1;34871 -1;36850 -1;36813 -1;36907 -1;37911 -1;37972 -1;38256 -1;38343 -1;38826 -1;3886\
    9 -1;38909 -1;38952 -1;39026 -1;39117 -1;39183 -1;39261 -1;39339 -1;39430 -1;39508 -1;3959\
    9 -1;39690 -1;39795 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08868 B10560.0;22522 B10560.65;22989 B10560.9;26569 B10560.37;27036 B10560.123;26767 B105\
      60.51;27112 B10560.11;30921 B10560.38;31074 B10560.12;28169 B10560.58;30575 B10560.13;34\
      871 B10560.39;36850 B10560.14;36813 B10560.102;36907 B10560.15;37911 B10560.40;37972 B10\
      560.16;38256 B10560.66;38343 B10560.25;38826 B10560.45;38869 B10560.26;38909 B10560.114;\
      38952 B10560.112;39026 B10560.46;39117 B10560.28;39183 B10560.60;39261 B10560.29;39339 B\
      10560.47;39430 B10560.30;39508 B10560.56;39599 B10560.31;39690 B10560.48;39795 B10560.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08866 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-167443) 4194304, degreeTerms% "08866 1;0886\
    7 -1;26532 -1;32106 -1;27669 -1;32303 -1;28523 -1;32693 -1;29792 -1;33269 -1;32259 -1;3817\
    0 -1;35018 -1;38209 -1;37079 -1;38743 -1;37169 -1;38784 -1;38256 -1;38343 -1;38826 -1;3886\
    9 -1;38909 -1;38952 -1;39026 -1;39117 -1;39183 -1;39261 -1;39339 -1;39430 -1;39508 -1;3959\
    9 -1;39690 -1;39795 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08867 B10560.0;26532 B10560.63;32106 B10560.17;27669 B10560.41;32303 B10560.18;28523 B105\
      60.53;32693 B10560.19;29792 B10560.42;33269 B10560.20;32259 B10560.59;38170 B10560.100;3\
      5018 B10560.43;38209 B10560.22;37079 B10560.103;38743 B10560.110;37169 B10560.44;38784 B\
      10560.24;38256 B10560.66;38343 B10560.25;38826 B10560.45;38869 B10560.26;38909 B10560.11\
      4;38952 B10560.112;39026 B10560.46;39117 B10560.28;39183 B10560.60;39261 B10560.29;3933\
      9 B10560.47;39430 B10560.30;39508 B10560.56;39599 B10560.31;39690 B10560.48;39795 B10560\
      .32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02959 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-7764459) 67108864, degreeTerms% "02959 1;0\
    2960 -1;08879 -1;10169 -1;10513 -1;11405 -1;12701 -1;13296 -1;13697 -1;14217 -1;13517 -1;1\
    4630 -1;14835 -1;15029 -1;14746 -1;14982 -1;15220 -1;15382 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02960 B10560.67;08879 B10560.98;10169 B10560.117;12701 B10560.121;13296 B10560.104;10513 B1056\
    0.97;11405 B10560.90;13697 B10560.126;14217 B10560.91;13517 B10560.76;14630 B10560.124;14746 B\
    10560.78;14982 B10560.79;14835 B10560.80;15029 B10560.105;15220 B10560.82;15382 B10560.83"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02959 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-396055) 16777216, degreeTerms% "02959 1;02974 \
    -1;05761 -1;10169 -1;07997 -1;11405 -1;07963 -1;13296 -1;10838 -1;14217 -1;10100 -1;14630 -1;1\
    3254 -1;15029 -1;11321 -1;14982 -1;14184 -1;15382 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02974 B10560.67;05761 B10560.84;07963 B10560.106;07997 B10560.107;10838 B10560.87;10100 B10560\
    .125;11321 B10560.71;13254 B10560.108;14184 B10560.75;10169 B10560.117;13296 B10560.104;11405 \
    B10560.90;14217 B10560.91;14630 B10560.124;14982 B10560.79;15029 B10560.105;15382 B10560.83"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02959 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-351689) 8388608, degreeTerms% "02959 1;02965 -\
    1;06497 -1;10513 -1;07997 -1;11405 -1;10242 -1;13697 -1;10838 -1;14217 -1;12686 -1;14835 -1;13\
    254 -1;15029 -1;13688 -1;15220 -1;14184 -1;15382 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02965 B10560.67;06497 B10560.96;07997 B10560.107;10242 B10560.127;10838 B10560.87;12686 B10560\
    .72;13254 B10560.108;13688 B10560.118;14184 B10560.75;10513 B10560.97;11405 B10560.90;13697 B1\
    0560.126;14217 B10560.91;14835 B10560.80;15029 B10560.105;15220 B10560.82;15382 B10560.83"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02959 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-790181) 67108864, degreeTerms% "02959 1;02969 \
    -1;06489 -1;12701 -1;07963 -1;13296 -1;10242 -1;13697 -1;10838 -1;14217 -1;10496 -1;14746 -1;1\
    1321 -1;14982 -1;13688 -1;15220 -1;14184 -1;15382 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02969 B10560.67;06489 B10560.92;07963 B10560.106;10242 B10560.127;10838 B10560.87;10496 B10560\
    .70;11321 B10560.71;13688 B10560.118;14184 B10560.75;12701 B10560.121;13296 B10560.104;13697 B\
    10560.126;14217 B10560.91;14746 B10560.78;14982 B10560.79;15220 B10560.82;15382 B10560.83"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02959 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-4439313) 67108864, degreeTerms% "02959 1;0\
    2962 -1;08700 -1;13517 -1;10100 -1;14630 -1;12686 -1;14835 -1;13254 -1;15029 -1;10496 -1;1\
    4746 -1;11321 -1;14982 -1;13688 -1;15220 -1;14184 -1;15382 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02962 B10560.67;08700 B10560.68;10100 B10560.125;10496 B10560.70;11321 B10560.71;12686 B10560.\
    72;13254 B10560.108;13688 B10560.118;14184 B10560.75;13517 B10560.76;14630 B10560.124;14746 B1\
    0560.78;14982 B10560.79;14835 B10560.80;15029 B10560.105;15220 B10560.82;15382 B10560.83"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08873 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1612019) 16777216, degreeTerms% "08873 1;0\
    8879 -1;17818 -1;19597 -1;19649 -1;20989 -1;22797 -1;26830 -1;26888 -1;30817 -1;22994 -1;2\
    7042 -1;27109 -1;31078 -1;30566 -1;36853 -1;36899 -1;37974 -1;32107 -1;32304 -1;32667 -1;3\
    3271 -1;38171 -1;38210 -1;38738 -1;38785 -1;38346 -1;38872 -1;38953 -1;39118 -1;39262 -1;3\
    9431 -1;39600 -1;39796 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08879 B10560.0;17818 B10560.1;19597 B10560.2;19649 B10560.3;20989 B10560.4;22797 B10560.5\
      \x3b26830 B10560.6;26888 B10560.7;30817 B10560.8;22994 B10560.9;27042 B10560.123;27109 B\
      10560.11;31078 B10560.12;30566 B10560.13;36853 B10560.14;36899 B10560.15;37974 B10560.16\
      \x3b32107 B10560.17;32304 B10560.18;32667 B10560.19;33271 B10560.20;38171 B10560.100;382\
      10 B10560.22;38738 B10560.23;38785 B10560.24;38346 B10560.25;38872 B10560.26;38953 B1056\
      0.27;39118 B10560.28;39262 B10560.29;39431 B10560.30;39600 B10560.31;39796 B10560.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10672
end
end

/- ENReplay.Batches.Degree.B0167 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows10688


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08873 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-3948765) 33554432, degreeTerms% "08873 1;08\
    878 -1;18183 -1;19597 -1;20087 -1;20989 -1;24831 -1;26830 -1;28229 -1;30817 -1;26575 -1;27\
    042 -1;30926 -1;31078 -1;34875 -1;36853 -1;37913 -1;37974 -1;27670 -1;32304 -1;29794 -1;33\
    271 -1;35020 -1;38210 -1;37171 -1;38785 -1;38829 -1;38872 -1;39027 -1;39118 -1;39340 -1;39\
    431 -1;39691 -1;39796 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08878 B10560.0;18183 B10560.33;19597 B10560.2;20087 B10560.34;20989 B10560.4;24831 B10560.35;2\
    6830 B10560.6;28229 B10560.36;30817 B10560.8;26575 B10560.37;27042 B10560.123;30926 B10560.38;\
    31078 B10560.12;34875 B10560.39;36853 B10560.14;37913 B10560.40;37974 B10560.16;27670 B10560.4\
    1;32304 B10560.18;29794 B10560.42;33271 B10560.20;35020 B10560.43;38210 B10560.22;37171 B10560\
    .44;38785 B10560.24;38829 B10560.45;38872 B10560.26;39027 B10560.46;39118 B10560.28;39340 B105\
    60.47;39431 B10560.30;39691 B10560.48;39796 B10560.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08873 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-4225957) 33554432, degreeTerms% "08873 1;08\
    877 -1;18528 -1;19649 -1;20087 -1;20989 -1;26449 -1;26888 -1;28229 -1;30817 -1;26760 -1;27\
    109 -1;30926 -1;31078 -1;36802 -1;36899 -1;37913 -1;37974 -1;28493 -1;32667 -1;29794 -1;33\
    271 -1;37074 -1;38738 -1;37171 -1;38785 -1;38910 -1;38953 -1;39027 -1;39118 -1;39509 -1;39\
    600 -1;39691 -1;39796 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08877 B10560.0;18528 B10560.49;19649 B10560.3;20087 B10560.34;20989 B10560.4;26449 B10560\
      .50;26888 B10560.7;28229 B10560.36;30817 B10560.8;26760 B10560.51;27109 B10560.11;30926 \
      B10560.38;31078 B10560.12;36802 B10560.52;36899 B10560.15;37913 B10560.40;37974 B10560.1\
      6;28493 B10560.53;32667 B10560.19;29794 B10560.42;33271 B10560.20;37074 B10560.54;38738 \
      B10560.23;37171 B10560.44;38785 B10560.24;38910 B10560.55;38953 B10560.27;39027 B10560.4\
      6;39118 B10560.28;39509 B10560.56;39600 B10560.31;39691 B10560.48;39796 B10560.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08873 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-3352769) 33554432, degreeTerms% "08873 1;08\
    876 -1;21880 -1;22797 -1;24831 -1;26830 -1;26449 -1;26888 -1;28229 -1;30817 -1;28156 -1;30\
    566 -1;34875 -1;36853 -1;36802 -1;36899 -1;37913 -1;37974 -1;32226 -1;38171 -1;35020 -1;38\
    210 -1;37074 -1;38738 -1;37171 -1;38785 -1;39184 -1;39262 -1;39340 -1;39431 -1;39509 -1;39\
    600 -1;39691 -1;39796 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08876 B10560.0;21880 B10560.57;22797 B10560.5;24831 B10560.35;26830 B10560.6;26449 B10560\
      .50;26888 B10560.7;28229 B10560.36;30817 B10560.8;28156 B10560.58;30566 B10560.13;34875 \
      B10560.39;36853 B10560.14;36802 B10560.52;36899 B10560.15;37913 B10560.40;37974 B10560.1\
      6;32226 B10560.59;38171 B10560.100;35020 B10560.43;38210 B10560.22;37074 B10560.54;3873\
      8 B10560.23;37171 B10560.44;38785 B10560.24;39184 B10560.60;39262 B10560.29;39340 B10560\
      .47;39431 B10560.30;39509 B10560.56;39600 B10560.31;39691 B10560.48;39796 B10560.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08873 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-3912769) 33554432, degreeTerms% "08873 1;08\
    875 -1;22530 -1;22994 -1;26575 -1;27042 -1;26760 -1;27109 -1;30926 -1;31078 -1;28156 -1;30\
    566 -1;34875 -1;36853 -1;36802 -1;36899 -1;37913 -1;37974 -1;38265 -1;38346 -1;38829 -1;38\
    872 -1;38910 -1;38953 -1;39027 -1;39118 -1;39184 -1;39262 -1;39340 -1;39431 -1;39509 -1;39\
    600 -1;39691 -1;39796 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08875 B10560.0;22530 B10560.65;22994 B10560.9;26575 B10560.37;27042 B10560.123;26760 B105\
      60.51;27109 B10560.11;30926 B10560.38;31078 B10560.12;28156 B10560.58;30566 B10560.13;34\
      875 B10560.39;36853 B10560.14;36802 B10560.52;36899 B10560.15;37913 B10560.40;37974 B105\
      60.16;38265 B10560.66;38346 B10560.25;38829 B10560.45;38872 B10560.26;38910 B10560.55;38\
      953 B10560.27;39027 B10560.46;39118 B10560.28;39184 B10560.60;39262 B10560.29;39340 B105\
      60.47;39431 B10560.30;39509 B10560.56;39600 B10560.31;39691 B10560.48;39796 B10560.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08873 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-23255767) 67108864, degreeTerms% "08873 1;0\
    8874 -1;26533 -1;32107 -1;27670 -1;32304 -1;28493 -1;32667 -1;29794 -1;33271 -1;32226 -1;3\
    8171 -1;35020 -1;38210 -1;37074 -1;38738 -1;37171 -1;38785 -1;38265 -1;38346 -1;38829 -1;3\
    8872 -1;38910 -1;38953 -1;39027 -1;39118 -1;39184 -1;39262 -1;39340 -1;39431 -1;39509 -1;3\
    9600 -1;39691 -1;39796 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08874 B10560.0;26533 B10560.63;32107 B10560.17;27670 B10560.41;32304 B10560.18;28493 B105\
      60.53;32667 B10560.19;29794 B10560.42;33271 B10560.20;32226 B10560.59;38171 B10560.100;3\
      5020 B10560.43;38210 B10560.22;37074 B10560.54;38738 B10560.23;37171 B10560.44;38785 B10\
      560.24;38265 B10560.66;38346 B10560.25;38829 B10560.45;38872 B10560.26;38910 B10560.55;3\
      8953 B10560.27;39027 B10560.46;39118 B10560.28;39184 B10560.60;39262 B10560.29;39340 B10\
      560.47;39431 B10560.30;39509 B10560.56;39600 B10560.31;39691 B10560.48;39796 B10560.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03001 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-2320825) 67108864, degreeTerms% "03001 1;03002 \
    -1;08886 -1;10176 -1;10604 -1;11411 -1;12720 -1;13302 -1;13778 -1;14224 -1;13470 -1;14619 -1;1\
    4798 -1;15036 -1;14774 -1;15010 -1;15234 -1;15396 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03002 B10560.67;08886 B10560.98;10176 B10560.117;12720 B10560.94;13302 B10560.104;10604 B10560\
    .97;11411 B10560.90;13778 B10560.95;14224 B10560.91;13470 B10560.76;14619 B10560.128;14774 B10\
    560.78;15010 B10560.79;14798 B10560.129;15036 B10560.105;15234 B10560.82;15396 B10560.83"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03001 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-48993) 2097152, degreeTerms% "03001 1;03016 -1;\
    05775 -1;10176 -1;08004 -1;11411 -1;07976 -1;13302 -1;10866 -1;14224 -1;10086 -1;14619 -1;1326\
    8 -1;15036 -1;11334 -1;15010 -1;14203 -1;15396 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03016 B10560.67;05775 B10560.84;07976 B10560.106;08004 B10560.107;10866 B10560.87;10086 B10560\
    .125;11334 B10560.71;13268 B10560.108;14203 B10560.75;10176 B10560.117;13302 B10560.104;11411 \
    B10560.90;14224 B10560.91;14619 B10560.128;15010 B10560.79;15036 B10560.105;15396 B10560.83"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03001 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-384859) 16777216, degreeTerms% "03001 1;03007 -\
    1;06539 -1;10604 -1;08004 -1;11411 -1;10272 -1;13778 -1;10866 -1;14224 -1;12616 -1;14798 -1;13\
    268 -1;15036 -1;13756 -1;15234 -1;14203 -1;15396 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03007 B10560.67;06539 B10560.96;08004 B10560.107;10272 B10560.93;10866 B10560.87;12616 B10560.\
    130;13268 B10560.108;13756 B10560.74;14203 B10560.75;10604 B10560.97;11411 B10560.90;13778 B10\
    560.95;14224 B10560.91;14798 B10560.129;15036 B10560.105;15234 B10560.82;15396 B10560.83"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03001 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-483303) 33554432, degreeTerms% "03001 1;03011 -\
    1;06629 -1;12720 -1;07976 -1;13302 -1;10272 -1;13778 -1;10866 -1;14224 -1;10643 -1;14774 -1;11\
    334 -1;15010 -1;13756 -1;15234 -1;14203 -1;15396 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03011 B10560.67;06629 B10560.92;07976 B10560.106;10272 B10560.93;10866 B10560.87;10643 B10560.\
    70;11334 B10560.71;13756 B10560.74;14203 B10560.75;12720 B10560.94;13302 B10560.104;13778 B105\
    60.95;14224 B10560.91;14774 B10560.78;15010 B10560.79;15234 B10560.82;15396 B10560.83"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03001 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-3355663) 67108864, degreeTerms% "03001 1;03004 \
    -1;08665 -1;13470 -1;10086 -1;14619 -1;12616 -1;14798 -1;13268 -1;15036 -1;10643 -1;14774 -1;1\
    1334 -1;15010 -1;13756 -1;15234 -1;14203 -1;15396 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03004 B10560.67;08665 B10560.68;10086 B10560.125;10643 B10560.70;11334 B10560.71;12616 B10560.\
    130;13268 B10560.108;13756 B10560.74;14203 B10560.75;13470 B10560.76;14619 B10560.128;14774 B1\
    0560.78;15010 B10560.79;14798 B10560.129;15036 B10560.105;15234 B10560.82;15396 B10560.83"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08880 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1151789) 67108864, degreeTerms% "08880 1;0\
    8886 -1;17819 -1;19598 -1;19653 -1;20990 -1;22807 -1;26831 -1;26897 -1;30818 -1;22990 -1;2\
    7040 -1;27100 -1;31077 -1;30576 -1;36855 -1;36902 -1;37975 -1;32108 -1;32305 -1;32675 -1;3\
    3272 -1;38172 -1;38211 -1;38744 -1;38786 -1;38345 -1;38871 -1;38950 -1;39119 -1;39263 -1;3\
    9432 -1;39601 -1;39797 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08886 B10560.0;17819 B10560.1;19598 B10560.2;19653 B10560.3;20990 B10560.4;22807 B10560.5\
      \x3b26831 B10560.6;26897 B10560.7;30818 B10560.8;22990 B10560.9;27040 B10560.123;27100 B\
      10560.11;31077 B10560.12;30576 B10560.13;36855 B10560.14;36902 B10560.15;37975 B10560.16\
      \x3b32108 B10560.17;32305 B10560.18;32675 B10560.19;33272 B10560.20;38172 B10560.100;382\
      11 B10560.22;38744 B10560.23;38786 B10560.24;38345 B10560.25;38871 B10560.26;38950 B1056\
      0.27;39119 B10560.28;39263 B10560.29;39432 B10560.30;39601 B10560.31;39797 B10560.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08880 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1456227) 67108864, degreeTerms% "08880 1;0\
    8885 -1;18184 -1;19598 -1;20088 -1;20990 -1;24834 -1;26831 -1;28231 -1;30818 -1;26573 -1;2\
    7040 -1;30924 -1;31077 -1;34876 -1;36855 -1;37914 -1;37975 -1;27671 -1;32305 -1;29795 -1;3\
    3272 -1;35023 -1;38211 -1;37172 -1;38786 -1;38828 -1;38871 -1;39028 -1;39119 -1;39341 -1;3\
    9432 -1;39692 -1;39797 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08885 B10560.0;18184 B10560.33;19598 B10560.2;20088 B10560.34;20990 B10560.4;24834 B10560.35;2\
    6831 B10560.6;28231 B10560.36;30818 B10560.8;26573 B10560.37;27040 B10560.123;30924 B10560.38;\
    31077 B10560.12;34876 B10560.39;36855 B10560.14;37914 B10560.40;37975 B10560.16;27671 B10560.4\
    1;32305 B10560.18;29795 B10560.42;33272 B10560.20;35023 B10560.43;38211 B10560.22;37172 B10560\
    .44;38786 B10560.24;38828 B10560.45;38871 B10560.26;39028 B10560.46;39119 B10560.28;39341 B105\
    60.47;39432 B10560.30;39692 B10560.48;39797 B10560.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08880 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-4181) 524288, degreeTerms% "08880 1;08884 \
    -1;18535 -1;19653 -1;20088 -1;20990 -1;26454 -1;26897 -1;28231 -1;30818 -1;26749 -1;27100 \
    -1;30924 -1;31077 -1;36808 -1;36902 -1;37914 -1;37975 -1;28508 -1;32675 -1;29795 -1;33272 \
    -1;37080 -1;38744 -1;37172 -1;38786 -1;38907 -1;38950 -1;39028 -1;39119 -1;39510 -1;39601 \
    -1;39692 -1;39797 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08884 B10560.0;18535 B10560.49;19653 B10560.3;20088 B10560.34;20990 B10560.4;26454 B10560\
      .50;26897 B10560.7;28231 B10560.36;30818 B10560.8;26749 B10560.51;27100 B10560.11;30924 \
      B10560.38;31077 B10560.12;36808 B10560.52;36902 B10560.15;37914 B10560.40;37975 B10560.1\
      6;28508 B10560.53;32675 B10560.19;29795 B10560.42;33272 B10560.20;37080 B10560.103;3874\
      4 B10560.23;37172 B10560.44;38786 B10560.24;38907 B10560.55;38950 B10560.27;39028 B10560\
      .46;39119 B10560.28;39510 B10560.56;39601 B10560.31;39692 B10560.48;39797 B10560.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08880 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-235203) 33554432, degreeTerms% "08880 1;08\
    883 -1;21901 -1;22807 -1;24834 -1;26831 -1;26454 -1;26897 -1;28231 -1;30818 -1;28170 -1;30\
    576 -1;34876 -1;36855 -1;36808 -1;36902 -1;37914 -1;37975 -1;32261 -1;38172 -1;35023 -1;38\
    211 -1;37080 -1;38744 -1;37172 -1;38786 -1;39185 -1;39263 -1;39341 -1;39432 -1;39510 -1;39\
    601 -1;39692 -1;39797 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08883 B10560.0;21901 B10560.57;22807 B10560.5;24834 B10560.35;26831 B10560.6;26454 B10560\
      .50;26897 B10560.7;28231 B10560.36;30818 B10560.8;28170 B10560.58;30576 B10560.13;34876 \
      B10560.39;36855 B10560.14;36808 B10560.52;36902 B10560.15;37914 B10560.40;37975 B10560.1\
      6;32261 B10560.59;38172 B10560.100;35023 B10560.43;38211 B10560.22;37080 B10560.103;3874\
      4 B10560.23;37172 B10560.44;38786 B10560.24;39185 B10560.60;39263 B10560.29;39341 B10560\
      .47;39432 B10560.30;39510 B10560.56;39601 B10560.31;39692 B10560.48;39797 B10560.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08880 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-335813) 33554432, degreeTerms% "08880 1;08\
    882 -1;22523 -1;22990 -1;26573 -1;27040 -1;26749 -1;27100 -1;30924 -1;31077 -1;28170 -1;30\
    576 -1;34876 -1;36855 -1;36808 -1;36902 -1;37914 -1;37975 -1;38257 -1;38345 -1;38828 -1;38\
    871 -1;38907 -1;38950 -1;39028 -1;39119 -1;39185 -1;39263 -1;39341 -1;39432 -1;39510 -1;39\
    601 -1;39692 -1;39797 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08882 B10560.0;22523 B10560.65;22990 B10560.9;26573 B10560.37;27040 B10560.123;26749 B105\
      60.51;27100 B10560.11;30924 B10560.38;31077 B10560.12;28170 B10560.58;30576 B10560.13;34\
      876 B10560.39;36855 B10560.14;36808 B10560.52;36902 B10560.15;37914 B10560.40;37975 B105\
      60.16;38257 B10560.66;38345 B10560.25;38828 B10560.45;38871 B10560.26;38907 B10560.55;38\
      950 B10560.27;39028 B10560.46;39119 B10560.28;39185 B10560.60;39263 B10560.29;39341 B105\
      60.47;39432 B10560.30;39510 B10560.56;39601 B10560.31;39692 B10560.48;39797 B10560.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08880 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (71697) 16777216, degreeTerms% "08880 1;0888\
    1 -1;26534 -1;32108 -1;27671 -1;32305 -1;28508 -1;32675 -1;29795 -1;33272 -1;32261 -1;3817\
    2 -1;35023 -1;38211 -1;37080 -1;38744 -1;37172 -1;38786 -1;38257 -1;38345 -1;38828 -1;3887\
    1 -1;38907 -1;38950 -1;39028 -1;39119 -1;39185 -1;39263 -1;39341 -1;39432 -1;39510 -1;3960\
    1 -1;39692 -1;39797 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08881 B10560.0;26534 B10560.63;32108 B10560.17;27671 B10560.41;32305 B10560.18;28508 B105\
      60.53;32675 B10560.19;29795 B10560.42;33272 B10560.20;32261 B10560.59;38172 B10560.100;3\
      5023 B10560.43;38211 B10560.22;37080 B10560.103;38744 B10560.23;37172 B10560.44;38786 B1\
      0560.24;38257 B10560.66;38345 B10560.25;38828 B10560.45;38871 B10560.26;38907 B10560.55;\
      38950 B10560.27;39028 B10560.46;39119 B10560.28;39185 B10560.60;39263 B10560.29;39341 B1\
      0560.47;39432 B10560.30;39510 B10560.56;39601 B10560.31;39692 B10560.48;39797 B10560.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10688
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10704


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03022 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-31935) 4194304, degreeTerms% "03022 1;03023 -1;\
    08893 -1;10182 -1;10478 -1;11425 -1;12676 -1;13321 -1;13664 -1;14243 -1;13622 -1;14635 -1;1483\
    0 -1;15072 -1;14828 -1;15070 -1;15241 -1;15403 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03023 B10560.67;08893 B10560.98;10182 B10560.88;12676 B10560.121;13321 B10560.104;10478 B10560\
    .97;11425 B10560.90;13664 B10560.126;14243 B10560.91;13622 B10560.76;14635 B10560.77;14828 B10\
    560.119;15070 B10560.79;14830 B10560.129;15072 B10560.105;15241 B10560.82;15403 B10560.83"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03022 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-375607) 33554432, degreeTerms% "03022 1;03031 -\
    1;05799 -1;10182 -1;08024 -1;11425 -1;08023 -1;13321 -1;10873 -1;14243 -1;10179 -1;14635 -1;13\
    320 -1;15072 -1;11422 -1;15070 -1;14242 -1;15403 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03031 B10560.67;05799 B10560.84;08023 B10560.106;08024 B10560.107;10873 B10560.87;10179 B10560\
    .69;11422 B10560.71;13320 B10560.108;14242 B10560.75;10182 B10560.88;13321 B10560.104;11425 B1\
    0560.90;14243 B10560.91;14635 B10560.77;15070 B10560.79;15072 B10560.105;15403 B10560.83"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03022 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-166229) 16777216, degreeTerms% "03022 1;03026 -\
    1;06462 -1;10478 -1;08024 -1;11425 -1;10218 -1;13664 -1;10873 -1;14243 -1;12673 -1;14830 -1;13\
    320 -1;15072 -1;13662 -1;15241 -1;14242 -1;15403 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03026 B10560.67;06462 B10560.96;08024 B10560.107;10218 B10560.127;10873 B10560.87;12673 B10560\
    .130;13320 B10560.108;13662 B10560.118;14242 B10560.75;10478 B10560.97;11425 B10560.90;13664 B\
    10560.126;14243 B10560.91;14830 B10560.129;15072 B10560.105;15241 B10560.82;15403 B10560.83"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03022 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-158435) 67108864, degreeTerms% "03022 1;03027 -\
    1;06461 -1;12676 -1;08023 -1;13321 -1;10218 -1;13664 -1;10873 -1;14243 -1;10475 -1;14828 -1;11\
    422 -1;15070 -1;13662 -1;15241 -1;14242 -1;15403 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03027 B10560.109;06461 B10560.92;08023 B10560.106;10218 B10560.127;10873 B10560.87;10475 B1056\
    0.70;11422 B10560.71;13662 B10560.118;14242 B10560.75;12676 B10560.121;13321 B10560.104;13664 \
    B10560.126;14243 B10560.91;14828 B10560.119;15070 B10560.79;15241 B10560.82;15403 B10560.83"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03022 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-401441) 33554432, degreeTerms% "03022 1;03024 -\
    1;08889 -1;13622 -1;10179 -1;14635 -1;12673 -1;14830 -1;13320 -1;15072 -1;10475 -1;14828 -1;11\
    422 -1;15070 -1;13662 -1;15241 -1;14242 -1;15403 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03024 B10560.109;08889 B10560.68;10179 B10560.69;10475 B10560.70;11422 B10560.71;12673 B10560.\
    130;13320 B10560.108;13662 B10560.118;14242 B10560.75;13622 B10560.76;14635 B10560.77;14828 B1\
    0560.119;15070 B10560.79;14830 B10560.129;15072 B10560.105;15241 B10560.82;15403 B10560.83"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08887 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-45177) 8388608, degreeTerms% "08887 1;0889\
    3 -1;17820 -1;19602 -1;19645 -1;20991 -1;22794 -1;26833 -1;26884 -1;30820 -1;23009 -1;2705\
    0 -1;27108 -1;31092 -1;30564 -1;36859 -1;36896 -1;37976 -1;32112 -1;32310 -1;32663 -1;3328\
    4 -1;38176 -1;38215 -1;38735 -1;38790 -1;38352 -1;38873 -1;38952 -1;39120 -1;39264 -1;3943\
    3 -1;39602 -1;39798 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08893 B10560.0;17820 B10560.1;19602 B10560.2;19645 B10560.3;20991 B10560.4;22794 B10560.5;2683\
    3 B10560.6;26884 B10560.7;30820 B10560.8;23009 B10560.9;27050 B10560.10;27108 B10560.11;31092 \
    B10560.12;30564 B10560.13;36859 B10560.14;36896 B10560.15;37976 B10560.16;32112 B10560.17;3231\
    0 B10560.18;32663 B10560.19;33284 B10560.20;38176 B10560.100;38215 B10560.22;38735 B10560.23;3\
    8790 B10560.24;38352 B10560.25;38873 B10560.111;38952 B10560.27;39120 B10560.28;39264 B10560.2\
    9;39433 B10560.30;39602 B10560.31;39798 B10560.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08887 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1414065) 67108864, degreeTerms% "08887 1;08\
    892 -1;18197 -1;19602 -1;20092 -1;20991 -1;24846 -1;26833 -1;28235 -1;30820 -1;26596 -1;27\
    050 -1;30936 -1;31092 -1;34896 -1;36859 -1;37918 -1;37976 -1;27675 -1;32310 -1;29805 -1;33\
    284 -1;35032 -1;38215 -1;37184 -1;38790 -1;38830 -1;38873 -1;39029 -1;39120 -1;39342 -1;39\
    433 -1;39693 -1;39798 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08892 B10560.0;18197 B10560.33;19602 B10560.2;20092 B10560.34;20991 B10560.4;24846 B10560\
      .35;26833 B10560.6;28235 B10560.36;30820 B10560.8;26596 B10560.37;27050 B10560.10;30936 \
      B10560.38;31092 B10560.12;34896 B10560.39;36859 B10560.14;37918 B10560.40;37976 B10560.1\
      6;27675 B10560.41;32310 B10560.18;29805 B10560.42;33284 B10560.20;35032 B10560.43;38215 \
      B10560.22;37184 B10560.44;38790 B10560.24;38830 B10560.113;38873 B10560.111;39029 B10560\
      .46;39120 B10560.28;39342 B10560.47;39433 B10560.30;39693 B10560.48;39798 B10560.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08887 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-103619) 33554432, degreeTerms% "08887 1;08891 -\
    1;18521 -1;19645 -1;20092 -1;20991 -1;26443 -1;26884 -1;28235 -1;30820 -1;26758 -1;27108 -1;30\
    936 -1;31092 -1;36796 -1;36896 -1;37918 -1;37976 -1;28488 -1;32663 -1;29805 -1;33284 -1;37071 \
    -1;38735 -1;37184 -1;38790 -1;38909 -1;38952 -1;39029 -1;39120 -1;39511 -1;39602 -1;39693 -1;3\
    9798 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08891 B10560.0;18521 B10560.49;19645 B10560.3;20092 B10560.34;20991 B10560.4;26443 B10560\
      .50;26884 B10560.7;28235 B10560.36;30820 B10560.8;26758 B10560.51;27108 B10560.11;30936 \
      B10560.38;31092 B10560.12;36796 B10560.52;36896 B10560.15;37918 B10560.40;37976 B10560.1\
      6;28488 B10560.53;32663 B10560.19;29805 B10560.42;33284 B10560.20;37071 B10560.54;38735 \
      B10560.23;37184 B10560.44;38790 B10560.24;38909 B10560.55;38952 B10560.27;39029 B10560.4\
      6;39120 B10560.28;39511 B10560.56;39602 B10560.31;39693 B10560.48;39798 B10560.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08887 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-375137) 67108864, degreeTerms% "08887 1;08890 -\
    1;21875 -1;22794 -1;24846 -1;26833 -1;26443 -1;26884 -1;28235 -1;30820 -1;28154 -1;30564 -1;34\
    896 -1;36859 -1;36796 -1;36896 -1;37918 -1;37976 -1;32220 -1;38176 -1;35032 -1;38215 -1;37071 \
    -1;38735 -1;37184 -1;38790 -1;39186 -1;39264 -1;39342 -1;39433 -1;39511 -1;39602 -1;39693 -1;3\
    9798 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08890 B10560.0;21875 B10560.57;22794 B10560.5;24846 B10560.35;26833 B10560.6;26443 B10560\
      .50;26884 B10560.7;28235 B10560.36;30820 B10560.8;28154 B10560.58;30564 B10560.13;34896 \
      B10560.39;36859 B10560.14;36796 B10560.52;36896 B10560.15;37918 B10560.40;37976 B10560.1\
      6;32220 B10560.59;38176 B10560.100;35032 B10560.43;38215 B10560.22;37071 B10560.54;3873\
      5 B10560.23;37184 B10560.44;38790 B10560.24;39186 B10560.60;39264 B10560.29;39342 B10560\
      .47;39433 B10560.30;39511 B10560.56;39602 B10560.31;39693 B10560.48;39798 B10560.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08887 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-729031) 67108864, degreeTerms% "08887 1;08889 -\
    1;22546 -1;23009 -1;26596 -1;27050 -1;26758 -1;27108 -1;30936 -1;31092 -1;28154 -1;30564 -1;34\
    896 -1;36859 -1;36796 -1;36896 -1;37918 -1;37976 -1;38286 -1;38352 -1;38830 -1;38873 -1;38909 \
    -1;38952 -1;39029 -1;39120 -1;39186 -1;39264 -1;39342 -1;39433 -1;39511 -1;39602 -1;39693 -1;3\
    9798 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08889 B10560.0;22546 B10560.61;23009 B10560.9;26596 B10560.37;27050 B10560.10;26758 B10560.51;\
    27108 B10560.11;30936 B10560.38;31092 B10560.12;28154 B10560.58;30564 B10560.13;34896 B10560.3\
    9;36859 B10560.14;36796 B10560.52;36896 B10560.15;37918 B10560.40;37976 B10560.16;38286 B10560\
    .66;38352 B10560.25;38830 B10560.113;38873 B10560.111;38909 B10560.55;38952 B10560.27;39029 B1\
    0560.46;39120 B10560.28;39186 B10560.60;39264 B10560.29;39342 B10560.47;39433 B10560.30;39511 \
    B10560.56;39602 B10560.31;39693 B10560.48;39798 B10560.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08887 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-388961) 16777216, degreeTerms% "08887 1;08\
    888 -1;26536 -1;32112 -1;27675 -1;32310 -1;28488 -1;32663 -1;29805 -1;33284 -1;32220 -1;38\
    176 -1;35032 -1;38215 -1;37071 -1;38735 -1;37184 -1;38790 -1;38286 -1;38352 -1;38830 -1;38\
    873 -1;38909 -1;38952 -1;39029 -1;39120 -1;39186 -1;39264 -1;39342 -1;39433 -1;39511 -1;39\
    602 -1;39693 -1;39798 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08888 B10560.0;26536 B10560.63;32112 B10560.17;27675 B10560.41;32310 B10560.18;28488 B105\
      60.53;32663 B10560.19;29805 B10560.42;33284 B10560.20;32220 B10560.59;38176 B10560.100;3\
      5032 B10560.43;38215 B10560.22;37071 B10560.54;38735 B10560.23;37184 B10560.44;38790 B10\
      560.24;38286 B10560.66;38352 B10560.25;38830 B10560.113;38873 B10560.111;38909 B10560.55\
      \x3b38952 B10560.27;39029 B10560.46;39120 B10560.28;39186 B10560.60;39264 B10560.29;3934\
      2 B10560.47;39433 B10560.30;39511 B10560.56;39602 B10560.31;39693 B10560.48;39798 B10560\
      .32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03037 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2001047) 67108864, degreeTerms% "03037 1;0\
    3039 -1;08900 -1;10189 -1;10492 -1;11438 -1;12708 -1;13327 -1;13678 -1;14256 -1;13564 -1;1\
    4641 -1;14791 -1;15079 -1;14846 -1;15096 -1;15246 -1;15408 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03039 B10560.67;08900 B10560.68;10189 B10560.69;10492 B10560.70;11438 B10560.71;12708 B10560.1\
    30;13327 B10560.73;13678 B10560.118;14256 B10560.75;13564 B10560.115;14641 B10560.77;14791 B10\
    560.119;15079 B10560.79;14846 B10560.129;15096 B10560.105;15246 B10560.82;15408 B10560.83"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03037 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-2563399) 67108864, degreeTerms% "03037 1;0\
    3051 -1;05805 -1;10189 -1;08031 -1;11438 -1;08036 -1;13327 -1;10886 -1;14256 -1;10193 -1;1\
    4641 -1;13332 -1;15079 -1;11442 -1;15096 -1;14269 -1;15408 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03051 B10560.67;05805 B10560.84;08031 B10560.85;08036 B10560.86;10886 B10560.87;10189 B10560.6\
    9;11438 B10560.71;13327 B10560.73;14256 B10560.75;10193 B10560.88;13332 B10560.89;11442 B10560\
    .90;14269 B10560.91;14641 B10560.77;15079 B10560.79;15096 B10560.105;15408 B10560.83"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03037 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-2474217) 67108864, degreeTerms% "03037 1;0\
    3046 -1;06469 -1;10492 -1;08031 -1;11438 -1;10229 -1;13678 -1;10886 -1;14256 -1;12602 -1;1\
    4791 -1;13332 -1;15079 -1;13702 -1;15246 -1;14269 -1;15408 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03046 B10560.67;06469 B10560.92;08031 B10560.85;10229 B10560.127;10886 B10560.87;10492 B10560.\
    70;11438 B10560.71;13678 B10560.118;14256 B10560.75;12602 B10560.121;13332 B10560.89;13702 B10\
    560.126;14269 B10560.91;14791 B10560.119;15079 B10560.79;15246 B10560.82;15408 B10560.83"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03037 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-549017) 33554432, degreeTerms% "03037 1;03042 \
    -1;06503 -1;12708 -1;08036 -1;13327 -1;10229 -1;13678 -1;10886 -1;14256 -1;10517 -1;14846 -1;1\
    1442 -1;15096 -1;13702 -1;15246 -1;14269 -1;15408 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03042 B10560.67;06503 B10560.96;08036 B10560.86;10229 B10560.127;10886 B10560.87;12708 B10560.\
    130;13327 B10560.73;13678 B10560.118;14256 B10560.75;10517 B10560.97;11442 B10560.90;13702 B10\
    560.126;14269 B10560.91;14846 B10560.129;15096 B10560.105;15246 B10560.82;15408 B10560.83"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03037 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-488009) 33554432, degreeTerms% "03037 1;03038 \
    -1;08749 -1;13564 -1;10193 -1;14641 -1;12602 -1;14791 -1;13332 -1;15079 -1;10517 -1;14846 -1;1\
    1442 -1;15096 -1;13702 -1;15246 -1;14269 -1;15408 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03038 B10560.67;08749 B10560.98;10193 B10560.88;12602 B10560.121;13332 B10560.89;10517 B10560.\
    97;11442 B10560.90;13702 B10560.126;14269 B10560.91;13564 B10560.115;14641 B10560.77;14791 B10\
    560.119;15079 B10560.79;14846 B10560.129;15096 B10560.105;15246 B10560.82;15408 B10560.83"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10704
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10720


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08894 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-5416019) 67108864, degreeTerms% "08894 1;08\
    900 -1;17821 -1;19603 -1;19646 -1;20993 -1;22798 -1;26834 -1;26886 -1;30822 -1;22999 -1;27\
    049 -1;27099 -1;31090 -1;30567 -1;36861 -1;36897 -1;37977 -1;32113 -1;32311 -1;32664 -1;33\
    285 -1;38177 -1;38216 -1;38736 -1;38791 -1;38351 -1;38874 -1;38949 -1;39121 -1;39265 -1;39\
    434 -1;39603 -1;39799 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08900 B10560.0;17821 B10560.1;19603 B10560.2;19646 B10560.3;20993 B10560.4;22798 B10560.5\
      \x3b26834 B10560.6;26886 B10560.7;30822 B10560.8;22999 B10560.9;27049 B10560.10;27099 B1\
      0560.11;31090 B10560.12;30567 B10560.13;36861 B10560.14;36897 B10560.15;37977 B10560.16;\
      32113 B10560.17;32311 B10560.18;32664 B10560.19;33285 B10560.20;38177 B10560.100;38216 B\
      10560.22;38736 B10560.23;38791 B10560.24;38351 B10560.25;38874 B10560.26;38949 B10560.27\
      \x3b39121 B10560.28;39265 B10560.29;39434 B10560.30;39603 B10560.31;39799 B10560.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08894 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2674543) 67108864, degreeTerms% "08894 1;08\
    899 -1;18198 -1;19603 -1;20093 -1;20993 -1;24849 -1;26834 -1;28237 -1;30822 -1;26593 -1;27\
    049 -1;30934 -1;31090 -1;34898 -1;36861 -1;37919 -1;37977 -1;27676 -1;32311 -1;29806 -1;33\
    285 -1;35035 -1;38216 -1;37185 -1;38791 -1;38831 -1;38874 -1;39030 -1;39121 -1;39343 -1;39\
    434 -1;39694 -1;39799 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08899 B10560.0;18198 B10560.33;19603 B10560.2;20093 B10560.34;20993 B10560.4;24849 B10560\
      .35;26834 B10560.6;28237 B10560.36;30822 B10560.8;26593 B10560.37;27049 B10560.10;30934 \
      B10560.38;31090 B10560.12;34898 B10560.39;36861 B10560.14;37919 B10560.40;37977 B10560.1\
      6;27676 B10560.41;32311 B10560.18;29806 B10560.42;33285 B10560.20;35035 B10560.43;38216 \
      B10560.22;37185 B10560.44;38791 B10560.24;38831 B10560.45;38874 B10560.26;39030 B10560.4\
      6;39121 B10560.28;39343 B10560.47;39434 B10560.30;39694 B10560.48;39799 B10560.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08894 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (316797) 67108864, degreeTerms% "08894 1;0889\
    8 -1;18522 -1;19646 -1;20093 -1;20993 -1;26445 -1;26886 -1;28237 -1;30822 -1;26747 -1;2709\
    9 -1;30934 -1;31090 -1;36797 -1;36897 -1;37919 -1;37977 -1;28490 -1;32664 -1;29806 -1;3328\
    5 -1;37072 -1;38736 -1;37185 -1;38791 -1;38906 -1;38949 -1;39030 -1;39121 -1;39512 -1;3960\
    3 -1;39694 -1;39799 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08898 B10560.0;18522 B10560.49;19646 B10560.3;20093 B10560.34;20993 B10560.4;26445 B10560\
      .50;26886 B10560.7;28237 B10560.36;30822 B10560.8;26747 B10560.51;27099 B10560.11;30934 \
      B10560.38;31090 B10560.12;36797 B10560.52;36897 B10560.15;37919 B10560.40;37977 B10560.1\
      6;28490 B10560.53;32664 B10560.19;29806 B10560.42;33285 B10560.20;37072 B10560.54;38736 \
      B10560.23;37185 B10560.44;38791 B10560.24;38906 B10560.55;38949 B10560.27;39030 B10560.4\
      6;39121 B10560.28;39512 B10560.56;39603 B10560.31;39694 B10560.48;39799 B10560.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08894 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1992753) 67108864, degreeTerms% "08894 1;08\
    897 -1;21881 -1;22798 -1;24849 -1;26834 -1;26445 -1;26886 -1;28237 -1;30822 -1;28157 -1;30\
    567 -1;34898 -1;36861 -1;36797 -1;36897 -1;37919 -1;37977 -1;32228 -1;38177 -1;35035 -1;38\
    216 -1;37072 -1;38736 -1;37185 -1;38791 -1;39187 -1;39265 -1;39343 -1;39434 -1;39512 -1;39\
    603 -1;39694 -1;39799 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08897 B10560.0;21881 B10560.57;22798 B10560.5;24849 B10560.35;26834 B10560.6;26445 B10560\
      .50;26886 B10560.7;28237 B10560.36;30822 B10560.8;28157 B10560.58;30567 B10560.13;34898 \
      B10560.39;36861 B10560.14;36797 B10560.52;36897 B10560.15;37919 B10560.40;37977 B10560.1\
      6;32228 B10560.59;38177 B10560.100;35035 B10560.43;38216 B10560.22;37072 B10560.54;3873\
      6 B10560.23;37185 B10560.44;38791 B10560.24;39187 B10560.60;39265 B10560.29;39343 B10560\
      .47;39434 B10560.30;39512 B10560.56;39603 B10560.31;39694 B10560.48;39799 B10560.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08894 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1856753) 67108864, degreeTerms% "08894 1;08\
    896 -1;22537 -1;22999 -1;26593 -1;27049 -1;26747 -1;27099 -1;30934 -1;31090 -1;28157 -1;30\
    567 -1;34898 -1;36861 -1;36797 -1;36897 -1;37919 -1;37977 -1;38273 -1;38351 -1;38831 -1;38\
    874 -1;38906 -1;38949 -1;39030 -1;39121 -1;39187 -1;39265 -1;39343 -1;39434 -1;39512 -1;39\
    603 -1;39694 -1;39799 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08896 B10560.0;22537 B10560.65;22999 B10560.9;26593 B10560.37;27049 B10560.10;26747 B10560.51;\
    27099 B10560.11;30934 B10560.38;31090 B10560.12;28157 B10560.58;30567 B10560.13;34898 B10560.3\
    9;36861 B10560.14;36797 B10560.52;36897 B10560.15;37919 B10560.40;37977 B10560.16;38273 B10560\
    .66;38351 B10560.25;38831 B10560.45;38874 B10560.26;38906 B10560.55;38949 B10560.27;39030 B105\
    60.46;39121 B10560.28;39187 B10560.60;39265 B10560.29;39343 B10560.47;39434 B10560.30;39512 B1\
    0560.56;39603 B10560.31;39694 B10560.48;39799 B10560.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08894 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1108907) 33554432, degreeTerms% "08894 1;08\
    895 -1;26537 -1;32113 -1;27676 -1;32311 -1;28490 -1;32664 -1;29806 -1;33285 -1;32228 -1;38\
    177 -1;35035 -1;38216 -1;37072 -1;38736 -1;37185 -1;38791 -1;38273 -1;38351 -1;38831 -1;38\
    874 -1;38906 -1;38949 -1;39030 -1;39121 -1;39187 -1;39265 -1;39343 -1;39434 -1;39512 -1;39\
    603 -1;39694 -1;39799 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08895 B10560.0;26537 B10560.63;32113 B10560.17;27676 B10560.41;32311 B10560.18;28490 B105\
      60.53;32664 B10560.19;29806 B10560.42;33285 B10560.20;32228 B10560.59;38177 B10560.100;3\
      5035 B10560.43;38216 B10560.22;37072 B10560.54;38736 B10560.23;37185 B10560.44;38791 B10\
      560.24;38273 B10560.66;38351 B10560.25;38831 B10560.45;38874 B10560.26;38906 B10560.55;3\
      8949 B10560.27;39030 B10560.46;39121 B10560.28;39187 B10560.60;39265 B10560.29;39343 B10\
      560.47;39434 B10560.30;39512 B10560.56;39603 B10560.31;39694 B10560.48;39799 B10560.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03058 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-251405) 67108864, degreeTerms% "03058 1;03060 -\
    1;08907 -1;10208 -1;10583 -1;11458 -1;12738 -1;13346 -1;13772 -1;14284 -1;13524 -1;14637 -1;14\
    784 -1;15105 -1;14871 -1;15122 -1;15252 -1;15414 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03060 B10560.67;08907 B10560.68;10208 B10560.69;10583 B10560.70;11458 B10560.71;12738 B10560.7\
    2;13346 B10560.73;13772 B10560.118;14284 B10560.75;13524 B10560.115;14637 B10560.116;14784 B10\
    560.119;15105 B10560.79;14871 B10560.129;15122 B10560.105;15252 B10560.82;15414 B10560.83"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03058 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1396261) 33554432, degreeTerms% "03058 1;03072 \
    -1;05812 -1;10208 -1;08044 -1;11458 -1;08062 -1;13346 -1;10919 -1;14284 -1;10180 -1;14637 -1;1\
    3364 -1;15105 -1;11469 -1;15122 -1;14315 -1;15414 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03072 B10560.67;05812 B10560.84;08044 B10560.85;08062 B10560.86;10919 B10560.87;10208 B10560.6\
    9;11458 B10560.71;13346 B10560.73;14284 B10560.75;10180 B10560.117;13364 B10560.89;11469 B1056\
    0.90;14315 B10560.91;14637 B10560.116;15105 B10560.79;15122 B10560.105;15414 B10560.83"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03058 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-34367) 2097152, degreeTerms% "03058 1;03067 -1;\
    06511 -1;10583 -1;08044 -1;11458 -1;10250 -1;13772 -1;10919 -1;14284 -1;12588 -1;14784 -1;1336\
    4 -1;15105 -1;13803 -1;15252 -1;14315 -1;15414 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03067 B10560.67;06511 B10560.92;08044 B10560.85;10250 B10560.127;10919 B10560.87;10583 B10560.\
    70;11458 B10560.71;13772 B10560.118;14284 B10560.75;12588 B10560.121;13364 B10560.89;13803 B10\
    560.126;14315 B10560.91;14784 B10560.119;15105 B10560.79;15252 B10560.82;15414 B10560.83"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03058 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1531569) 33554432, degreeTerms% "03058 1;03063 \
    -1;06650 -1;12738 -1;08062 -1;13346 -1;10250 -1;13772 -1;10919 -1;14284 -1;10706 -1;14871 -1;1\
    1469 -1;15122 -1;13803 -1;15252 -1;14315 -1;15414 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03063 B10560.67;06650 B10560.96;08062 B10560.86;10250 B10560.127;10919 B10560.87;12738 B10560.\
    72;13346 B10560.73;13772 B10560.118;14284 B10560.75;10706 B10560.97;11469 B10560.90;13803 B105\
    60.126;14315 B10560.91;14871 B10560.129;15122 B10560.105;15252 B10560.82;15414 B10560.83"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03058 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-74195) 8388608, degreeTerms% "03058 1;0305\
    9 -1;08714 -1;13524 -1;10180 -1;14637 -1;12588 -1;14784 -1;13364 -1;15105 -1;10706 -1;1487\
    1 -1;11469 -1;15122 -1;13803 -1;15252 -1;14315 -1;15414 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03059 B10560.67;08714 B10560.98;10180 B10560.117;12588 B10560.121;13364 B10560.89;10706 B10560\
    .97;11469 B10560.90;13803 B10560.126;14315 B10560.91;13524 B10560.115;14637 B10560.116;14784 B\
    10560.119;15105 B10560.79;14871 B10560.129;15122 B10560.105;15252 B10560.82;15414 B10560.83"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08901 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-445397) 33554432, degreeTerms% "08901 1;08\
    907 -1;17822 -1;19604 -1;19650 -1;20994 -1;22808 -1;26836 -1;26895 -1;30824 -1;22995 -1;27\
    048 -1;27097 -1;31089 -1;30579 -1;36862 -1;36900 -1;37978 -1;32117 -1;32316 -1;32672 -1;33\
    290 -1;38180 -1;38220 -1;38743 -1;38794 -1;38350 -1;38873 -1;38948 -1;39122 -1;39266 -1;39\
    435 -1;39604 -1;39800 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08907 B10560.0;17822 B10560.1;19604 B10560.2;19650 B10560.3;20994 B10560.4;22808 B10560.5\
      \x3b26836 B10560.6;26895 B10560.7;30824 B10560.8;22995 B10560.9;27048 B10560.10;27097 B1\
      0560.11;31089 B10560.12;30579 B10560.13;36862 B10560.14;36900 B10560.15;37978 B10560.16;\
      32117 B10560.17;32316 B10560.18;32672 B10560.19;33290 B10560.20;38180 B10560.100;38220 B\
      10560.22;38743 B10560.23;38794 B10560.24;38350 B10560.25;38873 B10560.26;38948 B10560.27\
      \x3b39122 B10560.28;39266 B10560.29;39435 B10560.30;39604 B10560.31;39800 B10560.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08901 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-7399) 524288, degreeTerms% "08901 1;08906 \
    -1;18199 -1;19604 -1;20096 -1;20994 -1;24855 -1;26836 -1;28246 -1;30824 -1;26591 -1;27048 \
    -1;30932 -1;31089 -1;34901 -1;36862 -1;37922 -1;37978 -1;27680 -1;32316 -1;29810 -1;33290 \
    -1;35044 -1;38220 -1;37190 -1;38794 -1;38830 -1;38873 -1;39031 -1;39122 -1;39344 -1;39435 \
    -1;39695 -1;39800 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08906 B10560.0;18199 B10560.33;19604 B10560.2;20096 B10560.34;20994 B10560.4;24855 B10560\
      .35;26836 B10560.6;28246 B10560.36;30824 B10560.8;26591 B10560.37;27048 B10560.10;30932 \
      B10560.38;31089 B10560.12;34901 B10560.39;36862 B10560.14;37922 B10560.40;37978 B10560.1\
      6;27680 B10560.41;32316 B10560.18;29810 B10560.42;33290 B10560.20;35044 B10560.43;38220 \
      B10560.22;37190 B10560.44;38794 B10560.24;38830 B10560.45;38873 B10560.26;39031 B10560.4\
      6;39122 B10560.28;39344 B10560.47;39435 B10560.30;39695 B10560.48;39800 B10560.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08901 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-55525) 4194304, degreeTerms% "08901 1;0890\
    5 -1;18529 -1;19650 -1;20096 -1;20994 -1;26450 -1;26895 -1;28246 -1;30824 -1;26745 -1;2709\
    7 -1;30932 -1;31089 -1;36804 -1;36900 -1;37922 -1;37978 -1;28505 -1;32672 -1;29810 -1;3329\
    0 -1;37079 -1;38743 -1;37190 -1;38794 -1;38905 -1;38948 -1;39031 -1;39122 -1;39513 -1;3960\
    4 -1;39695 -1;39800 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08905 B10560.0;18529 B10560.49;19650 B10560.3;20096 B10560.34;20994 B10560.4;26450 B10560\
      .50;26895 B10560.7;28246 B10560.36;30824 B10560.8;26745 B10560.51;27097 B10560.11;30932 \
      B10560.38;31089 B10560.12;36804 B10560.52;36900 B10560.15;37922 B10560.40;37978 B10560.1\
      6;28505 B10560.53;32672 B10560.19;29810 B10560.42;33290 B10560.20;37079 B10560.54;38743 \
      B10560.23;37190 B10560.44;38794 B10560.24;38905 B10560.55;38948 B10560.27;39031 B10560.4\
      6;39122 B10560.28;39513 B10560.56;39604 B10560.31;39695 B10560.48;39800 B10560.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08901 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1248869) 33554432, degreeTerms% "08901 1;0\
    8904 -1;21902 -1;22808 -1;24855 -1;26836 -1;26450 -1;26895 -1;28246 -1;30824 -1;28175 -1;3\
    0579 -1;34901 -1;36862 -1;36804 -1;36900 -1;37922 -1;37978 -1;32264 -1;38180 -1;35044 -1;3\
    8220 -1;37079 -1;38743 -1;37190 -1;38794 -1;39188 -1;39266 -1;39344 -1;39435 -1;39513 -1;3\
    9604 -1;39695 -1;39800 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08904 B10560.0;21902 B10560.57;22808 B10560.5;24855 B10560.35;26836 B10560.6;26450 B10560\
      .50;26895 B10560.7;28246 B10560.36;30824 B10560.8;28175 B10560.58;30579 B10560.13;34901 \
      B10560.39;36862 B10560.14;36804 B10560.52;36900 B10560.15;37922 B10560.40;37978 B10560.1\
      6;32264 B10560.59;38180 B10560.100;35044 B10560.43;38220 B10560.22;37079 B10560.54;3874\
      3 B10560.23;37190 B10560.44;38794 B10560.24;39188 B10560.60;39266 B10560.29;39344 B10560\
      .47;39435 B10560.30;39513 B10560.56;39604 B10560.31;39695 B10560.48;39800 B10560.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08901 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-217123) 16777216, degreeTerms% "08901 1;08\
    903 -1;22531 -1;22995 -1;26591 -1;27048 -1;26745 -1;27097 -1;30932 -1;31089 -1;28175 -1;30\
    579 -1;34901 -1;36862 -1;36804 -1;36900 -1;37922 -1;37978 -1;38266 -1;38350 -1;38830 -1;38\
    873 -1;38905 -1;38948 -1;39031 -1;39122 -1;39188 -1;39266 -1;39344 -1;39435 -1;39513 -1;39\
    604 -1;39695 -1;39800 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08903 B10560.0;22531 B10560.65;22995 B10560.9;26591 B10560.37;27048 B10560.10;26745 B10560.51;\
    27097 B10560.11;30932 B10560.38;31089 B10560.12;28175 B10560.58;30579 B10560.13;34901 B10560.3\
    9;36862 B10560.14;36804 B10560.52;36900 B10560.15;37922 B10560.40;37978 B10560.16;38266 B10560\
    .66;38350 B10560.25;38830 B10560.45;38873 B10560.26;38905 B10560.55;38948 B10560.27;39031 B105\
    60.46;39122 B10560.28;39188 B10560.60;39266 B10560.29;39344 B10560.47;39435 B10560.30;39513 B1\
    0560.56;39604 B10560.31;39695 B10560.48;39800 B10560.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10720
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10736


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08901 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-713155) 33554432, degreeTerms% "08901 1;08902 -\
    1;26539 -1;32117 -1;27680 -1;32316 -1;28505 -1;32672 -1;29810 -1;33290 -1;32264 -1;38180 -1;35\
    044 -1;38220 -1;37079 -1;38743 -1;37190 -1;38794 -1;38266 -1;38350 -1;38830 -1;38873 -1;38905 \
    -1;38948 -1;39031 -1;39122 -1;39188 -1;39266 -1;39344 -1;39435 -1;39513 -1;39604 -1;39695 -1;3\
    9800 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08902 B10560.0;26539 B10560.63;32117 B10560.17;27680 B10560.41;32316 B10560.18;28505 B105\
      60.53;32672 B10560.19;29810 B10560.42;33290 B10560.20;32264 B10560.59;38180 B10560.100;3\
      5044 B10560.43;38220 B10560.22;37079 B10560.54;38743 B10560.23;37190 B10560.44;38794 B10\
      560.24;38266 B10560.66;38350 B10560.25;38830 B10560.45;38873 B10560.26;38905 B10560.55;3\
      8948 B10560.27;39031 B10560.46;39122 B10560.28;39188 B10560.60;39266 B10560.29;39344 B10\
      560.47;39435 B10560.30;39513 B10560.56;39604 B10560.31;39695 B10560.48;39800 B10560.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03341 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-58141) 8388608, degreeTerms% "03341 1;03344 -1;\
    08914 -1;10731 -1;10875 -1;11639 -1;13419 -1;14106 -1;14245 -1;14422 -1;13832 -1;14885 -1;1504\
    8 -1;15292 -1;15457 -1;15568 -1;15635 -1;15741 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03344 B10560.131;08914 B10560.132;10731 B10560.133;10875 B10560.134;11639 B10560.135;13419 B10\
    560.136;14106 B10560.137;14245 B10560.138;14422 B10560.139;13832 B10560.140;14885 B10560.141;1\
    5048 B10560.142;15292 B10560.143;15457 B10560.144;15568 B10560.145;15635 B10560.146;15741 B105\
    60.147"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03341 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-615131) 67108864, degreeTerms% "03341 1;03353 -\
    1;06859 -1;10731 -1;08160 -1;11639 -1;10796 -1;14106 -1;11683 -1;14422 -1;13236 -1;14885 -1;14\
    555 -1;15292 -1;15017 -1;15568 -1;15361 -1;15741 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03353 B10560.131;06859 B10560.148;08160 B10560.149;10731 B10560.133;11639 B10560.135;10796 B10\
    560.150;11683 B10560.151;14106 B10560.137;14422 B10560.139;13236 B10560.152;14555 B10560.153;1\
    4885 B10560.141;15292 B10560.143;15017 B10560.154;15361 B10560.155;15568 B10560.145;15741 B105\
    60.147"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03341 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-56081) 8388608, degreeTerms% "03341 1;03348 -1;\
    06970 -1;10875 -1;08160 -1;11639 -1;10894 -1;14245 -1;11683 -1;14422 -1;13366 -1;15048 -1;1455\
    5 -1;15292 -1;15103 -1;15635 -1;15361 -1;15741 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03348 B10560.131;06970 B10560.156;08160 B10560.149;10875 B10560.134;11639 B10560.135;10894 B10\
    560.157;11683 B10560.151;14245 B10560.138;14422 B10560.139;13366 B10560.158;14555 B10560.153;1\
    5048 B10560.142;15292 B10560.143;15103 B10560.159;15361 B10560.155;15635 B10560.146;15741 B105\
    60.147"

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03341 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-123787) 16777216, degreeTerms% "03341 1;03343 -\
    1;09051 -1;13419 -1;10796 -1;14106 -1;10894 -1;14245 -1;11683 -1;14422 -1;14040 -1;15457 -1;15\
    017 -1;15568 -1;15103 -1;15635 -1;15361 -1;15741 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03343 B10560.131;09051 B10560.160;10796 B10560.150;10894 B10560.157;11683 B10560.151;13419 B10\
    560.136;14106 B10560.137;14245 B10560.138;14422 B10560.139;14040 B10560.161;15017 B10560.154;1\
    5103 B10560.159;15361 B10560.155;15457 B10560.144;15568 B10560.145;15635 B10560.146;15741 B105\
    60.147"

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03341 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-551805) 67108864, degreeTerms% "03341 1;03342 -\
    1;12104 -1;13832 -1;13236 -1;14885 -1;13366 -1;15048 -1;14555 -1;15292 -1;14040 -1;15457 -1;15\
    017 -1;15568 -1;15103 -1;15635 -1;15361 -1;15741 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03342 B10560.131;12104 B10560.162;13236 B10560.152;13366 B10560.158;14555 B10560.153;13832 B10\
    560.140;14885 B10560.141;15048 B10560.142;15292 B10560.143;14040 B10560.161;15017 B10560.154;1\
    5103 B10560.159;15361 B10560.155;15457 B10560.144;15568 B10560.145;15635 B10560.146;15741 B105\
    60.147"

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
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08908 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (7377) 2097152, degreeTerms% "08908 1;08914 -1;17\
    823 -1;19660 -1;19671 -1;20995 -1;22851 -1;26905 -1;26917 -1;30827 -1;23076 -1;27118 -1;27130 \
    -1;31095 -1;30668 -1;36909 -1;36918 -1;37979 -1;32559 -1;32786 -1;32824 -1;33886 -1;38191 -1;3\
    8760 -1;38766 -1;39808 -1;38404 -1;39045 -1;39057 -1;39861 -1;39977 -1;40155 -1;40164 -1;4031\
    4 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08914 B10560.163;17823 B10560.164;19660 B10560.165;19671 B10560.166;20995 B10560.167;22851 B10\
    560.168;26905 B10560.169;26917 B10560.170;30827 B10560.171;23076 B10560.172;27118 B10560.173;2\
    7130 B10560.174;31095 B10560.175;30668 B10560.176;36909 B10560.177;36918 B10560.178;37979 B105\
    60.179;32559 B10560.180;32786 B10560.181;32824 B10560.182;33886 B10560.183;38191 B10560.184;38\
    760 B10560.185;38766 B10560.186;39808 B10560.187;38404 B10560.188;39045 B10560.189;39057 B1056\
    0.190;39861 B10560.191;39977 B10560.192;40155 B10560.193;40164 B10560.194;40314 B10560.195"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08908 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-11931) 16777216, degreeTerms% "08908 1;0891\
    3 -1;18557 -1;19660 -1;20391 -1;20995 -1;26459 -1;26905 -1;28965 -1;30827 -1;26773 -1;2711\
    8 -1;30939 -1;31095 -1;36817 -1;36909 -1;37924 -1;37979 -1;28720 -1;32786 -1;29950 -1;3388\
    6 -1;37139 -1;38760 -1;37517 -1;39808 -1;38954 -1;39045 -1;39824 -1;39861 -1;40050 -1;4015\
    5 -1;40238 -1;40314 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08913 B10560.163;18557 B10560.196;19660 B10560.165;20391 B10560.197;20995 B10560.167;26459 B10\
    560.198;26905 B10560.169;28965 B10560.199;30827 B10560.171;26773 B10560.200;27118 B10560.173;3\
    0939 B10560.201;31095 B10560.175;36817 B10560.202;36909 B10560.177;37924 B10560.203;37979 B105\
    60.179;28720 B10560.204;32786 B10560.181;29950 B10560.205;33886 B10560.183;37139 B10560.206;38\
    760 B10560.185;37517 B10560.207;39808 B10560.187;38954 B10560.208;39045 B10560.189;39824 B1056\
    0.209;39861 B10560.191;40050 B10560.210;40155 B10560.193;40238 B10560.211;40314 B10560.195"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08908 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (8453) 67108864, degreeTerms% "08908 1;08912 \
    -1;18597 -1;19671 -1;20391 -1;20995 -1;26466 -1;26917 -1;28965 -1;30827 -1;26784 -1;27130 \
    -1;30939 -1;31095 -1;36825 -1;36918 -1;37924 -1;37979 -1;28754 -1;32824 -1;29950 -1;33886 \
    -1;37177 -1;38766 -1;37517 -1;39808 -1;38966 -1;39057 -1;39824 -1;39861 -1;40059 -1;40164 \
    -1;40238 -1;40314 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08912 B10560.163;18597 B10560.212;19671 B10560.166;20391 B10560.197;20995 B10560.167;26466 B10\
    560.213;26917 B10560.170;28965 B10560.199;30827 B10560.171;26784 B10560.214;27130 B10560.174;3\
    0939 B10560.201;31095 B10560.175;36825 B10560.215;36918 B10560.178;37924 B10560.203;37979 B105\
    60.179;28754 B10560.216;32824 B10560.182;29950 B10560.205;33886 B10560.183;37177 B10560.217;38\
    766 B10560.186;37517 B10560.207;39808 B10560.187;38966 B10560.218;39057 B10560.190;39824 B1056\
    0.209;39861 B10560.191;40059 B10560.219;40164 B10560.194;40238 B10560.211;40314 B10560.195"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08908 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-230751) 33554432, degreeTerms% "08908 1;08911 -\
    1;22505 -1;22851 -1;26459 -1;26905 -1;26466 -1;26917 -1;28965 -1;30827 -1;30332 -1;30668 -1;36\
    817 -1;36909 -1;36825 -1;36918 -1;37924 -1;37979 -1;37015 -1;38191 -1;37139 -1;38760 -1;37177 \
    -1;38766 -1;37517 -1;39808 -1;39916 -1;39977 -1;40050 -1;40155 -1;40059 -1;40164 -1;40238 -1;4\
    0314 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08911 B10560.163;22505 B10560.220;22851 B10560.168;26459 B10560.198;26905 B10560.169;26466 B10\
    560.213;26917 B10560.170;28965 B10560.199;30827 B10560.171;30332 B10560.221;30668 B10560.176;3\
    6817 B10560.202;36909 B10560.177;36825 B10560.215;36918 B10560.178;37924 B10560.203;37979 B105\
    60.179;37015 B10560.222;38191 B10560.184;37139 B10560.206;38760 B10560.185;37177 B10560.217;38\
    766 B10560.186;37517 B10560.207;39808 B10560.187;39916 B10560.223;39977 B10560.192;40050 B1056\
    0.210;40155 B10560.193;40059 B10560.219;40164 B10560.194;40238 B10560.211;40314 B10560.195"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08908 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-221541) 67108864, degreeTerms% "08908 1;08\
    910 -1;22578 -1;23076 -1;26773 -1;27118 -1;26784 -1;27130 -1;30939 -1;31095 -1;30332 -1;30\
    668 -1;36817 -1;36909 -1;36825 -1;36918 -1;37924 -1;37979 -1;38353 -1;38404 -1;38954 -1;39\
    045 -1;38966 -1;39057 -1;39824 -1;39861 -1;39916 -1;39977 -1;40050 -1;40155 -1;40059 -1;40\
    164 -1;40238 -1;40314 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08910 B10560.163;22578 B10560.224;23076 B10560.172;26773 B10560.200;27118 B10560.173;26784 B10\
    560.214;27130 B10560.174;30939 B10560.201;31095 B10560.175;30332 B10560.221;30668 B10560.176;3\
    6817 B10560.202;36909 B10560.177;36825 B10560.215;36918 B10560.178;37924 B10560.203;37979 B105\
    60.179;38353 B10560.225;38404 B10560.188;38954 B10560.208;39045 B10560.189;38966 B10560.218;39\
    057 B10560.190;39824 B10560.209;39861 B10560.191;39916 B10560.223;39977 B10560.192;40050 B1056\
    0.210;40155 B10560.193;40059 B10560.219;40164 B10560.194;40238 B10560.211;40314 B10560.195"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08908 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1505683) 67108864, degreeTerms% "08908 1;0\
    8909 -1;28108 -1;32559 -1;28720 -1;32786 -1;28754 -1;32824 -1;29950 -1;33886 -1;37015 -1;3\
    8191 -1;37139 -1;38760 -1;37177 -1;38766 -1;37517 -1;39808 -1;38353 -1;38404 -1;38954 -1;3\
    9045 -1;38966 -1;39057 -1;39824 -1;39861 -1;39916 -1;39977 -1;40050 -1;40155 -1;40059 -1;4\
    0164 -1;40238 -1;40314 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08909 B10560.163;28108 B10560.226;32559 B10560.180;28720 B10560.204;32786 B10560.181;28754 B10\
    560.216;32824 B10560.182;29950 B10560.205;33886 B10560.183;37015 B10560.222;38191 B10560.184;3\
    7139 B10560.206;38760 B10560.185;37177 B10560.217;38766 B10560.186;37517 B10560.207;39808 B105\
    60.187;38353 B10560.225;38404 B10560.188;38954 B10560.208;39045 B10560.189;38966 B10560.218;39\
    057 B10560.190;39824 B10560.209;39861 B10560.191;39916 B10560.223;39977 B10560.192;40050 B1056\
    0.210;40155 B10560.193;40059 B10560.219;40164 B10560.194;40238 B10560.211;40314 B10560.195"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03399 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-477535) 33554432, degreeTerms% "03399 1;03402 \
    -1;08920 -1;10764 -2;11658 -1;13425 -1;14133 -2;14440 -1;13838 -1;14918 -2;15318 -1;15463 -1;1\
    5585 -2;15758 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03402 B10560.131;08920 B10560.132;10764 B10560.133;10764 B10560.227;11658 B10560.135;13425 B10\
    560.228;14133 B10560.137;14133 B10560.138;14440 B10560.139;13838 B10560.140;14918 B10560.141;1\
    4918 B10560.229;15318 B10560.143;15463 B10560.230;15585 B10560.145;15585 B10560.146;15758 B105\
    60.147"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03399 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-535371) 67108864, degreeTerms% "03399 1;03406 \
    -1;06886 -1;10764 -1;08178 -1;11658 -1;10814 -1;14133 -1;11703 -1;14440 -1;13270 -1;14918 -1;1\
    4571 -1;15318 -1;15034 -1;15585 -1;15373 -1;15758 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03406 B10560.231;06886 B10560.148;08178 B10560.149;10764 B10560.133;11658 B10560.135;10814 B10\
    560.150;11703 B10560.151;14133 B10560.137;14440 B10560.139;13270 B10560.152;14571 B10560.153;1\
    4918 B10560.141;15318 B10560.143;15034 B10560.154;15373 B10560.155;15585 B10560.145;15758 B105\
    60.147"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-535371) 67108864, degreeTerms% "03399 1;03406 \
    -1;06886 -1;10764 -1;08178 -1;11658 -1;10814 -1;14133 -1;11703 -1;14440 -1;13270 -1;14918 -1;1\
    4571 -1;15318 -1;15034 -1;15585 -1;15373 -1;15758 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03399 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-150301) 33554432, degreeTerms% "03399 1;03401 \
    -1;09065 -1;13425 -1;10814 -2;14133 -2;11703 -1;14440 -1;14047 -1;15463 -1;15034 -2;15585 -2;1\
    5373 -1;15758 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03401 B10560.131;09065 B10560.160;10814 B10560.150;10814 B10560.157;11703 B10560.151;13425 B10\
    560.228;14133 B10560.137;14133 B10560.138;14440 B10560.139;14047 B10560.161;15034 B10560.154;1\
    5034 B10560.159;15373 B10560.155;15463 B10560.230;15585 B10560.145;15585 B10560.146;15758 B105\
    60.147"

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

end EN.Certificate.ReplayDegreeRows.Rows10736
end
end
