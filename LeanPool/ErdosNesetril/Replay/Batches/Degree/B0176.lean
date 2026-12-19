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
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008


public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskMoves.Rows11136
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size6Mask00956
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P027
public import LeanPool.ErdosNesetril.Replay.Keys.P028
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P065
public import LeanPool.ErdosNesetril.Replay.Keys.P066

public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part004

public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size5Mask00511
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size6Mask01791
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P050

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section

/- ENReplay.Batches.Degree.B0176 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows11264


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03585 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-317049) 67108864, degreeTerms% "03585 1;03594 -\
    1;09213 -1;13692 -1;11297 -1;14938 -1;13717 -1;15225 -1;14950 -1;15601 -1;11508 -1;15160 -1;11\
    855 -1;15549 -1;15170 -1;15817 -1;15554 -1;15870 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03594 B11136.107;09213 B11136.108;11297 B11136.109;11508 B11136.110;11855 B11136.111;13692 B11\
    136.112;14938 B11136.113;15160 B11136.114;15549 B11136.115;13717 B11136.116;14950 B11136.117;1\
    5170 B11136.118;15554 B11136.119;15225 B11136.203;15601 B11136.121;15817 B11136.222;15870 B111\
    36.123"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09251 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1092303) 33554432, degreeTerms% "09251 1;09\
    257 -1;17878 -1;19774 -1;19819 -1;21052 -1;23019 -1;27136 -1;27207 -1;31202 -1;23034 -1;27\
    144 -1;27215 -1;31210 -1;30593 -1;36923 -1;36972 -1;38081 -1;34817 -1;35321 -1;35374 -1;36\
    065 -1;38562 -1;39378 -1;39549 -1;40131 -1;38570 -1;39387 -1;39558 -1;40141 -1;40436 -1;40\
    608 -1;40681 -1;40818 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09257 B11136.139;17878 B11136.140;19774 B11136.141;19819 B11136.142;21052 B11136.143;23019 B11\
    136.144;27136 B11136.145;27207 B11136.218;31202 B11136.147;23034 B11136.148;27144 B11136.149;2\
    7215 B11136.219;31210 B11136.151;30593 B11136.152;36923 B11136.153;36972 B11136.208;38081 B111\
    36.155;34817 B11136.156;35321 B11136.157;35374 B11136.158;36065 B11136.159;38562 B11136.160;39\
    378 B11136.161;39549 B11136.162;40131 B11136.163;38570 B11136.164;39387 B11136.165;39558 B1113\
    6.166;40141 B11136.167;40436 B11136.168;40608 B11136.169;40681 B11136.170;40818 B11136.171"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09251 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-35887) 33554432, degreeTerms% "09251 1;0925\
    6 -1;18903 -1;19774 -1;20966 -1;21052 -1;26668 -1;27136 -1;31035 -1;31202 -1;26675 -1;2714\
    4 -1;31043 -1;31210 -1;35646 -1;36923 -1;38039 -1;38081 -1;34986 -1;35321 -1;35931 -1;3606\
    5 -1;39287 -1;39378 -1;40026 -1;40131 -1;39296 -1;39387 -1;40036 -1;40141 -1;40567 -1;4060\
    8 -1;40742 -1;40818 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09256 B11136.139;18903 B11136.226;19774 B11136.141;20966 B11136.173;21052 B11136.143;26668 B11\
    136.174;27136 B11136.145;31035 B11136.175;31202 B11136.147;26675 B11136.176;27144 B11136.149;3\
    1043 B11136.177;31210 B11136.151;35646 B11136.227;36923 B11136.153;38039 B11136.179;38081 B111\
    36.155;34986 B11136.228;35321 B11136.157;35931 B11136.181;36065 B11136.159;39287 B11136.182;39\
    378 B11136.161;40026 B11136.183;40131 B11136.163;39296 B11136.184;39387 B11136.165;40036 B1113\
    6.185;40141 B11136.167;40567 B11136.186;40608 B11136.169;40742 B11136.187;40818 B11136.171"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09251 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1153279) 67108864, degreeTerms% "09251 1;09\
    255 -1;19349 -1;19819 -1;20966 -1;21052 -1;26849 -1;27207 -1;31035 -1;31202 -1;26866 -1;27\
    215 -1;31043 -1;31210 -1;36873 -1;36972 -1;38039 -1;38081 -1;35213 -1;35374 -1;35931 -1;36\
    065 -1;39458 -1;39549 -1;40026 -1;40131 -1;39467 -1;39558 -1;40036 -1;40141 -1;40644 -1;40\
    681 -1;40742 -1;40818 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09255 B11136.139;19349 B11136.188;19819 B11136.142;20966 B11136.173;21052 B11136.143;26849 B11\
    136.189;27207 B11136.218;31035 B11136.175;31202 B11136.147;26866 B11136.190;27215 B11136.219;3\
    1043 B11136.177;31210 B11136.151;36873 B11136.191;36972 B11136.208;38039 B11136.179;38081 B111\
    36.155;35213 B11136.192;35374 B11136.158;35931 B11136.181;36065 B11136.159;39458 B11136.193;39\
    549 B11136.162;40026 B11136.183;40131 B11136.163;39467 B11136.194;39558 B11136.166;40036 B1113\
    6.185;40141 B11136.167;40644 B11136.195;40681 B11136.170;40742 B11136.187;40818 B11136.171"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09251 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-49125) 2097152, degreeTerms% "09251 1;0925\
    4 -1;22551 -1;23019 -1;26668 -1;27136 -1;26849 -1;27207 -1;31035 -1;31202 -1;28924 -1;3059\
    3 -1;35646 -1;36923 -1;36873 -1;36972 -1;38039 -1;38081 -1;38509 -1;38562 -1;39287 -1;3937\
    8 -1;39458 -1;39549 -1;40026 -1;40131 -1;40381 -1;40436 -1;40567 -1;40608 -1;40644 -1;4068\
    1 -1;40742 -1;40818 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09254 B11136.139;22551 B11136.225;23019 B11136.144;26668 B11136.174;27136 B11136.145;26849 B11\
    136.189;27207 B11136.218;31035 B11136.175;31202 B11136.147;28924 B11136.198;30593 B11136.152;3\
    5646 B11136.227;36923 B11136.153;36873 B11136.191;36972 B11136.208;38039 B11136.179;38081 B111\
    36.155;38509 B11136.211;38562 B11136.160;39287 B11136.182;39378 B11136.161;39458 B11136.193;39\
    549 B11136.162;40026 B11136.183;40131 B11136.163;40381 B11136.200;40436 B11136.168;40567 B1113\
    6.186;40608 B11136.169;40644 B11136.195;40681 B11136.170;40742 B11136.187;40818 B11136.171"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09251 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-979887) 67108864, degreeTerms% "09251 1;09253 -\
    1;22557 -1;23034 -1;26675 -1;27144 -1;26866 -1;27215 -1;31043 -1;31210 -1;28924 -1;30593 -1;35\
    646 -1;36923 -1;36873 -1;36972 -1;38039 -1;38081 -1;38503 -1;38570 -1;39296 -1;39387 -1;39467 \
    -1;39558 -1;40036 -1;40141 -1;40381 -1;40436 -1;40567 -1;40608 -1;40644 -1;40681 -1;40742 -1;4\
    0818 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09253 B11136.139;22557 B11136.229;23034 B11136.148;26675 B11136.176;27144 B11136.149;26866 B11\
    136.190;27215 B11136.219;31043 B11136.177;31210 B11136.151;28924 B11136.198;30593 B11136.152;3\
    5646 B11136.227;36923 B11136.153;36873 B11136.191;36972 B11136.208;38039 B11136.179;38081 B111\
    36.155;38503 B11136.230;38570 B11136.164;39296 B11136.184;39387 B11136.165;39467 B11136.194;39\
    558 B11136.166;40036 B11136.185;40141 B11136.167;40381 B11136.200;40436 B11136.168;40567 B1113\
    6.186;40608 B11136.169;40644 B11136.195;40681 B11136.170;40742 B11136.187;40818 B11136.171"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09251 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-925865) 67108864, degreeTerms% "09251 1;09252 -\
    1;34733 -1;34817 -1;34986 -1;35321 -1;35213 -1;35374 -1;35931 -1;36065 -1;38509 -1;38562 -1;39\
    287 -1;39378 -1;39458 -1;39549 -1;40026 -1;40131 -1;38503 -1;38570 -1;39296 -1;39387 -1;39467 \
    -1;39558 -1;40036 -1;40141 -1;40381 -1;40436 -1;40567 -1;40608 -1;40644 -1;40681 -1;40742 -1;4\
    0818 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09252 B11136.139;34733 B11136.201;34817 B11136.156;34986 B11136.228;35321 B11136.157;35213 B11\
    136.192;35374 B11136.158;35931 B11136.181;36065 B11136.159;38509 B11136.211;38562 B11136.160;3\
    9287 B11136.182;39378 B11136.161;39458 B11136.193;39549 B11136.162;40026 B11136.183;40131 B111\
    36.163;38503 B11136.230;38570 B11136.164;39296 B11136.184;39387 B11136.165;39467 B11136.194;39\
    558 B11136.166;40036 B11136.185;40141 B11136.167;40381 B11136.200;40436 B11136.168;40567 B1113\
    6.186;40608 B11136.169;40644 B11136.195;40681 B11136.170;40742 B11136.187;40818 B11136.171"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03617 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-654543) 33554432, degreeTerms% "03617 1;03618 -\
    1;09264 -1;11446 -1;11550 -1;11897 -1;13640 -1;15054 -1;15157 -1;15656 -1;13768 -1;15100 -1;15\
    214 -1;15686 -1;15142 -1;15648 -1;15804 -1;15880 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03618 B11136.107;09264 B11136.207;11446 B11136.128;13640 B11136.116;15054 B11136.117;13768 B11\
    136.221;15100 B11136.220;15142 B11136.217;15648 B11136.119;11550 B11136.138;11897 B11136.130;1\
    5157 B11136.203;15656 B11136.121;15214 B11136.206;15686 B11136.131;15804 B11136.204;15880 B111\
    36.123"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03617 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-579421) 67108864, degreeTerms% "03617 1;03628 -\
    1;08530 -1;11446 -1;11445 -1;11897 -1;11430 -1;15054 -1;15052 -1;15656 -1;11477 -1;15100 -1;15\
    098 -1;15686 -1;11890 -1;15648 -1;15646 -1;15880 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03628 B11136.107;08530 B11136.124;11430 B11136.109;11477 B11136.125;11890 B11136.111;11445 B11\
    136.126;15052 B11136.113;15098 B11136.210;15646 B11136.115;11446 B11136.128;15054 B11136.117;1\
    5100 B11136.220;15648 B11136.119;11897 B11136.130;15656 B11136.121;15686 B11136.131;15880 B111\
    36.123"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03617 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-87607) 16777216, degreeTerms% "03617 1;0361\
    9 -1;09262 -1;11550 -1;11445 -1;11897 -1;13637 -1;15157 -1;15052 -1;15656 -1;13765 -1;1521\
    4 -1;15098 -1;15686 -1;15140 -1;15804 -1;15646 -1;15880 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03619 B11136.107;09262 B11136.137;11445 B11136.126;13637 B11136.112;15052 B11136.113;13765 B11\
    136.205;15098 B11136.210;15140 B11136.216;15646 B11136.115;11550 B11136.138;11897 B11136.130;1\
    5157 B11136.203;15656 B11136.121;15214 B11136.206;15686 B11136.131;15804 B11136.204;15880 B111\
    36.123"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03617 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-226137) 33554432, degreeTerms% "03617 1;03624 \
    -1;09226 -1;13640 -1;11430 -1;15054 -1;13637 -1;15157 -1;15052 -1;15656 -1;11534 -1;15142 -1;1\
    1890 -1;15648 -1;15140 -1;15804 -1;15646 -1;15880 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03624 B11136.107;09226 B11136.108;11430 B11136.109;11534 B11136.110;11890 B11136.111;13637 B11\
    136.112;15052 B11136.113;15140 B11136.216;15646 B11136.115;13640 B11136.116;15054 B11136.117;1\
    5142 B11136.217;15648 B11136.119;15157 B11136.203;15656 B11136.121;15804 B11136.204;15880 B111\
    36.123"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03617 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-220447) 67108864, degreeTerms% "03617 1;03621 \
    -1;09354 -1;13768 -1;11477 -1;15100 -1;13765 -1;15214 -1;15098 -1;15686 -1;11534 -1;15142 -1;1\
    1890 -1;15648 -1;15140 -1;15804 -1;15646 -1;15880 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03621 B11136.107;09354 B11136.132;11477 B11136.125;11534 B11136.110;11890 B11136.111;13765 B11\
    136.205;15098 B11136.210;15140 B11136.216;15646 B11136.115;13768 B11136.221;15100 B11136.220;1\
    5142 B11136.217;15648 B11136.119;15214 B11136.206;15686 B11136.131;15804 B11136.204;15880 B111\
    36.123"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09258 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-943101) 67108864, degreeTerms% "09258 1;09\
    264 -1;17879 -1;19776 -1;19815 -1;21053 -1;23016 -1;27138 -1;27201 -1;31203 -1;23039 -1;27\
    150 -1;27213 -1;31213 -1;30591 -1;36927 -1;36968 -1;38082 -1;34818 -1;35322 -1;35371 -1;36\
    067 -1;38563 -1;39379 -1;39546 -1;40132 -1;38573 -1;39390 -1;39557 -1;40144 -1;40437 -1;40\
    609 -1;40678 -1;40819 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09264 B11136.139;17879 B11136.140;19776 B11136.141;19815 B11136.142;21053 B11136.143;23016 B11\
    136.144;27138 B11136.145;27201 B11136.218;31203 B11136.147;23039 B11136.148;27150 B11136.149;2\
    7213 B11136.219;31213 B11136.151;30591 B11136.152;36927 B11136.153;36968 B11136.208;38082 B111\
    36.155;34818 B11136.156;35322 B11136.157;35371 B11136.158;36067 B11136.159;38563 B11136.160;39\
    379 B11136.161;39546 B11136.162;40132 B11136.163;38573 B11136.164;39390 B11136.165;39557 B1113\
    6.166;40144 B11136.167;40437 B11136.168;40609 B11136.169;40678 B11136.170;40819 B11136.171"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09258 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-201579) 16777216, degreeTerms% "09258 1;09\
    263 -1;18914 -1;19776 -1;20968 -1;21053 -1;26670 -1;27138 -1;31036 -1;31203 -1;26681 -1;27\
    150 -1;31048 -1;31213 -1;35661 -1;36927 -1;38041 -1;38082 -1;34996 -1;35322 -1;35933 -1;36\
    067 -1;39288 -1;39379 -1;40027 -1;40132 -1;39299 -1;39390 -1;40039 -1;40144 -1;40568 -1;40\
    609 -1;40743 -1;40819 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09263 B11136.139;18914 B11136.172;19776 B11136.141;20968 B11136.173;21053 B11136.143;26670 B11\
    136.174;27138 B11136.145;31036 B11136.175;31203 B11136.147;26681 B11136.176;27150 B11136.149;3\
    1048 B11136.177;31213 B11136.151;35661 B11136.178;36927 B11136.153;38041 B11136.179;38082 B111\
    36.155;34996 B11136.180;35322 B11136.157;35933 B11136.181;36067 B11136.159;39288 B11136.182;39\
    379 B11136.161;40027 B11136.183;40132 B11136.163;39299 B11136.184;39390 B11136.165;40039 B1113\
    6.185;40144 B11136.167;40568 B11136.186;40609 B11136.169;40743 B11136.187;40819 B11136.171"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09258 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1640785) 33554432, degreeTerms% "09258 1;0\
    9262 -1;19345 -1;19815 -1;20968 -1;21053 -1;26843 -1;27201 -1;31036 -1;31203 -1;26864 -1;2\
    7213 -1;31048 -1;31213 -1;36867 -1;36968 -1;38041 -1;38082 -1;35210 -1;35371 -1;35933 -1;3\
    6067 -1;39455 -1;39546 -1;40027 -1;40132 -1;39466 -1;39557 -1;40039 -1;40144 -1;40641 -1;4\
    0678 -1;40743 -1;40819 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09262 B11136.139;19345 B11136.188;19815 B11136.142;20968 B11136.173;21053 B11136.143;26843 B11\
    136.189;27201 B11136.218;31036 B11136.175;31203 B11136.147;26864 B11136.190;27213 B11136.219;3\
    1048 B11136.177;31213 B11136.151;36867 B11136.191;36968 B11136.208;38041 B11136.179;38082 B111\
    36.155;35210 B11136.192;35371 B11136.158;35933 B11136.181;36067 B11136.159;39455 B11136.193;39\
    546 B11136.162;40027 B11136.183;40132 B11136.163;39466 B11136.194;39557 B11136.166;40039 B1113\
    6.185;40144 B11136.167;40641 B11136.195;40678 B11136.170;40743 B11136.187;40819 B11136.171"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09258 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-224769) 8388608, degreeTerms% "09258 1;09261 -\
    1;22549 -1;23016 -1;26670 -1;27138 -1;26843 -1;27201 -1;31036 -1;31203 -1;28921 -1;30591 -1;35\
    661 -1;36927 -1;36867 -1;36968 -1;38041 -1;38082 -1;38506 -1;38563 -1;39288 -1;39379 -1;39455 \
    -1;39546 -1;40027 -1;40132 -1;40382 -1;40437 -1;40568 -1;40609 -1;40641 -1;40678 -1;40743 -1;4\
    0819 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09261 B11136.139;22549 B11136.225;23016 B11136.144;26670 B11136.174;27138 B11136.145;26843 B11\
    136.189;27201 B11136.218;31036 B11136.175;31203 B11136.147;28921 B11136.198;30591 B11136.152;3\
    5661 B11136.178;36927 B11136.153;36867 B11136.191;36968 B11136.208;38041 B11136.179;38082 B111\
    36.155;38506 B11136.211;38563 B11136.160;39288 B11136.182;39379 B11136.161;39455 B11136.193;39\
    546 B11136.162;40027 B11136.183;40132 B11136.163;40382 B11136.200;40437 B11136.168;40568 B1113\
    6.186;40609 B11136.169;40641 B11136.195;40678 B11136.170;40743 B11136.187;40819 B11136.171"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11264
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11280


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09258 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-541971) 33554432, degreeTerms% "09258 1;09260 -\
    1;22568 -1;23039 -1;26681 -1;27150 -1;26864 -1;27213 -1;31048 -1;31213 -1;28921 -1;30591 -1;35\
    661 -1;36927 -1;36867 -1;36968 -1;38041 -1;38082 -1;38518 -1;38573 -1;39299 -1;39390 -1;39466 \
    -1;39557 -1;40039 -1;40144 -1;40382 -1;40437 -1;40568 -1;40609 -1;40641 -1;40678 -1;40743 -1;4\
    0819 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09260 B11136.139;22568 B11136.209;23039 B11136.148;26681 B11136.176;27150 B11136.149;26864 B11\
    136.190;27213 B11136.219;31048 B11136.177;31213 B11136.151;28921 B11136.198;30591 B11136.152;3\
    5661 B11136.178;36927 B11136.153;36867 B11136.191;36968 B11136.208;38041 B11136.179;38082 B111\
    36.155;38518 B11136.202;38573 B11136.164;39299 B11136.184;39390 B11136.165;39466 B11136.194;39\
    557 B11136.166;40039 B11136.185;40144 B11136.167;40382 B11136.200;40437 B11136.168;40568 B1113\
    6.186;40609 B11136.169;40641 B11136.195;40678 B11136.170;40743 B11136.187;40819 B11136.171"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09258 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1237559) 67108864, degreeTerms% "09258 1;09\
    259 -1;34734 -1;34818 -1;34996 -1;35322 -1;35210 -1;35371 -1;35933 -1;36067 -1;38506 -1;38\
    563 -1;39288 -1;39379 -1;39455 -1;39546 -1;40027 -1;40132 -1;38518 -1;38573 -1;39299 -1;39\
    390 -1;39466 -1;39557 -1;40039 -1;40144 -1;40382 -1;40437 -1;40568 -1;40609 -1;40641 -1;40\
    678 -1;40743 -1;40819 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09259 B11136.139;34734 B11136.201;34818 B11136.156;34996 B11136.180;35322 B11136.157;35210 B11\
    136.192;35371 B11136.158;35933 B11136.181;36067 B11136.159;38506 B11136.211;38563 B11136.160;3\
    9288 B11136.182;39379 B11136.161;39455 B11136.193;39546 B11136.162;40027 B11136.183;40132 B111\
    36.163;38518 B11136.202;38573 B11136.164;39299 B11136.184;39390 B11136.165;39466 B11136.194;39\
    557 B11136.166;40039 B11136.185;40144 B11136.167;40382 B11136.200;40437 B11136.168;40568 B1113\
    6.186;40609 B11136.169;40641 B11136.195;40678 B11136.170;40743 B11136.187;40819 B11136.171"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (2, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03633 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-5184117) 67108864, degreeTerms% "03633 1;03634 \
    -1;09271 -1;11453 -1;11555 -1;11902 -1;13660 -1;15067 -1;15168 -1;15668 -1;13740 -1;15086 -1;1\
    5167 -1;15667 -1;15166 -1;15666 -1;15814 -1;15885 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03634 B11136.107;09271 B11136.231;11453 B11136.232;13740 B11136.116;15086 B11136.117;13660 B11\
    136.134;15067 B11136.129;15166 B11136.233;15666 B11136.234;11555 B11136.138;11902 B11136.130;1\
    5167 B11136.203;15667 B11136.121;15168 B11136.235;15668 B11136.236;15814 B11136.204;15885 B111\
    36.123"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (2, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03633 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1358043) 67108864, degreeTerms% "03633 1;03639 \
    -1;08536 -1;11453 -1;11452 -1;11902 -1;11451 -1;15067 -1;15085 -1;15668 -1;11450 -1;15086 -1;1\
    5066 -1;15667 -1;11901 -1;15666 -1;15664 -1;15885 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03639 B11136.107;08536 B11136.124;11450 B11136.109;11451 B11136.237;11901 B11136.111;11452 B11\
    136.126;15066 B11136.113;15085 B11136.127;15664 B11136.115;11453 B11136.232;15086 B11136.117;1\
    5067 B11136.129;15666 B11136.234;11902 B11136.130;15667 B11136.121;15668 B11136.236;15885 B111\
    36.123"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (2, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03633 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-46065) 4194304, degreeTerms% "03633 1;03635 -1;\
    09269 -1;11555 -1;11452 -1;11902 -1;13738 -1;15168 -1;15085 -1;15668 -1;13658 -1;15167 -1;1506\
    6 -1;15667 -1;15164 -1;15814 -1;15664 -1;15885 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03635 B11136.107;09269 B11136.137;11452 B11136.126;13658 B11136.112;15066 B11136.113;13738 B11\
    136.133;15085 B11136.127;15164 B11136.216;15664 B11136.115;11555 B11136.138;11902 B11136.130;1\
    5167 B11136.203;15667 B11136.121;15168 B11136.235;15668 B11136.236;15814 B11136.204;15885 B111\
    36.123"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (2, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03633 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1145465) 16777216, degreeTerms% "03633 1;03636 \
    -1;09268 -1;13660 -1;11451 -1;15067 -1;13738 -1;15168 -1;15085 -1;15668 -1;11553 -1;15166 -1;1\
    1901 -1;15666 -1;15164 -1;15814 -1;15664 -1;15885 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03636 B11136.107;09268 B11136.238;11451 B11136.237;11553 B11136.110;11901 B11136.111;13738 B11\
    136.133;15085 B11136.127;15164 B11136.216;15664 B11136.115;13660 B11136.134;15067 B11136.129;1\
    5166 B11136.233;15666 B11136.234;15168 B11136.235;15668 B11136.236;15814 B11136.204;15885 B111\
    36.123"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (2, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03633 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-555305) 67108864, degreeTerms% "03633 1;03637 -\
    1;09267 -1;13740 -1;11450 -1;15086 -1;13658 -1;15167 -1;15066 -1;15667 -1;11553 -1;15166 -1;11\
    901 -1;15666 -1;15164 -1;15814 -1;15664 -1;15885 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03637 B11136.239;09267 B11136.108;11450 B11136.109;11553 B11136.110;11901 B11136.111;13658 B11\
    136.112;15066 B11136.113;15164 B11136.216;15664 B11136.115;13740 B11136.116;15086 B11136.117;1\
    5166 B11136.233;15666 B11136.234;15167 B11136.203;15667 B11136.121;15814 B11136.204;15885 B111\
    36.123"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09265 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-854877) 33554432, degreeTerms% "09265 1;09271 -\
    1;17880 -1;19777 -1;19816 -1;21054 -1;23020 -1;27140 -1;27203 -1;31205 -1;23035 -1;27148 -1;27\
    211 -1;31212 -1;30594 -1;36929 -1;36969 -1;38083 -1;34819 -1;35323 -1;35372 -1;36068 -1;38564 \
    -1;39380 -1;39547 -1;40133 -1;38572 -1;39389 -1;39556 -1;40143 -1;40438 -1;40610 -1;40679 -1;4\
    0820 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09271 B11136.139;17880 B11136.140;19777 B11136.141;19816 B11136.142;21054 B11136.143;23020 B11\
    136.144;27140 B11136.145;27203 B11136.218;31205 B11136.147;23035 B11136.148;27148 B11136.149;2\
    7211 B11136.219;31212 B11136.151;30594 B11136.152;36929 B11136.153;36969 B11136.208;38083 B111\
    36.155;34819 B11136.156;35323 B11136.157;35372 B11136.158;36068 B11136.159;38564 B11136.160;39\
    380 B11136.161;39547 B11136.162;40133 B11136.163;38572 B11136.164;39389 B11136.165;39556 B1113\
    6.166;40143 B11136.167;40438 B11136.168;40610 B11136.169;40679 B11136.170;40820 B11136.171"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09265 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1057447) 33554432, degreeTerms% "09265 1;09\
    270 -1;18915 -1;19777 -1;20969 -1;21054 -1;26672 -1;27140 -1;31038 -1;31205 -1;26679 -1;27\
    148 -1;31046 -1;31212 -1;35663 -1;36929 -1;38042 -1;38083 -1;34997 -1;35323 -1;35934 -1;36\
    068 -1;39289 -1;39380 -1;40028 -1;40133 -1;39298 -1;39389 -1;40038 -1;40143 -1;40569 -1;40\
    610 -1;40744 -1;40820 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09270 B11136.139;18915 B11136.172;19777 B11136.141;20969 B11136.173;21054 B11136.143;26672 B11\
    136.174;27140 B11136.145;31038 B11136.175;31205 B11136.147;26679 B11136.176;27148 B11136.149;3\
    1046 B11136.177;31212 B11136.151;35663 B11136.178;36929 B11136.153;38042 B11136.179;38083 B111\
    36.155;34997 B11136.180;35323 B11136.157;35934 B11136.181;36068 B11136.159;39289 B11136.182;39\
    380 B11136.161;40028 B11136.183;40133 B11136.163;39298 B11136.184;39389 B11136.165;40038 B1113\
    6.185;40143 B11136.167;40569 B11136.186;40610 B11136.169;40744 B11136.187;40820 B11136.171"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09265 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-754627) 16777216, degreeTerms% "09265 1;09269 -\
    1;19346 -1;19816 -1;20969 -1;21054 -1;26845 -1;27203 -1;31038 -1;31205 -1;26862 -1;27211 -1;31\
    046 -1;31212 -1;36868 -1;36969 -1;38042 -1;38083 -1;35211 -1;35372 -1;35934 -1;36068 -1;39456 \
    -1;39547 -1;40028 -1;40133 -1;39465 -1;39556 -1;40038 -1;40143 -1;40642 -1;40679 -1;40744 -1;4\
    0820 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09269 B11136.139;19346 B11136.188;19816 B11136.142;20969 B11136.173;21054 B11136.143;26845 B11\
    136.189;27203 B11136.218;31038 B11136.175;31205 B11136.147;26862 B11136.190;27211 B11136.219;3\
    1046 B11136.177;31212 B11136.151;36868 B11136.191;36969 B11136.208;38042 B11136.179;38083 B111\
    36.155;35211 B11136.192;35372 B11136.158;35934 B11136.181;36068 B11136.159;39456 B11136.193;39\
    547 B11136.162;40028 B11136.183;40133 B11136.163;39465 B11136.194;39556 B11136.166;40038 B1113\
    6.185;40143 B11136.167;40642 B11136.195;40679 B11136.170;40744 B11136.187;40820 B11136.171"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09265 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-157555) 8388608, degreeTerms% "09265 1;09268 -\
    1;22552 -1;23020 -1;26672 -1;27140 -1;26845 -1;27203 -1;31038 -1;31205 -1;28925 -1;30594 -1;35\
    663 -1;36929 -1;36868 -1;36969 -1;38042 -1;38083 -1;38510 -1;38564 -1;39289 -1;39380 -1;39456 \
    -1;39547 -1;40028 -1;40133 -1;40383 -1;40438 -1;40569 -1;40610 -1;40642 -1;40679 -1;40744 -1;4\
    0820 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09268 B11136.139;22552 B11136.197;23020 B11136.144;26672 B11136.174;27140 B11136.145;26845 B11\
    136.189;27203 B11136.218;31038 B11136.175;31205 B11136.147;28925 B11136.198;30594 B11136.152;3\
    5663 B11136.178;36929 B11136.153;36868 B11136.191;36969 B11136.208;38042 B11136.179;38083 B111\
    36.155;38510 B11136.211;38564 B11136.160;39289 B11136.182;39380 B11136.161;39456 B11136.193;39\
    547 B11136.162;40028 B11136.183;40133 B11136.163;40383 B11136.200;40438 B11136.168;40569 B1113\
    6.186;40610 B11136.169;40642 B11136.195;40679 B11136.170;40744 B11136.187;40820 B11136.171"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09265 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1654841) 67108864, degreeTerms% "09265 1;0\
    9267 -1;22564 -1;23035 -1;26679 -1;27148 -1;26862 -1;27211 -1;31046 -1;31212 -1;28925 -1;3\
    0594 -1;35663 -1;36929 -1;36868 -1;36969 -1;38042 -1;38083 -1;38517 -1;38572 -1;39298 -1;3\
    9389 -1;39465 -1;39556 -1;40038 -1;40143 -1;40383 -1;40438 -1;40569 -1;40610 -1;40642 -1;4\
    0679 -1;40744 -1;40820 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09267 B11136.139;22564 B11136.209;23035 B11136.148;26679 B11136.176;27148 B11136.149;26862 B11\
    136.190;27211 B11136.219;31046 B11136.177;31212 B11136.151;28925 B11136.198;30594 B11136.152;3\
    5663 B11136.178;36929 B11136.153;36868 B11136.191;36969 B11136.208;38042 B11136.179;38083 B111\
    36.155;38517 B11136.230;38572 B11136.164;39298 B11136.184;39389 B11136.165;39465 B11136.194;39\
    556 B11136.166;40038 B11136.185;40143 B11136.167;40383 B11136.200;40438 B11136.168;40569 B1113\
    6.186;40610 B11136.169;40642 B11136.195;40679 B11136.170;40744 B11136.187;40820 B11136.171"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09265 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (241663) 33554432, degreeTerms% "09265 1;09266 -\
    1;34735 -1;34819 -1;34997 -1;35323 -1;35211 -1;35372 -1;35934 -1;36068 -1;38510 -1;38564 -1;39\
    289 -1;39380 -1;39456 -1;39547 -1;40028 -1;40133 -1;38517 -1;38572 -1;39298 -1;39389 -1;39465 \
    -1;39556 -1;40038 -1;40143 -1;40383 -1;40438 -1;40569 -1;40610 -1;40642 -1;40679 -1;40744 -1;4\
    0820 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09266 B11136.139;34735 B11136.201;34819 B11136.156;34997 B11136.180;35323 B11136.157;35211 B11\
    136.192;35372 B11136.158;35934 B11136.181;36068 B11136.159;38510 B11136.211;38564 B11136.160;3\
    9289 B11136.182;39380 B11136.161;39456 B11136.193;39547 B11136.162;40028 B11136.183;40133 B111\
    36.163;38517 B11136.230;38572 B11136.164;39298 B11136.184;39389 B11136.165;39465 B11136.194;39\
    556 B11136.166;40038 B11136.185;40143 B11136.167;40383 B11136.200;40438 B11136.168;40569 B1113\
    6.186;40610 B11136.169;40642 B11136.195;40679 B11136.170;40744 B11136.187;40820 B11136.171"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09272 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-572807) 16777216, degreeTerms% "09272 1;09277 \
    -1;17881 -1;19784 -1;19826 -1;21055 -1;23048 -2;27160 -2;27218 -2;31215 -2;30610 -1;36937 -1;3\
    6973 -1;38084 -1;34806 -1;35309 -1;35360 -1;36052 -1;38574 -2;39391 -2;39560 -2;40145 -2;4043\
    9 -1;40611 -1;40682 -1;40821 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09277 B11136.139;17881 B11136.140;19784 B11136.141;19826 B11136.142;21055 B11136.143;23048 B11\
    136.144;27160 B11136.145;27218 B11136.146;31215 B11136.147;23048 B11136.148;27160 B11136.149;2\
    7218 B11136.150;31215 B11136.151;30610 B11136.152;36937 B11136.153;36973 B11136.208;38084 B111\
    36.155;34806 B11136.156;35309 B11136.157;35360 B11136.158;36052 B11136.159;38574 B11136.160;39\
    391 B11136.161;39560 B11136.162;40145 B11136.163;38574 B11136.164;39391 B11136.165;39560 B1113\
    6.166;40145 B11136.167;40439 B11136.168;40611 B11136.169;40682 B11136.170;40821 B11136.171"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09272 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-243587) 16777216, degreeTerms% "09272 1;09276 \
    -1;18916 -1;19784 -1;20971 -1;21055 -1;26682 -2;27160 -2;31050 -2;31215 -2;35670 -1;36937 -1;3\
    8043 -1;38084 -1;34990 -1;35309 -1;35918 -1;36052 -1;39300 -2;39391 -2;40040 -2;40145 -2;4057\
    0 -1;40611 -1;40745 -1;40821 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09276 B11136.139;18916 B11136.172;19784 B11136.141;20971 B11136.173;21055 B11136.143;26682 B11\
    136.174;27160 B11136.145;31050 B11136.175;31215 B11136.147;26682 B11136.176;27160 B11136.149;3\
    1050 B11136.177;31215 B11136.151;35670 B11136.178;36937 B11136.153;38043 B11136.179;38084 B111\
    36.155;34990 B11136.180;35309 B11136.157;35918 B11136.181;36052 B11136.159;39300 B11136.182;39\
    391 B11136.161;40040 B11136.183;40145 B11136.163;39300 B11136.184;39391 B11136.165;40040 B1113\
    6.185;40145 B11136.167;40570 B11136.186;40611 B11136.169;40745 B11136.187;40821 B11136.171"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09272 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-2244483) 67108864, degreeTerms% "09272 1;0\
    9275 -1;19350 -1;19826 -1;20971 -1;21055 -1;26869 -2;27218 -2;31050 -2;31215 -2;36882 -1;3\
    6973 -1;38043 -1;38084 -1;35202 -1;35360 -1;35918 -1;36052 -1;39469 -2;39560 -2;40040 -2;4\
    0145 -2;40645 -1;40682 -1;40745 -1;40821 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09275 B11136.139;19350 B11136.188;19826 B11136.142;20971 B11136.173;21055 B11136.143;26869 B11\
    136.189;27218 B11136.146;31050 B11136.175;31215 B11136.147;26869 B11136.190;27218 B11136.150;3\
    1050 B11136.177;31215 B11136.151;36882 B11136.191;36973 B11136.208;38043 B11136.179;38084 B111\
    36.155;35202 B11136.192;35360 B11136.158;35918 B11136.181;36052 B11136.159;39469 B11136.193;39\
    560 B11136.162;40040 B11136.183;40145 B11136.163;39469 B11136.194;39560 B11136.166;40040 B1113\
    6.185;40145 B11136.167;40645 B11136.195;40682 B11136.170;40745 B11136.187;40821 B11136.171"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11280
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11296


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09272 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1455959) 67108864, degreeTerms% "09272 1;09\
    274 -1;22569 -1;23048 -1;26682 -1;27160 -1;26869 -1;27218 -1;31050 -1;31215 -1;28954 -1;30\
    610 -1;35670 -1;36937 -1;36882 -1;36973 -1;38043 -1;38084 -1;38519 -1;38574 -1;39300 -1;39\
    391 -1;39469 -1;39560 -1;40040 -1;40145 -1;40384 -1;40439 -1;40570 -1;40611 -1;40645 -1;40\
    682 -1;40745 -1;40821 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09274 B11136.196;22569 B11136.197;23048 B11136.144;26682 B11136.174;27160 B11136.145;26869 B11\
    136.189;27218 B11136.146;31050 B11136.175;31215 B11136.147;28954 B11136.198;30610 B11136.152;3\
    5670 B11136.178;36937 B11136.153;36882 B11136.191;36973 B11136.208;38043 B11136.179;38084 B111\
    36.155;38519 B11136.199;38574 B11136.160;39300 B11136.182;39391 B11136.161;39469 B11136.193;39\
    560 B11136.162;40040 B11136.183;40145 B11136.163;40384 B11136.200;40439 B11136.168;40570 B1113\
    6.186;40611 B11136.169;40645 B11136.195;40682 B11136.170;40745 B11136.187;40821 B11136.171"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1455959) 67108864, degreeTerms% "09272 1;09\
    274 -1;22569 -1;23048 -1;26682 -1;27160 -1;26869 -1;27218 -1;31050 -1;31215 -1;28954 -1;30\
    610 -1;35670 -1;36937 -1;36882 -1;36973 -1;38043 -1;38084 -1;38519 -1;38574 -1;39300 -1;39\
    391 -1;39469 -1;39560 -1;40040 -1;40145 -1;40384 -1;40439 -1;40570 -1;40611 -1;40645 -1;40\
    682 -1;40745 -1;40821 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09272 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1749701) 33554432, degreeTerms% "09272 1;09273 \
    -1;34723 -1;34806 -1;34990 -1;35309 -1;35202 -1;35360 -1;35918 -1;36052 -1;38519 -2;38574 -2;3\
    9300 -2;39391 -2;39469 -2;39560 -2;40040 -2;40145 -2;40384 -1;40439 -1;40570 -1;40611 -1;4064\
    5 -1;40682 -1;40745 -1;40821 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09273 B11136.139;34723 B11136.201;34806 B11136.156;34990 B11136.180;35309 B11136.157;35202 B11\
    136.192;35360 B11136.158;35918 B11136.181;36052 B11136.159;38519 B11136.199;38574 B11136.160;3\
    9300 B11136.182;39391 B11136.161;39469 B11136.193;39560 B11136.162;40040 B11136.183;40145 B111\
    36.163;38519 B11136.202;38574 B11136.164;39300 B11136.184;39391 B11136.165;39469 B11136.194;39\
    560 B11136.166;40040 B11136.185;40145 B11136.167;40384 B11136.200;40439 B11136.168;40570 B1113\
    6.186;40611 B11136.169;40645 B11136.195;40682 B11136.170;40745 B11136.187;40821 B11136.171"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09278 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-583297) 33554432, degreeTerms% "09278 1;09283 -\
    1;17883 -1;19785 -1;19827 -1;21056 -1;23052 -2;27162 -2;27219 -2;31216 -2;30614 -1;36940 -1;36\
    974 -1;38086 -1;34809 -1;35311 -1;35362 -1;36054 -1;38577 -2;39395 -2;39564 -2;40150 -2;40442 \
    -1;40613 -1;40684 -1;40822 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09283 B11136.139;17883 B11136.140;19785 B11136.141;19827 B11136.142;21056 B11136.143;23052 B11\
    136.144;27162 B11136.145;27219 B11136.146;31216 B11136.147;23052 B11136.148;27162 B11136.149;2\
    7219 B11136.150;31216 B11136.151;30614 B11136.152;36940 B11136.153;36974 B11136.154;38086 B111\
    36.155;34809 B11136.156;35311 B11136.157;35362 B11136.158;36054 B11136.159;38577 B11136.160;39\
    395 B11136.161;39564 B11136.162;40150 B11136.163;38577 B11136.164;39395 B11136.165;39564 B1113\
    6.166;40150 B11136.167;40442 B11136.168;40613 B11136.169;40684 B11136.170;40822 B11136.171"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09278 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-358269) 16777216, degreeTerms% "09278 1;09282 -\
    1;18897 -1;19785 -1;20972 -1;21056 -1;26684 -2;27162 -2;31051 -2;31216 -2;35659 -1;36940 -1;38\
    044 -1;38086 -1;34972 -1;35311 -1;35920 -1;36054 -1;39304 -2;39395 -2;40045 -2;40150 -2;40572 \
    -1;40613 -1;40746 -1;40822 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09282 B11136.139;18897 B11136.172;19785 B11136.141;20972 B11136.173;21056 B11136.143;26684 B11\
    136.174;27162 B11136.145;31051 B11136.175;31216 B11136.147;26684 B11136.176;27162 B11136.149;3\
    1051 B11136.177;31216 B11136.151;35659 B11136.178;36940 B11136.153;38044 B11136.179;38086 B111\
    36.155;34972 B11136.180;35311 B11136.157;35920 B11136.181;36054 B11136.159;39304 B11136.182;39\
    395 B11136.161;40045 B11136.183;40150 B11136.163;39304 B11136.184;39395 B11136.165;40045 B1113\
    6.185;40150 B11136.167;40572 B11136.186;40613 B11136.169;40746 B11136.187;40822 B11136.171"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09278 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (60155) 33554432, degreeTerms% "09278 1;0928\
    1 -1;19340 -1;19827 -1;20972 -1;21056 -1;26871 -2;27219 -2;31051 -2;31216 -2;36884 -1;3697\
    4 -1;38044 -1;38086 -1;35198 -1;35362 -1;35920 -1;36054 -1;39473 -2;39564 -2;40045 -2;4015\
    0 -2;40647 -1;40684 -1;40746 -1;40822 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09281 B11136.139;19340 B11136.223;19827 B11136.142;20972 B11136.173;21056 B11136.143;26871 B11\
    136.189;27219 B11136.146;31051 B11136.175;31216 B11136.147;26871 B11136.190;27219 B11136.150;3\
    1051 B11136.177;31216 B11136.151;36884 B11136.191;36974 B11136.154;38044 B11136.179;38086 B111\
    36.155;35198 B11136.224;35362 B11136.158;35920 B11136.181;36054 B11136.159;39473 B11136.193;39\
    564 B11136.162;40045 B11136.183;40150 B11136.163;39473 B11136.194;39564 B11136.166;40045 B1113\
    6.185;40150 B11136.167;40647 B11136.195;40684 B11136.170;40746 B11136.187;40822 B11136.171"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09278 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-570601) 33554432, degreeTerms% "09278 1;09280 -\
    1;22571 -1;23052 -1;26684 -1;27162 -1;26871 -1;27219 -1;31051 -1;31216 -1;28955 -1;30614 -1;35\
    659 -1;36940 -1;36884 -1;36974 -1;38044 -1;38086 -1;38522 -1;38577 -1;39304 -1;39395 -1;39473 \
    -1;39564 -1;40045 -1;40150 -1;40387 -1;40442 -1;40572 -1;40613 -1;40647 -1;40684 -1;40746 -1;4\
    0822 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09280 B11136.196;22571 B11136.197;23052 B11136.144;26684 B11136.174;27162 B11136.145;26871 B11\
    136.189;27219 B11136.146;31051 B11136.175;31216 B11136.147;28955 B11136.198;30614 B11136.152;3\
    5659 B11136.178;36940 B11136.153;36884 B11136.191;36974 B11136.154;38044 B11136.179;38086 B111\
    36.155;38522 B11136.199;38577 B11136.160;39304 B11136.182;39395 B11136.161;39473 B11136.193;39\
    564 B11136.162;40045 B11136.183;40150 B11136.163;40387 B11136.200;40442 B11136.168;40572 B1113\
    6.186;40613 B11136.169;40647 B11136.195;40684 B11136.170;40746 B11136.187;40822 B11136.171"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-570601) 33554432, degreeTerms% "09278 1;09280 -\
    1;22571 -1;23052 -1;26684 -1;27162 -1;26871 -1;27219 -1;31051 -1;31216 -1;28955 -1;30614 -1;35\
    659 -1;36940 -1;36884 -1;36974 -1;38044 -1;38086 -1;38522 -1;38577 -1;39304 -1;39395 -1;39473 \
    -1;39564 -1;40045 -1;40150 -1;40387 -1;40442 -1;40572 -1;40613 -1;40647 -1;40684 -1;40746 -1;4\
    0822 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09278 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-151635) 4194304, degreeTerms% "09278 1;0927\
    9 -1;34725 -1;34809 -1;34972 -1;35311 -1;35198 -1;35362 -1;35920 -1;36054 -1;38522 -2;3857\
    7 -2;39304 -2;39395 -2;39473 -2;39564 -2;40045 -2;40150 -2;40387 -1;40442 -1;40572 -1;4061\
    3 -1;40647 -1;40684 -1;40746 -1;40822 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09279 B11136.139;34725 B11136.201;34809 B11136.156;34972 B11136.180;35311 B11136.157;35198 B11\
    136.224;35362 B11136.158;35920 B11136.181;36054 B11136.159;38522 B11136.199;38577 B11136.160;3\
    9304 B11136.182;39395 B11136.161;39473 B11136.193;39564 B11136.162;40045 B11136.183;40150 B111\
    36.163;38522 B11136.202;38577 B11136.164;39304 B11136.184;39395 B11136.165;39473 B11136.194;39\
    564 B11136.166;40045 B11136.185;40150 B11136.167;40387 B11136.200;40442 B11136.168;40572 B1113\
    6.186;40613 B11136.169;40647 B11136.195;40684 B11136.170;40746 B11136.187;40822 B11136.171"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09284 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1998009) 67108864, degreeTerms% "09284 1;09\
    290 -1;17884 -1;19786 -1;19830 -1;21057 -1;23049 -1;27161 -1;27221 -1;31217 -1;23053 -1;27\
    163 -1;27222 -1;31218 -1;30611 -1;36938 -1;36975 -1;38087 -1;34810 -1;35313 -1;35365 -1;36\
    056 -1;38578 -1;39396 -1;39567 -1;40151 -1;38579 -1;39397 -1;39568 -1;40152 -1;40443 -1;40\
    614 -1;40686 -1;40823 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09290 B11136.139;17884 B11136.140;19786 B11136.141;19830 B11136.142;21057 B11136.143;23049 B11\
    136.144;27161 B11136.145;27221 B11136.146;31217 B11136.147;23053 B11136.148;27163 B11136.149;2\
    7222 B11136.150;31218 B11136.151;30611 B11136.152;36938 B11136.153;36975 B11136.208;38087 B111\
    36.155;34810 B11136.156;35313 B11136.157;35365 B11136.158;36056 B11136.159;38578 B11136.160;39\
    396 B11136.161;39567 B11136.162;40151 B11136.163;38579 B11136.164;39397 B11136.165;39568 B1113\
    6.166;40152 B11136.167;40443 B11136.168;40614 B11136.169;40686 B11136.170;40823 B11136.171"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09284 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-773439) 67108864, degreeTerms% "09284 1;09\
    289 -1;18904 -1;19786 -1;20973 -1;21057 -1;26683 -1;27161 -1;31052 -1;31217 -1;26685 -1;27\
    163 -1;31054 -1;31218 -1;35648 -1;36938 -1;38045 -1;38087 -1;34984 -1;35313 -1;35922 -1;36\
    056 -1;39305 -1;39396 -1;40046 -1;40151 -1;39306 -1;39397 -1;40047 -1;40152 -1;40573 -1;40\
    614 -1;40747 -1;40823 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09289 B11136.139;18904 B11136.172;19786 B11136.141;20973 B11136.173;21057 B11136.143;26683 B11\
    136.174;27161 B11136.145;31052 B11136.175;31217 B11136.147;26685 B11136.176;27163 B11136.149;3\
    1054 B11136.177;31218 B11136.151;35648 B11136.178;36938 B11136.153;38045 B11136.179;38087 B111\
    36.155;34984 B11136.180;35313 B11136.157;35922 B11136.181;36056 B11136.159;39305 B11136.182;39\
    396 B11136.161;40046 B11136.183;40151 B11136.163;39306 B11136.184;39397 B11136.165;40047 B1113\
    6.185;40152 B11136.167;40573 B11136.186;40614 B11136.169;40747 B11136.187;40823 B11136.171"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09284 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1109379) 67108864, degreeTerms% "09284 1;0\
    9288 -1;19352 -1;19830 -1;20973 -1;21057 -1;26874 -1;27221 -1;31052 -1;31217 -1;26876 -1;2\
    7222 -1;31054 -1;31218 -1;36886 -1;36975 -1;38045 -1;38087 -1;35206 -1;35365 -1;35922 -1;3\
    6056 -1;39476 -1;39567 -1;40046 -1;40151 -1;39477 -1;39568 -1;40047 -1;40152 -1;40649 -1;4\
    0686 -1;40747 -1;40823 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09288 B11136.139;19352 B11136.188;19830 B11136.142;20973 B11136.173;21057 B11136.143;26874 B11\
    136.189;27221 B11136.146;31052 B11136.175;31217 B11136.147;26876 B11136.190;27222 B11136.150;3\
    1054 B11136.177;31218 B11136.151;36886 B11136.191;36975 B11136.208;38045 B11136.179;38087 B111\
    36.155;35206 B11136.192;35365 B11136.158;35922 B11136.181;36056 B11136.159;39476 B11136.193;39\
    567 B11136.162;40046 B11136.183;40151 B11136.163;39477 B11136.194;39568 B11136.166;40047 B1113\
    6.185;40152 B11136.167;40649 B11136.195;40686 B11136.170;40747 B11136.187;40823 B11136.171"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09284 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-241621) 16777216, degreeTerms% "09284 1;09\
    287 -1;22558 -1;23049 -1;26683 -1;27161 -1;26874 -1;27221 -1;31052 -1;31217 -1;28937 -1;30\
    611 -1;35648 -1;36938 -1;36886 -1;36975 -1;38045 -1;38087 -1;38498 -1;38578 -1;39305 -1;39\
    396 -1;39476 -1;39567 -1;40046 -1;40151 -1;40388 -1;40443 -1;40573 -1;40614 -1;40649 -1;40\
    686 -1;40747 -1;40823 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09287 B11136.139;22558 B11136.225;23049 B11136.144;26683 B11136.174;27161 B11136.145;26874 B11\
    136.189;27221 B11136.146;31052 B11136.175;31217 B11136.147;28937 B11136.198;30611 B11136.152;3\
    5648 B11136.178;36938 B11136.153;36886 B11136.191;36975 B11136.208;38045 B11136.179;38087 B111\
    36.155;38498 B11136.211;38578 B11136.160;39305 B11136.182;39396 B11136.161;39476 B11136.193;39\
    567 B11136.162;40046 B11136.183;40151 B11136.163;40388 B11136.200;40443 B11136.168;40573 B1113\
    6.186;40614 B11136.169;40649 B11136.195;40686 B11136.170;40747 B11136.187;40823 B11136.171"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09284 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1001021) 33554432, degreeTerms% "09284 1;0\
    9286 -1;22572 -1;23053 -1;26685 -1;27163 -1;26876 -1;27222 -1;31054 -1;31218 -1;28937 -1;3\
    0611 -1;35648 -1;36938 -1;36886 -1;36975 -1;38045 -1;38087 -1;38523 -1;38579 -1;39306 -1;3\
    9397 -1;39477 -1;39568 -1;40047 -1;40152 -1;40388 -1;40443 -1;40573 -1;40614 -1;40649 -1;4\
    0686 -1;40747 -1;40823 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09286 B11136.139;22572 B11136.209;23053 B11136.148;26685 B11136.176;27163 B11136.149;26876 B11\
    136.190;27222 B11136.150;31054 B11136.177;31218 B11136.151;28937 B11136.198;30611 B11136.152;3\
    5648 B11136.178;36938 B11136.153;36886 B11136.191;36975 B11136.208;38045 B11136.179;38087 B111\
    36.155;38523 B11136.202;38579 B11136.164;39306 B11136.184;39397 B11136.165;39477 B11136.194;39\
    568 B11136.166;40047 B11136.185;40152 B11136.167;40388 B11136.200;40443 B11136.168;40573 B1113\
    6.186;40614 B11136.169;40649 B11136.195;40686 B11136.170;40747 B11136.187;40823 B11136.171"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09284 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-252509) 8388608, degreeTerms% "09284 1;09285 -\
    1;34726 -1;34810 -1;34984 -1;35313 -1;35206 -1;35365 -1;35922 -1;36056 -1;38498 -1;38578 -1;39\
    305 -1;39396 -1;39476 -1;39567 -1;40046 -1;40151 -1;38523 -1;38579 -1;39306 -1;39397 -1;39477 \
    -1;39568 -1;40047 -1;40152 -1;40388 -1;40443 -1;40573 -1;40614 -1;40649 -1;40686 -1;40747 -1;4\
    0823 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09285 B11136.139;34726 B11136.201;34810 B11136.156;34984 B11136.180;35313 B11136.157;35206 B11\
    136.192;35365 B11136.158;35922 B11136.181;36056 B11136.159;38498 B11136.211;38578 B11136.160;3\
    9305 B11136.182;39396 B11136.161;39476 B11136.193;39567 B11136.162;40046 B11136.183;40151 B111\
    36.163;38523 B11136.202;38579 B11136.164;39306 B11136.184;39397 B11136.165;39477 B11136.194;39\
    568 B11136.166;40047 B11136.185;40152 B11136.167;40388 B11136.200;40443 B11136.168;40573 B1113\
    6.186;40614 B11136.169;40649 B11136.195;40686 B11136.170;40747 B11136.187;40823 B11136.171"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09291 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-633473) 8388608, degreeTerms% "09291 1;09297 -\
    1;17885 -1;19788 -1;19828 -1;21058 -1;23050 -1;27165 -1;27219 -1;31219 -1;23054 -1;27167 -1;27\
    220 -1;31220 -1;30612 -1;36942 -1;36974 -1;38088 -1;34811 -1;35314 -1;35364 -1;36058 -1;38580 \
    -1;39398 -1;39565 -1;40153 -1;38581 -1;39399 -1;39566 -1;40154 -1;40444 -1;40615 -1;40685 -1;4\
    0824 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09297 B11136.139;17885 B11136.140;19788 B11136.141;19828 B11136.142;21058 B11136.143;23050 B11\
    136.144;27165 B11136.145;27219 B11136.218;31219 B11136.147;23054 B11136.148;27167 B11136.149;2\
    7220 B11136.219;31220 B11136.151;30612 B11136.152;36942 B11136.153;36974 B11136.208;38088 B111\
    36.155;34811 B11136.156;35314 B11136.157;35364 B11136.158;36058 B11136.159;38580 B11136.160;39\
    398 B11136.161;39565 B11136.162;40153 B11136.163;38581 B11136.164;39399 B11136.165;39566 B1113\
    6.166;40154 B11136.167;40444 B11136.168;40615 B11136.169;40685 B11136.170;40824 B11136.171"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11296
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11312


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09291 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-5172391) 67108864, degreeTerms% "09291 1;09\
    296 -1;18917 -1;19788 -1;20975 -1;21058 -1;26687 -1;27165 -1;31055 -1;31219 -1;26689 -1;27\
    167 -1;31057 -1;31220 -1;35669 -1;36942 -1;38047 -1;38088 -1;34992 -1;35314 -1;35924 -1;36\
    058 -1;39307 -1;39398 -1;40048 -1;40153 -1;39308 -1;39399 -1;40049 -1;40154 -1;40574 -1;40\
    615 -1;40748 -1;40824 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09296 B11136.139;18917 B11136.172;19788 B11136.141;20975 B11136.173;21058 B11136.143;26687 B11\
    136.174;27165 B11136.145;31055 B11136.175;31219 B11136.147;26689 B11136.176;27167 B11136.149;3\
    1057 B11136.177;31220 B11136.151;35669 B11136.178;36942 B11136.153;38047 B11136.179;38088 B111\
    36.155;34992 B11136.180;35314 B11136.157;35924 B11136.181;36058 B11136.159;39307 B11136.182;39\
    398 B11136.161;40048 B11136.183;40153 B11136.163;39308 B11136.184;39399 B11136.165;40049 B1113\
    6.185;40154 B11136.167;40574 B11136.186;40615 B11136.169;40748 B11136.187;40824 B11136.171"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09291 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-7241079) 67108864, degreeTerms% "09291 1;09\
    295 -1;19347 -1;19828 -1;20975 -1;21058 -1;26870 -1;27219 -1;31055 -1;31219 -1;26872 -1;27\
    220 -1;31057 -1;31220 -1;36883 -1;36974 -1;38047 -1;38088 -1;35205 -1;35364 -1;35924 -1;36\
    058 -1;39474 -1;39565 -1;40048 -1;40153 -1;39475 -1;39566 -1;40049 -1;40154 -1;40648 -1;40\
    685 -1;40748 -1;40824 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09295 B11136.139;19347 B11136.223;19828 B11136.142;20975 B11136.173;21058 B11136.143;26870 B11\
    136.189;27219 B11136.218;31055 B11136.175;31219 B11136.147;26872 B11136.190;27220 B11136.219;3\
    1057 B11136.177;31220 B11136.151;36883 B11136.191;36974 B11136.208;38047 B11136.179;38088 B111\
    36.155;35205 B11136.192;35364 B11136.158;35924 B11136.181;36058 B11136.159;39474 B11136.193;39\
    565 B11136.162;40048 B11136.183;40153 B11136.163;39475 B11136.194;39566 B11136.166;40049 B1113\
    6.185;40154 B11136.167;40648 B11136.195;40685 B11136.170;40748 B11136.187;40824 B11136.171"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09291 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-126155) 8388608, degreeTerms% "09291 1;0929\
    4 -1;22565 -1;23050 -1;26687 -1;27165 -1;26870 -1;27219 -1;31055 -1;31219 -1;28944 -1;3061\
    2 -1;35669 -1;36942 -1;36883 -1;36974 -1;38047 -1;38088 -1;38513 -1;38580 -1;39307 -1;3939\
    8 -1;39474 -1;39565 -1;40048 -1;40153 -1;40389 -1;40444 -1;40574 -1;40615 -1;40648 -1;4068\
    5 -1;40748 -1;40824 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09294 B11136.139;22565 B11136.225;23050 B11136.144;26687 B11136.174;27165 B11136.145;26870 B11\
    136.189;27219 B11136.218;31055 B11136.175;31219 B11136.147;28944 B11136.198;30612 B11136.152;3\
    5669 B11136.178;36942 B11136.153;36883 B11136.191;36974 B11136.208;38047 B11136.179;38088 B111\
    36.155;38513 B11136.211;38580 B11136.160;39307 B11136.182;39398 B11136.161;39474 B11136.193;39\
    565 B11136.162;40048 B11136.183;40153 B11136.163;40389 B11136.200;40444 B11136.168;40574 B1113\
    6.186;40615 B11136.169;40648 B11136.195;40685 B11136.170;40748 B11136.187;40824 B11136.171"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09291 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-112917) 4194304, degreeTerms% "09291 1;0929\
    3 -1;22573 -1;23054 -1;26689 -1;27167 -1;26872 -1;27220 -1;31057 -1;31220 -1;28944 -1;3061\
    2 -1;35669 -1;36942 -1;36883 -1;36974 -1;38047 -1;38088 -1;38524 -1;38581 -1;39308 -1;3939\
    9 -1;39475 -1;39566 -1;40049 -1;40154 -1;40389 -1;40444 -1;40574 -1;40615 -1;40648 -1;4068\
    5 -1;40748 -1;40824 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09293 B11136.139;22573 B11136.209;23054 B11136.148;26689 B11136.176;27167 B11136.149;26872 B11\
    136.190;27220 B11136.219;31057 B11136.177;31220 B11136.151;28944 B11136.198;30612 B11136.152;3\
    5669 B11136.178;36942 B11136.153;36883 B11136.191;36974 B11136.208;38047 B11136.179;38088 B111\
    36.155;38524 B11136.202;38581 B11136.164;39308 B11136.184;39399 B11136.165;39475 B11136.194;39\
    566 B11136.166;40049 B11136.185;40154 B11136.167;40389 B11136.200;40444 B11136.168;40574 B1113\
    6.186;40615 B11136.169;40648 B11136.195;40685 B11136.170;40748 B11136.187;40824 B11136.171"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09291 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-3090063) 67108864, degreeTerms% "09291 1;09\
    292 -1;34727 -1;34811 -1;34992 -1;35314 -1;35205 -1;35364 -1;35924 -1;36058 -1;38513 -1;38\
    580 -1;39307 -1;39398 -1;39474 -1;39565 -1;40048 -1;40153 -1;38524 -1;38581 -1;39308 -1;39\
    399 -1;39475 -1;39566 -1;40049 -1;40154 -1;40389 -1;40444 -1;40574 -1;40615 -1;40648 -1;40\
    685 -1;40748 -1;40824 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09292 B11136.139;34727 B11136.201;34811 B11136.156;34992 B11136.180;35314 B11136.157;35205 B11\
    136.192;35364 B11136.158;35924 B11136.181;36058 B11136.159;38513 B11136.211;38580 B11136.160;3\
    9307 B11136.182;39398 B11136.161;39474 B11136.193;39565 B11136.162;40048 B11136.183;40153 B111\
    36.163;38524 B11136.202;38581 B11136.164;39308 B11136.184;39399 B11136.165;39475 B11136.194;39\
    566 B11136.166;40049 B11136.185;40154 B11136.167;40389 B11136.200;40444 B11136.168;40574 B1113\
    6.186;40615 B11136.169;40648 B11136.195;40685 B11136.170;40748 B11136.187;40824 B11136.171"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03524 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1959629) 67108864, degreeTerms% "03524 1;03526 \
    -1;09303 -1;11305 -1;11485 -1;11834 -1;13808 -2;14960 -2;15131 -2;15512 -2;15253 -1;15611 -1;1\
    5800 -1;15834 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03526 B11136.107;09303 B11136.132;11305 B11136.125;11485 B11136.110;11834 B11136.111;13808 B11\
    136.133;14960 B11136.127;15131 B11136.114;15512 B11136.115;13808 B11136.134;14960 B11136.129;1\
    5131 B11136.118;15512 B11136.119;15253 B11136.135;15611 B11136.240;15800 B11136.122;15834 B111\
    36.123"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03524 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-762233) 67108864, degreeTerms% "03524 1;03533 -\
    1;08481 -1;11305 -1;11259 -1;11834 -1;11342 -2;14960 -2;14883 -2;15512 -2;11860 -1;15611 -1;15\
    566 -1;15834 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03533 B11136.107;08481 B11136.124;11259 B11136.109;11305 B11136.125;11834 B11136.111;11342 B11\
    136.126;14883 B11136.113;14960 B11136.127;15512 B11136.115;11342 B11136.128;14883 B11136.117;1\
    4960 B11136.129;15512 B11136.119;11860 B11136.241;15566 B11136.121;15611 B11136.240;15834 B111\
    36.123"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03524 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-171435) 8388608, degreeTerms% "03524 1;0352\
    9 -1;09181 -1;11485 -1;11259 -1;11834 -1;13664 -2;15131 -2;14883 -2;15512 -2;15241 -1;1580\
    0 -1;15566 -1;15834 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03529 B11136.107;09181 B11136.108;11259 B11136.109;11485 B11136.110;11834 B11136.111;13664 B11\
    136.112;14883 B11136.113;15131 B11136.114;15512 B11136.115;13664 B11136.116;14883 B11136.117;1\
    5131 B11136.118;15512 B11136.119;15241 B11136.120;15566 B11136.121;15800 B11136.122;15834 B111\
    36.123"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03524 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-645809) 33554432, degreeTerms% "03524 1;03525 -\
    1;09320 -1;13808 -1;11342 -1;14960 -1;13664 -1;15131 -1;14883 -1;15512 -1;11597 -1;15253 -1;11\
    860 -1;15611 -1;15241 -1;15800 -1;15566 -1;15834 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03525 B11136.136;09320 B11136.137;11342 B11136.126;13664 B11136.112;14883 B11136.113;13808 B11\
    136.133;14960 B11136.127;15131 B11136.114;15512 B11136.115;11597 B11136.138;11860 B11136.241;1\
    5241 B11136.120;15566 B11136.121;15253 B11136.135;15611 B11136.240;15800 B11136.122;15834 B111\
    36.123"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-645809) 33554432, degreeTerms% "03524 1;03525 -\
    1;09320 -1;13808 -1;11342 -1;14960 -1;13664 -1;15131 -1;14883 -1;15512 -1;11597 -1;15253 -1;11\
    860 -1;15611 -1;15241 -1;15800 -1;15566 -1;15834 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09298 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-2049867) 67108864, degreeTerms% "09298 1;0\
    9303 -1;17886 -1;19789 -1;19831 -1;21059 -1;23070 -2;27175 -2;27223 -2;31222 -2;30630 -1;3\
    6955 -1;36976 -1;38093 -1;34821 -1;35325 -1;35376 -1;36070 -1;38595 -2;39421 -2;39590 -2;4\
    0185 -2;40457 -1;40616 -1;40687 -1;40825 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09303 B11136.139;17886 B11136.140;19789 B11136.141;19831 B11136.142;21059 B11136.143;23070 B11\
    136.144;27175 B11136.145;27223 B11136.146;31222 B11136.147;23070 B11136.148;27175 B11136.149;2\
    7223 B11136.150;31222 B11136.151;30630 B11136.152;36955 B11136.153;36976 B11136.154;38093 B111\
    36.155;34821 B11136.156;35325 B11136.157;35376 B11136.158;36070 B11136.159;38595 B11136.160;39\
    421 B11136.161;39590 B11136.162;40185 B11136.163;38595 B11136.164;39421 B11136.165;39590 B1113\
    6.166;40185 B11136.167;40457 B11136.168;40616 B11136.169;40687 B11136.170;40825 B11136.171"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09298 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-3673) 262144, degreeTerms% "09298 1;09302 \
    -1;18893 -1;19789 -1;20977 -1;21059 -1;26697 -2;27175 -2;31059 -2;31222 -2;35654 -1;36955 \
    -1;38048 -1;38093 -1;34969 -1;35325 -1;35936 -1;36070 -1;39330 -2;39421 -2;40080 -2;40185 \
    -2;40575 -1;40616 -1;40749 -1;40825 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09302 B11136.139;18893 B11136.172;19789 B11136.141;20977 B11136.173;21059 B11136.143;26697 B11\
    136.174;27175 B11136.145;31059 B11136.175;31222 B11136.147;26697 B11136.176;27175 B11136.149;3\
    1059 B11136.177;31222 B11136.151;35654 B11136.178;36955 B11136.153;38048 B11136.179;38093 B111\
    36.155;34969 B11136.180;35325 B11136.157;35936 B11136.181;36070 B11136.159;39330 B11136.182;39\
    421 B11136.161;40080 B11136.183;40185 B11136.163;39330 B11136.184;39421 B11136.165;40080 B1113\
    6.185;40185 B11136.167;40575 B11136.186;40616 B11136.169;40749 B11136.187;40825 B11136.171"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09298 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1097397) 67108864, degreeTerms% "09298 1;0\
    9301 -1;19335 -1;19831 -1;20977 -1;21059 -1;26884 -2;27223 -2;31059 -2;31222 -2;36896 -1;3\
    6976 -1;38048 -1;38093 -1;35194 -1;35376 -1;35936 -1;36070 -1;39499 -2;39590 -2;40080 -2;4\
    0185 -2;40650 -1;40687 -1;40749 -1;40825 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09301 B11136.139;19335 B11136.223;19831 B11136.142;20977 B11136.173;21059 B11136.143;26884 B11\
    136.189;27223 B11136.146;31059 B11136.175;31222 B11136.147;26884 B11136.190;27223 B11136.150;3\
    1059 B11136.177;31222 B11136.151;36896 B11136.191;36976 B11136.154;38048 B11136.179;38093 B111\
    36.155;35194 B11136.224;35376 B11136.158;35936 B11136.181;36070 B11136.159;39499 B11136.193;39\
    590 B11136.162;40080 B11136.183;40185 B11136.163;39499 B11136.194;39590 B11136.166;40080 B1113\
    6.185;40185 B11136.167;40650 B11136.195;40687 B11136.170;40749 B11136.187;40825 B11136.171"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09298 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-466427) 67108864, degreeTerms% "09298 1;09\
    300 -1;22574 -1;23070 -1;26697 -1;27175 -1;26884 -1;27223 -1;31059 -1;31222 -1;28956 -1;30\
    630 -1;35654 -1;36955 -1;36896 -1;36976 -1;38048 -1;38093 -1;38528 -1;38595 -1;39330 -1;39\
    421 -1;39499 -1;39590 -1;40080 -1;40185 -1;40402 -1;40457 -1;40575 -1;40616 -1;40650 -1;40\
    687 -1;40749 -1;40825 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09300 B11136.196;22574 B11136.197;23070 B11136.144;26697 B11136.174;27175 B11136.145;26884 B11\
    136.189;27223 B11136.146;31059 B11136.175;31222 B11136.147;28956 B11136.198;30630 B11136.152;3\
    5654 B11136.178;36955 B11136.153;36896 B11136.191;36976 B11136.154;38048 B11136.179;38093 B111\
    36.155;38528 B11136.199;38595 B11136.160;39330 B11136.182;39421 B11136.161;39499 B11136.193;39\
    590 B11136.162;40080 B11136.183;40185 B11136.163;40402 B11136.200;40457 B11136.168;40575 B1113\
    6.186;40616 B11136.169;40650 B11136.195;40687 B11136.170;40749 B11136.187;40825 B11136.171"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-466427) 67108864, degreeTerms% "09298 1;09\
    300 -1;22574 -1;23070 -1;26697 -1;27175 -1;26884 -1;27223 -1;31059 -1;31222 -1;28956 -1;30\
    630 -1;35654 -1;36955 -1;36896 -1;36976 -1;38048 -1;38093 -1;38528 -1;38595 -1;39330 -1;39\
    421 -1;39499 -1;39590 -1;40080 -1;40185 -1;40402 -1;40457 -1;40575 -1;40616 -1;40650 -1;40\
    687 -1;40749 -1;40825 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09298 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-74895) 8388608, degreeTerms% "09298 1;0929\
    9 -1;34737 -1;34821 -1;34969 -1;35325 -1;35194 -1;35376 -1;35936 -1;36070 -1;38528 -2;3859\
    5 -2;39330 -2;39421 -2;39499 -2;39590 -2;40080 -2;40185 -2;40402 -1;40457 -1;40575 -1;4061\
    6 -1;40650 -1;40687 -1;40749 -1;40825 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09299 B11136.139;34737 B11136.201;34821 B11136.156;34969 B11136.180;35325 B11136.157;35194 B11\
    136.224;35376 B11136.158;35936 B11136.181;36070 B11136.159;38528 B11136.199;38595 B11136.160;3\
    9330 B11136.182;39421 B11136.161;39499 B11136.193;39590 B11136.162;40080 B11136.183;40185 B111\
    36.163;38528 B11136.202;38595 B11136.164;39330 B11136.184;39421 B11136.165;39499 B11136.194;39\
    590 B11136.166;40080 B11136.185;40185 B11136.167;40402 B11136.200;40457 B11136.168;40575 B1113\
    6.186;40616 B11136.169;40650 B11136.195;40687 B11136.170;40749 B11136.187;40825 B11136.171"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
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

end EN.Certificate.ReplayDegreeRows.Rows11312
end
end

/- ENReplay.Batches.Degree.B0177 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows11328


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03549 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1656227) 67108864, degreeTerms% "03549 1;03550 \
    -1;09310 -1;11312 -1;11523 -1;11844 -1;13713 -1;14903 -1;15181 -1;15524 -1;13813 -1;14965 -1;1\
    5188 -1;15530 -1;15186 -1;15529 -1;15808 -1;15844 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03550 B11328.0;09310 B11328.1;11312 B11328.2;13713 B11328.3;14903 B11328.4;13813 B11328.5;1496\
    5 B11328.6;15186 B11328.7;15529 B11328.8;11523 B11328.9;11844 B11328.10;15181 B11328.11;15524 \
    B11328.12;15188 B11328.13;15530 B11328.14;15808 B11328.15;15844 B11328.16"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03549 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-670851) 33554432, degreeTerms% "03549 1;03558 -\
    1;08491 -1;11312 -1;11272 -1;11844 -1;11270 -1;14903 -1;14889 -1;15524 -1;11309 -1;14965 -1;14\
    902 -1;15530 -1;11842 -1;15529 -1;15521 -1;15844 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03558 B11328.0;08491 B11328.17;11270 B11328.18;11309 B11328.19;11842 B11328.20;11272 B113\
      28.21;14889 B11328.22;14902 B11328.23;15521 B11328.24;11312 B11328.2;14903 B11328.4;1496\
      5 B11328.6;15529 B11328.8;11844 B11328.10;15524 B11328.12;15530 B11328.14;15844 B11328.1\
      6"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03549 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-156277) 33554432, degreeTerms% "03549 1;03552 -\
    1;09207 -1;11523 -1;11272 -1;11844 -1;13684 -1;15181 -1;14889 -1;15524 -1;13711 -1;15188 -1;14\
    902 -1;15530 -1;15177 -1;15808 -1;15521 -1;15844 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03552 B11328.0;09207 B11328.25;11272 B11328.21;13684 B11328.26;14889 B11328.22;13711 B113\
      28.27;14902 B11328.23;15177 B11328.28;15521 B11328.24;11523 B11328.9;11844 B11328.10;151\
      81 B11328.11;15524 B11328.12;15188 B11328.13;15530 B11328.14;15808 B11328.15;15844 B1132\
      8.16"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03549 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-35929) 33554432, degreeTerms% "03549 1;0355\
    5 -1;09205 -1;13713 -1;11270 -1;14903 -1;13684 -1;15181 -1;14889 -1;15524 -1;11520 -1;1518\
    6 -1;11842 -1;15529 -1;15177 -1;15808 -1;15521 -1;15844 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03555 B11328.29;09205 B11328.30;11270 B11328.18;11520 B11328.31;11842 B11328.20;13684 B11\
      328.26;14889 B11328.22;15177 B11328.28;15521 B11328.24;13713 B11328.3;14903 B11328.4;151\
      86 B11328.7;15529 B11328.8;15181 B11328.11;15524 B11328.12;15808 B11328.15;15844 B11328.\
      16"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03549 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1504767) 33554432, degreeTerms% "03549 1;03554 \
    -1;09306 -1;13813 -1;11309 -1;14965 -1;13711 -1;15188 -1;14902 -1;15530 -1;11520 -1;15186 -1;1\
    1842 -1;15529 -1;15177 -1;15808 -1;15521 -1;15844 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03554 B11328.0;09306 B11328.32;11309 B11328.19;11520 B11328.31;11842 B11328.20;13711 B113\
      28.27;14902 B11328.23;15177 B11328.28;15521 B11328.24;13813 B11328.5;14965 B11328.6;1518\
      6 B11328.7;15529 B11328.8;15188 B11328.13;15530 B11328.14;15808 B11328.15;15844 B11328.1\
      6"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09304 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-699969) 67108864, degreeTerms% "09304 1;09310 -\
    1;17887 -1;19790 -1;19834 -1;21060 -1;23058 -1;27169 -1;27227 -1;31223 -1;23071 -1;27176 -1;27\
    228 -1;31224 -1;30621 -1;36946 -1;36979 -1;38094 -1;34822 -1;35327 -1;35379 -1;36072 -1;38596 \
    -1;39422 -1;39593 -1;40186 -1;38597 -1;39423 -1;39594 -1;40187 -1;40458 -1;40617 -1;40688 -1;4\
    0826 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09310 B11328.33;17887 B11328.34;19790 B11328.35;19834 B11328.36;21060 B11328.37;23058 B11328.3\
    8;27169 B11328.39;27227 B11328.40;31223 B11328.41;23071 B11328.42;27176 B11328.43;27228 B11328\
    .44;31224 B11328.45;30621 B11328.46;36946 B11328.47;36979 B11328.48;38094 B11328.49;34822 B113\
    28.50;35327 B11328.51;35379 B11328.52;36072 B11328.53;38596 B11328.54;39422 B11328.55;39593 B1\
    1328.56;40186 B11328.57;38597 B11328.58;39423 B11328.59;39594 B11328.60;40187 B11328.61;40458 \
    B11328.62;40617 B11328.63;40688 B11328.64;40826 B11328.65"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09304 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (54411) 33554432, degreeTerms% "09304 1;0930\
    9 -1;18894 -1;19790 -1;20978 -1;21060 -1;26691 -1;27169 -1;31060 -1;31223 -1;26698 -1;2717\
    6 -1;31062 -1;31224 -1;35643 -1;36946 -1;38050 -1;38094 -1;34971 -1;35327 -1;35938 -1;3607\
    2 -1;39331 -1;39422 -1;40081 -1;40186 -1;39332 -1;39423 -1;40082 -1;40187 -1;40576 -1;4061\
    7 -1;40750 -1;40826 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09309 B11328.33;18894 B11328.66;19790 B11328.35;20978 B11328.67;21060 B11328.37;26691 B11328.6\
    8;27169 B11328.39;31060 B11328.69;31223 B11328.41;26698 B11328.70;27176 B11328.43;31062 B11328\
    .71;31224 B11328.45;35643 B11328.72;36946 B11328.47;38050 B11328.73;38094 B11328.49;34971 B113\
    28.74;35327 B11328.51;35938 B11328.75;36072 B11328.53;39331 B11328.76;39422 B11328.55;40081 B1\
    1328.77;40186 B11328.57;39332 B11328.78;39423 B11328.59;40082 B11328.79;40187 B11328.61;40576 \
    B11328.80;40617 B11328.63;40750 B11328.81;40826 B11328.65"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09304 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-231289) 16777216, degreeTerms% "09304 1;09308 -\
    1;19341 -1;19834 -1;20978 -1;21060 -1;26887 -1;27227 -1;31060 -1;31223 -1;26889 -1;27228 -1;31\
    062 -1;31224 -1;36898 -1;36979 -1;38050 -1;38094 -1;35200 -1;35379 -1;35938 -1;36072 -1;39502 \
    -1;39593 -1;40081 -1;40186 -1;39503 -1;39594 -1;40082 -1;40187 -1;40651 -1;40688 -1;40750 -1;4\
    0826 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09308 B11328.33;19341 B11328.82;19834 B11328.36;20978 B11328.67;21060 B11328.37;26887 B11328.8\
    3;27227 B11328.40;31060 B11328.69;31223 B11328.41;26889 B11328.84;27228 B11328.44;31062 B11328\
    .71;31224 B11328.45;36898 B11328.85;36979 B11328.48;38050 B11328.73;38094 B11328.49;35200 B113\
    28.86;35379 B11328.52;35938 B11328.75;36072 B11328.53;39502 B11328.87;39593 B11328.56;40081 B1\
    1328.77;40186 B11328.57;39503 B11328.88;39594 B11328.60;40082 B11328.79;40187 B11328.61;40651 \
    B11328.89;40688 B11328.64;40750 B11328.81;40826 B11328.65"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09304 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (29839) 16777216, degreeTerms% "09304 1;0930\
    7 -1;22560 -1;23058 -1;26691 -1;27169 -1;26887 -1;27227 -1;31060 -1;31223 -1;28938 -1;3062\
    1 -1;35643 -1;36946 -1;36898 -1;36979 -1;38050 -1;38094 -1;38502 -1;38596 -1;39331 -1;3942\
    2 -1;39502 -1;39593 -1;40081 -1;40186 -1;40403 -1;40458 -1;40576 -1;40617 -1;40651 -1;4068\
    8 -1;40750 -1;40826 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09307 B11328.33;22560 B11328.90;23058 B11328.38;26691 B11328.68;27169 B11328.39;26887 B11328.8\
    3;27227 B11328.40;31060 B11328.69;31223 B11328.41;28938 B11328.91;30621 B11328.46;35643 B11328\
    .72;36946 B11328.47;36898 B11328.85;36979 B11328.48;38050 B11328.73;38094 B11328.49;38502 B113\
    28.92;38596 B11328.54;39331 B11328.76;39422 B11328.55;39502 B11328.87;39593 B11328.56;40081 B1\
    1328.77;40186 B11328.57;40403 B11328.93;40458 B11328.62;40576 B11328.80;40617 B11328.63;40651 \
    B11328.89;40688 B11328.64;40750 B11328.81;40826 B11328.65"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09304 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1325091) 67108864, degreeTerms% "09304 1;09\
    306 -1;22575 -1;23071 -1;26698 -1;27176 -1;26889 -1;27228 -1;31062 -1;31224 -1;28938 -1;30\
    621 -1;35643 -1;36946 -1;36898 -1;36979 -1;38050 -1;38094 -1;38529 -1;38597 -1;39332 -1;39\
    423 -1;39503 -1;39594 -1;40082 -1;40187 -1;40403 -1;40458 -1;40576 -1;40617 -1;40651 -1;40\
    688 -1;40750 -1;40826 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09306 B11328.33;22575 B11328.94;23071 B11328.42;26698 B11328.70;27176 B11328.43;26889 B11328.8\
    4;27228 B11328.44;31062 B11328.71;31224 B11328.45;28938 B11328.91;30621 B11328.46;35643 B11328\
    .72;36946 B11328.47;36898 B11328.85;36979 B11328.48;38050 B11328.73;38094 B11328.49;38529 B113\
    28.95;38597 B11328.58;39332 B11328.78;39423 B11328.59;39503 B11328.88;39594 B11328.60;40082 B1\
    1328.79;40187 B11328.61;40403 B11328.93;40458 B11328.62;40576 B11328.80;40617 B11328.63;40651 \
    B11328.89;40688 B11328.64;40750 B11328.81;40826 B11328.65"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09304 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (14437) 67108864, degreeTerms% "09304 1;0930\
    5 -1;34738 -1;34822 -1;34971 -1;35327 -1;35200 -1;35379 -1;35938 -1;36072 -1;38502 -1;3859\
    6 -1;39331 -1;39422 -1;39502 -1;39593 -1;40081 -1;40186 -1;38529 -1;38597 -1;39332 -1;3942\
    3 -1;39503 -1;39594 -1;40082 -1;40187 -1;40403 -1;40458 -1;40576 -1;40617 -1;40651 -1;4068\
    8 -1;40750 -1;40826 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09305 B11328.33;34738 B11328.96;34822 B11328.50;34971 B11328.74;35327 B11328.51;35200 B11328.8\
    6;35379 B11328.52;35938 B11328.75;36072 B11328.53;38502 B11328.92;38596 B11328.54;39331 B11328\
    .76;39422 B11328.55;39502 B11328.87;39593 B11328.56;40081 B11328.77;40186 B11328.57;38529 B113\
    28.95;38597 B11328.58;39332 B11328.78;39423 B11328.59;39503 B11328.88;39594 B11328.60;40082 B1\
    1328.79;40187 B11328.61;40403 B11328.93;40458 B11328.62;40576 B11328.80;40617 B11328.63;40651 \
    B11328.89;40688 B11328.64;40750 B11328.81;40826 B11328.65"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03567 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-898129) 67108864, degreeTerms% "03567 1;03570 \
    -1;09317 -1;11338 -1;11492 -1;11850 -1;13760 -1;15000 -1;15136 -1;15537 -1;13820 -1;15014 -1;1\
    5150 -1;15543 -1;15237 -1;15623 -1;15810 -1;15864 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03570 B11328.0;09317 B11328.32;11338 B11328.19;11492 B11328.31;11850 B11328.97;13760 B113\
      28.27;15000 B11328.98;15136 B11328.28;15537 B11328.24;13820 B11328.5;15014 B11328.6;1515\
      0 B11328.7;15543 B11328.99;15237 B11328.100;15623 B11328.101;15810 B11328.102;15864 B113\
      28.16"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03567 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1527935) 67108864, degreeTerms% "03567 1;0\
    3579 -1;08504 -1;11338 -1;11285 -1;11850 -1;11362 -1;15000 -1;14916 -1;15537 -1;11383 -1;1\
    5014 -1;14923 -1;15543 -1;11870 -1;15623 -1;15583 -1;15864 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03579 B11328.0;08504 B11328.17;11285 B11328.18;11338 B11328.19;11850 B11328.97;11362 B113\
      28.21;14916 B11328.22;15000 B11328.98;15537 B11328.24;11383 B11328.2;14923 B11328.4;1501\
      4 B11328.6;15543 B11328.99;11870 B11328.103;15583 B11328.12;15623 B11328.101;15864 B1132\
      8.16"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03567 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-320647) 33554432, degreeTerms% "03567 1;03574 \
    -1;09188 -1;11492 -1;11285 -1;11850 -1;13631 -1;15136 -1;14916 -1;15537 -1;13671 -1;15150 -1;1\
    4923 -1;15543 -1;15178 -1;15810 -1;15583 -1;15864 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03574 B11328.0;09188 B11328.30;11285 B11328.18;11492 B11328.31;11850 B11328.97;13631 B113\
      28.26;14916 B11328.22;15136 B11328.28;15537 B11328.24;13671 B11328.3;14923 B11328.4;1515\
      0 B11328.7;15543 B11328.99;15178 B11328.104;15583 B11328.12;15810 B11328.102;15864 B1132\
      8.16"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03567 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-104773) 33554432, degreeTerms% "03567 1;03569 \
    -1;09246 -1;13760 -1;11362 -1;15000 -1;13631 -1;15136 -1;14916 -1;15537 -1;11565 -1;15237 -1;1\
    1870 -1;15623 -1;15178 -1;15810 -1;15583 -1;15864 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03569 B11328.0;09246 B11328.25;11362 B11328.21;13631 B11328.26;14916 B11328.22;13760 B113\
      28.27;15000 B11328.98;15136 B11328.28;15537 B11328.24;11565 B11328.9;11870 B11328.103;15\
      178 B11328.104;15583 B11328.12;15237 B11328.100;15623 B11328.101;15810 B11328.102;15864 \
      B11328.16"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03567 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1374607) 33554432, degreeTerms% "03567 1;0\
    3568 -1;09333 -1;13820 -1;11383 -1;15014 -1;13671 -1;15150 -1;14923 -1;15543 -1;11565 -1;1\
    5237 -1;11870 -1;15623 -1;15178 -1;15810 -1;15583 -1;15864 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03568 B11328.0;09333 B11328.1;11383 B11328.2;13671 B11328.3;14923 B11328.4;13820 B11328.5;1501\
    4 B11328.6;15150 B11328.7;15543 B11328.99;11565 B11328.9;11870 B11328.103;15178 B11328.104;155\
    83 B11328.12;15237 B11328.100;15623 B11328.101;15810 B11328.102;15864 B11328.16"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11328
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11344


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09311 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-997651) 33554432, degreeTerms% "09311 1;09317 -\
    1;17888 -1;19792 -1;19832 -1;21061 -1;23063 -1;27178 -1;27224 -1;31225 -1;23072 -1;27180 -1;27\
    226 -1;31226 -1;30626 -1;36957 -1;36978 -1;38097 -1;34823 -1;35328 -1;35378 -1;36074 -1;38598 \
    -1;39424 -1;39591 -1;40188 -1;38599 -1;39425 -1;39592 -1;40189 -1;40459 -1;40618 -1;40688 -1;4\
    0827 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09317 B11328.33;17888 B11328.34;19792 B11328.35;19832 B11328.36;21061 B11328.37;23063 B11328.3\
    8;27178 B11328.39;27224 B11328.40;31225 B11328.41;23072 B11328.42;27180 B11328.43;27226 B11328\
    .44;31226 B11328.45;30626 B11328.46;36957 B11328.47;36978 B11328.105;38097 B11328.49;34823 B11\
    328.50;35328 B11328.51;35378 B11328.52;36074 B11328.53;38598 B11328.54;39424 B11328.55;39591 B\
    11328.56;40188 B11328.57;38599 B11328.58;39425 B11328.59;39592 B11328.60;40189 B11328.61;4045\
    9 B11328.62;40618 B11328.63;40688 B11328.106;40827 B11328.65"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09311 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-37831) 16777216, degreeTerms% "09311 1;0931\
    6 -1;18898 -1;19792 -1;20980 -1;21061 -1;26700 -1;27178 -1;31063 -1;31225 -1;26702 -1;2718\
    0 -1;31065 -1;31226 -1;35657 -1;36957 -1;38052 -1;38097 -1;34974 -1;35328 -1;35940 -1;3607\
    4 -1;39333 -1;39424 -1;40083 -1;40188 -1;39334 -1;39425 -1;40084 -1;40189 -1;40577 -1;4061\
    8 -1;40751 -1;40827 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09316 B11328.33;18898 B11328.66;19792 B11328.35;20980 B11328.67;21061 B11328.37;26700 B11328.6\
    8;27178 B11328.39;31063 B11328.69;31225 B11328.41;26702 B11328.70;27180 B11328.43;31065 B11328\
    .71;31226 B11328.45;35657 B11328.72;36957 B11328.47;38052 B11328.73;38097 B11328.49;34974 B113\
    28.74;35328 B11328.51;35940 B11328.75;36074 B11328.53;39333 B11328.76;39424 B11328.55;40083 B1\
    1328.77;40188 B11328.57;39334 B11328.78;39425 B11328.59;40084 B11328.79;40189 B11328.61;40577 \
    B11328.80;40618 B11328.63;40751 B11328.81;40827 B11328.65"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09311 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2381379) 67108864, degreeTerms% "09311 1;09\
    315 -1;19336 -1;19832 -1;20980 -1;21061 -1;26878 -1;27224 -1;31063 -1;31225 -1;26885 -1;27\
    226 -1;31065 -1;31226 -1;36890 -1;36978 -1;38052 -1;38097 -1;35196 -1;35378 -1;35940 -1;36\
    074 -1;39500 -1;39591 -1;40083 -1;40188 -1;39501 -1;39592 -1;40084 -1;40189 -1;40651 -1;40\
    688 -1;40751 -1;40827 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09315 B11328.33;19336 B11328.82;19832 B11328.36;20980 B11328.67;21061 B11328.37;26878 B11328.8\
    3;27224 B11328.40;31063 B11328.69;31225 B11328.41;26885 B11328.84;27226 B11328.44;31065 B11328\
    .71;31226 B11328.45;36890 B11328.85;36978 B11328.105;38052 B11328.73;38097 B11328.49;35196 B11\
    328.86;35378 B11328.52;35940 B11328.75;36074 B11328.53;39500 B11328.87;39591 B11328.56;40083 B\
    11328.77;40188 B11328.57;39501 B11328.88;39592 B11328.60;40084 B11328.79;40189 B11328.61;4065\
    1 B11328.107;40688 B11328.106;40751 B11328.81;40827 B11328.65"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09311 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-183525) 8388608, degreeTerms% "09311 1;0931\
    4 -1;22567 -1;23063 -1;26700 -1;27178 -1;26878 -1;27224 -1;31063 -1;31225 -1;28945 -1;3062\
    6 -1;35657 -1;36957 -1;36890 -1;36978 -1;38052 -1;38097 -1;38516 -1;38598 -1;39333 -1;3942\
    4 -1;39500 -1;39591 -1;40083 -1;40188 -1;40404 -1;40459 -1;40577 -1;40618 -1;40651 -1;4068\
    8 -1;40751 -1;40827 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09314 B11328.33;22567 B11328.90;23063 B11328.38;26700 B11328.68;27178 B11328.39;26878 B11328.8\
    3;27224 B11328.40;31063 B11328.69;31225 B11328.41;28945 B11328.91;30626 B11328.46;35657 B11328\
    .72;36957 B11328.47;36890 B11328.85;36978 B11328.105;38052 B11328.73;38097 B11328.49;38516 B11\
    328.92;38598 B11328.54;39333 B11328.76;39424 B11328.55;39500 B11328.87;39591 B11328.56;40083 B\
    11328.77;40188 B11328.57;40404 B11328.93;40459 B11328.62;40577 B11328.80;40618 B11328.63;4065\
    1 B11328.107;40688 B11328.106;40751 B11328.81;40827 B11328.65"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09311 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1720613) 33554432, degreeTerms% "09311 1;09\
    313 -1;22576 -1;23072 -1;26702 -1;27180 -1;26885 -1;27226 -1;31065 -1;31226 -1;28945 -1;30\
    626 -1;35657 -1;36957 -1;36890 -1;36978 -1;38052 -1;38097 -1;38530 -1;38599 -1;39334 -1;39\
    425 -1;39501 -1;39592 -1;40084 -1;40189 -1;40404 -1;40459 -1;40577 -1;40618 -1;40651 -1;40\
    688 -1;40751 -1;40827 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09313 B11328.33;22576 B11328.94;23072 B11328.42;26702 B11328.70;27180 B11328.43;26885 B11328.8\
    4;27226 B11328.44;31065 B11328.71;31226 B11328.45;28945 B11328.91;30626 B11328.46;35657 B11328\
    .72;36957 B11328.47;36890 B11328.85;36978 B11328.105;38052 B11328.73;38097 B11328.49;38530 B11\
    328.108;38599 B11328.58;39334 B11328.78;39425 B11328.59;39501 B11328.88;39592 B11328.60;40084 \
    B11328.79;40189 B11328.61;40404 B11328.93;40459 B11328.62;40577 B11328.80;40618 B11328.63;4065\
    1 B11328.107;40688 B11328.106;40751 B11328.81;40827 B11328.65"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09311 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-981715) 33554432, degreeTerms% "09311 1;09312 -\
    1;34739 -1;34823 -1;34974 -1;35328 -1;35196 -1;35378 -1;35940 -1;36074 -1;38516 -1;38598 -1;39\
    333 -1;39424 -1;39500 -1;39591 -1;40083 -1;40188 -1;38530 -1;38599 -1;39334 -1;39425 -1;39501 \
    -1;39592 -1;40084 -1;40189 -1;40404 -1;40459 -1;40577 -1;40618 -1;40651 -1;40688 -1;40751 -1;4\
    0827 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09312 B11328.33;34739 B11328.96;34823 B11328.50;34974 B11328.74;35328 B11328.51;35196 B11328.8\
    6;35378 B11328.52;35940 B11328.75;36074 B11328.53;38516 B11328.92;38598 B11328.54;39333 B11328\
    .76;39424 B11328.55;39500 B11328.87;39591 B11328.56;40083 B11328.77;40188 B11328.57;38530 B113\
    28.108;38599 B11328.58;39334 B11328.78;39425 B11328.59;39501 B11328.88;39592 B11328.60;40084 B\
    11328.79;40189 B11328.61;40404 B11328.93;40459 B11328.62;40577 B11328.80;40618 B11328.63;4065\
    1 B11328.107;40688 B11328.106;40751 B11328.81;40827 B11328.65"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03521 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-159605) 16777216, degreeTerms% "03521 1;03522 -\
    1;09324 -1;11345 -1;11600 -1;11862 -1;13666 -1;14884 -1;15243 -1;15569 -1;13807 -1;14959 -1;15\
    255 -1;15612 -1;15129 -1;15511 -1;15799 -1;15833 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03522 B11328.0;09324 B11328.1;11345 B11328.2;13666 B11328.3;14884 B11328.4;13807 B11328.5;1495\
    9 B11328.6;15129 B11328.7;15511 B11328.8;11600 B11328.9;11862 B11328.10;15243 B11328.11;15569 \
    B11328.12;15255 B11328.13;15612 B11328.14;15799 B11328.109;15833 B11328.16"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03521 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-406235) 33554432, degreeTerms% "03521 1;03532 -\
    1;08480 -1;11345 -1;11344 -1;11862 -1;11258 -1;14884 -1;14882 -1;15569 -1;11303 -1;14959 -1;14\
    957 -1;15612 -1;11833 -1;15511 -1;15510 -1;15833 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03532 B11328.0;08480 B11328.17;11258 B11328.18;11303 B11328.19;11833 B11328.20;11344 B113\
      28.21;14882 B11328.22;14957 B11328.98;15510 B11328.24;11345 B11328.2;14884 B11328.4;1495\
      9 B11328.6;15511 B11328.8;11862 B11328.10;15569 B11328.12;15612 B11328.14;15833 B11328.1\
      6"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03521 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-103541) 16777216, degreeTerms% "03521 1;03523 -\
    1;09322 -1;11600 -1;11344 -1;11862 -1;13663 -1;15243 -1;14882 -1;15569 -1;13804 -1;15255 -1;14\
    957 -1;15612 -1;15127 -1;15799 -1;15510 -1;15833 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03523 B11328.0;09322 B11328.25;11344 B11328.21;13663 B11328.26;14882 B11328.22;13804 B11328.11\
    0;14957 B11328.98;15127 B11328.28;15510 B11328.24;11600 B11328.9;11862 B11328.10;15243 B11328.\
    11;15569 B11328.12;15255 B11328.13;15612 B11328.14;15799 B11328.109;15833 B11328.16"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03521 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-310273) 67108864, degreeTerms% "03521 1;03528 -\
    1;09180 -1;13666 -1;11258 -1;14884 -1;13663 -1;15243 -1;14882 -1;15569 -1;11483 -1;15129 -1;11\
    833 -1;15511 -1;15127 -1;15799 -1;15510 -1;15833 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03528 B11328.0;09180 B11328.30;11258 B11328.18;11483 B11328.31;11833 B11328.20;13663 B113\
      28.26;14882 B11328.22;15127 B11328.28;15510 B11328.24;13666 B11328.3;14884 B11328.4;1512\
      9 B11328.7;15511 B11328.8;15243 B11328.11;15569 B11328.12;15799 B11328.109;15833 B11328.\
      16"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03521 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-237527) 16777216, degreeTerms% "03521 1;03525 \
    -1;09300 -1;13807 -1;11303 -1;14959 -1;13804 -1;15255 -1;14957 -1;15612 -1;11483 -1;15129 -1;1\
    1833 -1;15511 -1;15127 -1;15799 -1;15510 -1;15833 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03525 B11328.0;09300 B11328.32;11303 B11328.19;11483 B11328.31;11833 B11328.20;13804 B113\
      28.110;14957 B11328.98;15127 B11328.28;15510 B11328.24;13807 B11328.5;14959 B11328.6;151\
      29 B11328.7;15511 B11328.8;15255 B11328.13;15612 B11328.14;15799 B11328.109;15833 B11328\
      .16"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09318 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-780697) 67108864, degreeTerms% "09318 1;09\
    324 -1;17889 -1;19793 -1;19842 -1;21062 -1;23055 -1;27168 -1;27235 -1;31228 -1;23073 -1;27\
    181 -1;27237 -1;31235 -1;30615 -1;36943 -1;36981 -1;38098 -1;34825 -1;35334 -1;35390 -1;36\
    081 -1;38600 -1;39426 -1;39602 -1;40190 -1;38604 -1;39430 -1;39604 -1;40194 -1;40460 -1;40\
    619 -1;40689 -1;40828 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09324 B11328.33;17889 B11328.34;19793 B11328.35;19842 B11328.36;21062 B11328.37;23055 B11328.3\
    8;27168 B11328.39;27235 B11328.40;31228 B11328.41;23073 B11328.42;27181 B11328.43;27237 B11328\
    .44;31235 B11328.45;30615 B11328.46;36943 B11328.47;36981 B11328.105;38098 B11328.49;34825 B11\
    328.50;35334 B11328.51;35390 B11328.52;36081 B11328.53;38600 B11328.54;39426 B11328.55;39602 B\
    11328.56;40190 B11328.57;38604 B11328.58;39430 B11328.59;39604 B11328.60;40194 B11328.61;4046\
    0 B11328.62;40619 B11328.63;40689 B11328.64;40828 B11328.65"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09318 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-324503) 67108864, degreeTerms% "09318 1;09\
    323 -1;18899 -1;19793 -1;20982 -1;21062 -1;26690 -1;27168 -1;31067 -1;31228 -1;26703 -1;27\
    181 -1;31080 -1;31235 -1;35640 -1;36943 -1;38054 -1;38098 -1;34982 -1;35334 -1;35947 -1;36\
    081 -1;39335 -1;39426 -1;40085 -1;40190 -1;39339 -1;39430 -1;40089 -1;40194 -1;40578 -1;40\
    619 -1;40752 -1;40828 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09323 B11328.33;18899 B11328.66;19793 B11328.35;20982 B11328.67;21062 B11328.37;26690 B11328.6\
    8;27168 B11328.39;31067 B11328.69;31228 B11328.41;26703 B11328.70;27181 B11328.43;31080 B11328\
    .71;31235 B11328.45;35640 B11328.72;36943 B11328.47;38054 B11328.73;38098 B11328.49;34982 B113\
    28.74;35334 B11328.51;35947 B11328.75;36081 B11328.53;39335 B11328.76;39426 B11328.55;40085 B1\
    1328.77;40190 B11328.57;39339 B11328.78;39430 B11328.59;40089 B11328.79;40194 B11328.61;40578 \
    B11328.80;40619 B11328.63;40752 B11328.81;40828 B11328.65"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09318 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-12175) 33554432, degreeTerms% "09318 1;09322 -\
    1;19353 -1;19842 -1;20982 -1;21062 -1;26899 -1;27235 -1;31067 -1;31228 -1;26904 -1;27237 -1;31\
    080 -1;31235 -1;36903 -1;36981 -1;38054 -1;38098 -1;35215 -1;35390 -1;35947 -1;36081 -1;39511 \
    -1;39602 -1;40085 -1;40190 -1;39513 -1;39604 -1;40089 -1;40194 -1;40652 -1;40689 -1;40752 -1;4\
    0828 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09322 B11328.33;19353 B11328.111;19842 B11328.36;20982 B11328.67;21062 B11328.37;26899 B11328.\
    83;27235 B11328.40;31067 B11328.69;31228 B11328.41;26904 B11328.84;27237 B11328.44;31080 B1132\
    8.71;31235 B11328.45;36903 B11328.85;36981 B11328.105;38054 B11328.73;38098 B11328.49;35215 B1\
    1328.112;35390 B11328.52;35947 B11328.75;36081 B11328.53;39511 B11328.87;39602 B11328.56;4008\
    5 B11328.77;40190 B11328.57;39513 B11328.88;39604 B11328.60;40089 B11328.79;40194 B11328.61;40\
    652 B11328.89;40689 B11328.64;40752 B11328.81;40828 B11328.65"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09318 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-942657) 67108864, degreeTerms% "09318 1;09\
    321 -1;22553 -1;23055 -1;26690 -1;27168 -1;26899 -1;27235 -1;31067 -1;31228 -1;28930 -1;30\
    615 -1;35640 -1;36943 -1;36903 -1;36981 -1;38054 -1;38098 -1;38494 -1;38600 -1;39335 -1;39\
    426 -1;39511 -1;39602 -1;40085 -1;40190 -1;40405 -1;40460 -1;40578 -1;40619 -1;40652 -1;40\
    689 -1;40752 -1;40828 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09321 B11328.33;22553 B11328.90;23055 B11328.38;26690 B11328.68;27168 B11328.39;26899 B11328.8\
    3;27235 B11328.40;31067 B11328.69;31228 B11328.41;28930 B11328.91;30615 B11328.46;35640 B11328\
    .72;36943 B11328.47;36903 B11328.85;36981 B11328.105;38054 B11328.73;38098 B11328.49;38494 B11\
    328.92;38600 B11328.54;39335 B11328.76;39426 B11328.55;39511 B11328.87;39602 B11328.56;40085 B\
    11328.77;40190 B11328.57;40405 B11328.93;40460 B11328.62;40578 B11328.80;40619 B11328.63;4065\
    2 B11328.89;40689 B11328.64;40752 B11328.81;40828 B11328.65"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09318 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-37757) 8388608, degreeTerms% "09318 1;0932\
    0 -1;22574 -1;23073 -1;26703 -1;27181 -1;26904 -1;27237 -1;31080 -1;31235 -1;28930 -1;3061\
    5 -1;35640 -1;36943 -1;36903 -1;36981 -1;38054 -1;38098 -1;38528 -1;38604 -1;39339 -1;3943\
    0 -1;39513 -1;39604 -1;40089 -1;40194 -1;40405 -1;40460 -1;40578 -1;40619 -1;40652 -1;4068\
    9 -1;40752 -1;40828 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09320 B11328.33;22574 B11328.113;23073 B11328.42;26703 B11328.70;27181 B11328.43;26904 B11328.\
    84;27237 B11328.44;31080 B11328.71;31235 B11328.45;28930 B11328.91;30615 B11328.46;35640 B1132\
    8.72;36943 B11328.47;36903 B11328.85;36981 B11328.105;38054 B11328.73;38098 B11328.49;38528 B1\
    1328.95;38604 B11328.58;39339 B11328.78;39430 B11328.59;39513 B11328.88;39604 B11328.60;40089 \
    B11328.79;40194 B11328.61;40405 B11328.93;40460 B11328.62;40578 B11328.80;40619 B11328.63;4065\
    2 B11328.89;40689 B11328.64;40752 B11328.81;40828 B11328.65"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11344
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11360


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09318 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1564551) 67108864, degreeTerms% "09318 1;09\
    319 -1;34741 -1;34825 -1;34982 -1;35334 -1;35215 -1;35390 -1;35947 -1;36081 -1;38494 -1;38\
    600 -1;39335 -1;39426 -1;39511 -1;39602 -1;40085 -1;40190 -1;38528 -1;38604 -1;39339 -1;39\
    430 -1;39513 -1;39604 -1;40089 -1;40194 -1;40405 -1;40460 -1;40578 -1;40619 -1;40652 -1;40\
    689 -1;40752 -1;40828 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09319 B11328.33;34741 B11328.96;34825 B11328.50;34982 B11328.74;35334 B11328.51;35215 B11328.1\
    12;35390 B11328.52;35947 B11328.75;36081 B11328.53;38494 B11328.92;38600 B11328.54;39335 B1132\
    8.76;39426 B11328.55;39511 B11328.87;39602 B11328.56;40085 B11328.77;40190 B11328.57;38528 B11\
    328.95;38604 B11328.58;39339 B11328.78;39430 B11328.59;39513 B11328.88;39604 B11328.60;40089 B\
    11328.79;40194 B11328.61;40405 B11328.93;40460 B11328.62;40578 B11328.80;40619 B11328.63;4065\
    2 B11328.89;40689 B11328.64;40752 B11328.81;40828 B11328.65"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03537 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1075439) 67108864, degreeTerms% "03537 1;03538 \
    -1;09330 -1;11351 -1;11605 -1;11867 -1;13706 -2;14896 -2;15249 -2;15580 -2;15155 -1;15517 -1;1\
    5803 -1;15839 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03538 B11328.0;09330 B11328.1;11351 B11328.2;13706 B11328.3;14896 B11328.4;13706 B11328.5;1489\
    6 B11328.6;15155 B11328.7;15517 B11328.8;11605 B11328.9;11867 B11328.10;15249 B11328.11;15580 \
    B11328.12;15249 B11328.13;15580 B11328.14;15803 B11328.15;15839 B11328.16"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03537 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-478791) 67108864, degreeTerms% "03537 1;03545 -\
    1;08486 -1;11351 -1;11350 -1;11867 -1;11264 -2;14896 -2;14894 -2;15580 -2;11838 -1;15517 -1;15\
    516 -1;15839 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03545 B11328.0;08486 B11328.17;11264 B11328.18;11264 B11328.19;11838 B11328.20;11350 B113\
      28.21;14894 B11328.22;14894 B11328.98;15516 B11328.24;11351 B11328.2;14896 B11328.4;1489\
      6 B11328.6;15517 B11328.8;11867 B11328.10;15580 B11328.12;15580 B11328.14;15839 B11328.1\
      6"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03537 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1705963) 67108864, degreeTerms% "03537 1;03539 \
    -1;09328 -1;11605 -1;11350 -1;11867 -1;13703 -2;15249 -2;14894 -2;15580 -2;15153 -1;15803 -1;1\
    5516 -1;15839 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03539 B11328.0;09328 B11328.25;11350 B11328.21;13703 B11328.26;14894 B11328.22;13703 B11328.11\
    0;14894 B11328.98;15153 B11328.28;15516 B11328.24;11605 B11328.9;11867 B11328.10;15249 B11328.\
    11;15580 B11328.12;15249 B11328.13;15580 B11328.14;15803 B11328.15;15839 B11328.16"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03537 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-43299) 4194304, degreeTerms% "03537 1;03541 -1;\
    09199 -1;13706 -1;11264 -1;14896 -1;13703 -1;15249 -1;14894 -1;15580 -1;11502 -1;15155 -1;1183\
    8 -1;15517 -1;15153 -1;15803 -1;15516 -1;15839 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03541 B11328.114;09199 B11328.30;11264 B11328.18;11502 B11328.31;11838 B11328.20;13703 B11328.\
    26;14894 B11328.22;15153 B11328.28;15516 B11328.24;13706 B11328.3;14896 B11328.4;15155 B11328.\
    7;15517 B11328.8;15249 B11328.11;15580 B11328.12;15803 B11328.15;15839 B11328.16"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-43299) 4194304, degreeTerms% "03537 1;03541 -1;\
    09199 -1;13706 -1;11264 -1;14896 -1;13703 -1;15249 -1;14894 -1;15580 -1;11502 -1;15155 -1;1183\
    8 -1;15517 -1;15153 -1;15803 -1;15516 -1;15839 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09325 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-315195) 67108864, degreeTerms% "09325 1;09330 -\
    1;17890 -1;19794 -1;19843 -1;21063 -1;23059 -2;27170 -2;27236 -2;31230 -2;30618 -1;36944 -1;36\
    982 -1;38099 -1;34826 -1;35335 -1;35391 -1;36082 -1;38601 -2;39427 -2;39603 -2;40191 -2;40461 \
    -1;40620 -1;40690 -1;40829 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09330 B11328.33;17890 B11328.34;19794 B11328.35;19843 B11328.36;21063 B11328.37;23059 B11328.3\
    8;27170 B11328.39;27236 B11328.40;31230 B11328.41;23059 B11328.42;27170 B11328.43;27236 B11328\
    .44;31230 B11328.45;30618 B11328.46;36944 B11328.47;36982 B11328.48;38099 B11328.49;34826 B113\
    28.50;35335 B11328.51;35391 B11328.52;36082 B11328.53;38601 B11328.54;39427 B11328.55;39603 B1\
    1328.56;40191 B11328.57;38601 B11328.58;39427 B11328.59;39603 B11328.60;40191 B11328.61;40461 \
    B11328.62;40620 B11328.63;40690 B11328.64;40829 B11328.65"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09325 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (129479) 67108864, degreeTerms% "09325 1;0932\
    9 -1;18900 -1;19794 -1;20983 -1;21063 -1;26692 -2;27170 -2;31069 -2;31230 -2;35641 -1;3694\
    4 -1;38055 -1;38099 -1;34983 -1;35335 -1;35948 -1;36082 -1;39336 -2;39427 -2;40086 -2;4019\
    1 -2;40579 -1;40620 -1;40753 -1;40829 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09329 B11328.33;18900 B11328.66;19794 B11328.35;20983 B11328.67;21063 B11328.37;26692 B11328.6\
    8;27170 B11328.39;31069 B11328.69;31230 B11328.41;26692 B11328.70;27170 B11328.43;31069 B11328\
    .71;31230 B11328.45;35641 B11328.72;36944 B11328.47;38055 B11328.73;38099 B11328.49;34983 B113\
    28.74;35335 B11328.51;35948 B11328.75;36082 B11328.53;39336 B11328.76;39427 B11328.55;40086 B1\
    1328.77;40191 B11328.57;39336 B11328.78;39427 B11328.59;40086 B11328.79;40191 B11328.61;40579 \
    B11328.80;40620 B11328.63;40753 B11328.81;40829 B11328.65"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09325 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-348317) 67108864, degreeTerms% "09325 1;09328 -\
    1;19354 -1;19843 -1;20983 -1;21063 -1;26901 -2;27236 -2;31069 -2;31230 -2;36905 -1;36982 -1;38\
    055 -1;38099 -1;35216 -1;35391 -1;35948 -1;36082 -1;39512 -2;39603 -2;40086 -2;40191 -2;40653 \
    -1;40690 -1;40753 -1;40829 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09328 B11328.33;19354 B11328.111;19843 B11328.36;20983 B11328.67;21063 B11328.37;26901 B11328.\
    83;27236 B11328.40;31069 B11328.69;31230 B11328.41;26901 B11328.84;27236 B11328.44;31069 B1132\
    8.71;31230 B11328.45;36905 B11328.85;36982 B11328.48;38055 B11328.73;38099 B11328.49;35216 B11\
    328.112;35391 B11328.52;35948 B11328.75;36082 B11328.53;39512 B11328.87;39603 B11328.56;40086 \
    B11328.77;40191 B11328.57;39512 B11328.88;39603 B11328.60;40086 B11328.79;40191 B11328.61;4065\
    3 B11328.89;40690 B11328.64;40753 B11328.81;40829 B11328.65"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09325 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (230075) 67108864, degreeTerms% "09325 1;0932\
    7 -1;22559 -1;23059 -1;26692 -1;27170 -1;26901 -1;27236 -1;31069 -1;31230 -1;28933 -1;3061\
    8 -1;35641 -1;36944 -1;36905 -1;36982 -1;38055 -1;38099 -1;38500 -1;38601 -1;39336 -1;3942\
    7 -1;39512 -1;39603 -1;40086 -1;40191 -1;40406 -1;40461 -1;40579 -1;40620 -1;40653 -1;4069\
    0 -1;40753 -1;40829 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09327 B11328.115;22559 B11328.90;23059 B11328.38;26692 B11328.68;27170 B11328.39;26901 B11328.\
    83;27236 B11328.40;31069 B11328.69;31230 B11328.41;28933 B11328.91;30618 B11328.46;35641 B1132\
    8.72;36944 B11328.47;36905 B11328.85;36982 B11328.48;38055 B11328.73;38099 B11328.49;38500 B11\
    328.92;38601 B11328.54;39336 B11328.76;39427 B11328.55;39512 B11328.87;39603 B11328.56;40086 B\
    11328.77;40191 B11328.57;40406 B11328.93;40461 B11328.62;40579 B11328.80;40620 B11328.63;4065\
    3 B11328.89;40690 B11328.64;40753 B11328.81;40829 B11328.65"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (230075) 67108864, degreeTerms% "09325 1;09327 -\
    1;22559 -1;23059 -1;26692 -1;27170 -1;26901 -1;27236 -1;31069 -1;31230 -1;28933 -1;30618 -1;35\
    641 -1;36944 -1;36905 -1;36982 -1;38055 -1;38099 -1;38500 -1;38601 -1;39336 -1;39427 -1;39512 \
    -1;39603 -1;40086 -1;40191 -1;40406 -1;40461 -1;40579 -1;40620 -1;40653 -1;40690 -1;40753 -1;4\
    0829 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09325 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1144713) 67108864, degreeTerms% "09325 1;0\
    9326 -1;34742 -1;34826 -1;34983 -1;35335 -1;35216 -1;35391 -1;35948 -1;36082 -1;38500 -2;3\
    8601 -2;39336 -2;39427 -2;39512 -2;39603 -2;40086 -2;40191 -2;40406 -1;40461 -1;40579 -1;4\
    0620 -1;40653 -1;40690 -1;40753 -1;40829 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09326 B11328.33;34742 B11328.96;34826 B11328.50;34983 B11328.74;35335 B11328.51;35216 B11328.1\
    12;35391 B11328.52;35948 B11328.75;36082 B11328.53;38500 B11328.92;38601 B11328.54;39336 B1132\
    8.76;39427 B11328.55;39512 B11328.87;39603 B11328.56;40086 B11328.77;40191 B11328.57;38500 B11\
    328.95;38601 B11328.58;39336 B11328.78;39427 B11328.59;39512 B11328.88;39603 B11328.60;40086 B\
    11328.79;40191 B11328.61;40406 B11328.93;40461 B11328.62;40579 B11328.80;40620 B11328.63;4065\
    3 B11328.89;40690 B11328.64;40753 B11328.81;40829 B11328.65"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03562 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-900791) 33554432, degreeTerms% "03562 1;03563 \
    -1;09337 -1;11386 -1;11568 -1;11872 -1;13673 -1;14924 -1;15181 -1;15586 -1;13819 -1;15013 -1;1\
    5238 -1;15624 -1;15148 -1;15542 -1;15808 -1;15862 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03563 B11328.0;09337 B11328.1;11386 B11328.2;13673 B11328.3;14924 B11328.4;13819 B11328.5;1501\
    3 B11328.6;15148 B11328.7;15542 B11328.8;11568 B11328.9;11872 B11328.10;15181 B11328.104;1558\
    6 B11328.12;15238 B11328.100;15624 B11328.14;15808 B11328.109;15862 B11328.16"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03562 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-968311) 67108864, degreeTerms% "03562 1;03577 \
    -1;08502 -1;11386 -1;11364 -1;11872 -1;11283 -1;14924 -1;14915 -1;15586 -1;11335 -1;15013 -1;1\
    4997 -1;15624 -1;11848 -1;15542 -1;15534 -1;15862 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03577 B11328.0;08502 B11328.17;11283 B11328.18;11335 B11328.19;11848 B11328.20;11364 B113\
      28.21;14915 B11328.22;14997 B11328.98;15534 B11328.24;11386 B11328.2;14924 B11328.4;1501\
      3 B11328.6;15542 B11328.8;11872 B11328.10;15586 B11328.12;15624 B11328.14;15862 B11328.1\
      6"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03562 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (379577) 67108864, degreeTerms% "03562 1;03565 -\
    1;09248 -1;11568 -1;11364 -1;11872 -1;13630 -1;15181 -1;14915 -1;15586 -1;13758 -1;15238 -1;14\
    997 -1;15624 -1;15134 -1;15808 -1;15534 -1;15862 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03565 B11328.0;09248 B11328.25;11364 B11328.21;13630 B11328.26;14915 B11328.22;13758 B113\
      28.27;14997 B11328.98;15134 B11328.28;15534 B11328.24;11568 B11328.9;11872 B11328.10;151\
      81 B11328.104;15586 B11328.12;15238 B11328.100;15624 B11328.14;15808 B11328.109;15862 B1\
      1328.16"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03562 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-88531) 67108864, degreeTerms% "03562 1;03572 -\
    1;09186 -1;13673 -1;11283 -1;14924 -1;13630 -1;15181 -1;14915 -1;15586 -1;11489 -1;15148 -1;11\
    848 -1;15542 -1;15134 -1;15808 -1;15534 -1;15862 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03572 B11328.0;09186 B11328.30;11283 B11328.18;11489 B11328.31;11848 B11328.20;13630 B113\
      28.26;14915 B11328.22;15134 B11328.28;15534 B11328.24;13673 B11328.3;14924 B11328.4;1514\
      8 B11328.7;15542 B11328.8;15181 B11328.104;15586 B11328.12;15808 B11328.109;15862 B11328\
      .16"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11360
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11376


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03562 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-104621) 4194304, degreeTerms% "03562 1;0356\
    8 -1;09313 -1;13819 -1;11335 -1;15013 -1;13758 -1;15238 -1;14997 -1;15624 -1;11489 -1;1514\
    8 -1;11848 -1;15542 -1;15134 -1;15808 -1;15534 -1;15862 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03568 B11328.0;09313 B11328.32;11335 B11328.19;11489 B11328.31;11848 B11328.20;13758 B113\
      28.27;14997 B11328.98;15134 B11328.28;15534 B11328.24;13819 B11328.5;15013 B11328.6;1514\
      8 B11328.7;15542 B11328.8;15238 B11328.100;15624 B11328.14;15808 B11328.109;15862 B11328\
      .16"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09331 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1281875) 67108864, degreeTerms% "09331 1;09\
    337 -1;17891 -1;19796 -1;19838 -1;21064 -1;23056 -1;27172 -1;27227 -1;31231 -1;23074 -1;27\
    185 -1;27234 -1;31237 -1;30616 -1;36948 -1;36979 -1;38102 -1;34827 -1;35336 -1;35387 -1;36\
    084 -1;38602 -1;39428 -1;39597 -1;40192 -1;38606 -1;39432 -1;39601 -1;40196 -1;40462 -1;40\
    621 -1;40691 -1;40830 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09337 B11328.33;17891 B11328.34;19796 B11328.35;19838 B11328.36;21064 B11328.37;23056 B11328.3\
    8;27172 B11328.39;27227 B11328.116;31231 B11328.41;23074 B11328.42;27185 B11328.43;27234 B1132\
    8.117;31237 B11328.45;30616 B11328.46;36948 B11328.47;36979 B11328.105;38102 B11328.49;34827 B\
    11328.50;35336 B11328.51;35387 B11328.52;36084 B11328.53;38602 B11328.54;39428 B11328.55;3959\
    7 B11328.56;40192 B11328.57;38606 B11328.58;39432 B11328.59;39601 B11328.60;40196 B11328.61;40\
    462 B11328.62;40621 B11328.63;40691 B11328.106;40830 B11328.65"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09331 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-437873) 67108864, degreeTerms% "09331 1;09336 -\
    1;18905 -1;19796 -1;20985 -1;21064 -1;26694 -1;27172 -1;31070 -1;31231 -1;26707 -1;27185 -1;31\
    083 -1;31237 -1;35645 -1;36948 -1;38057 -1;38102 -1;34987 -1;35336 -1;35950 -1;36084 -1;39337 \
    -1;39428 -1;40087 -1;40192 -1;39341 -1;39432 -1;40091 -1;40196 -1;40580 -1;40621 -1;40754 -1;4\
    0830 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09336 B11328.33;18905 B11328.66;19796 B11328.35;20985 B11328.67;21064 B11328.37;26694 B11328.6\
    8;27172 B11328.39;31070 B11328.69;31231 B11328.41;26707 B11328.70;27185 B11328.43;31083 B11328\
    .71;31237 B11328.45;35645 B11328.72;36948 B11328.47;38057 B11328.73;38102 B11328.49;34987 B113\
    28.74;35336 B11328.51;35950 B11328.75;36084 B11328.53;39337 B11328.76;39428 B11328.55;40087 B1\
    1328.77;40192 B11328.57;39341 B11328.78;39432 B11328.59;40091 B11328.79;40196 B11328.61;40580 \
    B11328.80;40621 B11328.63;40754 B11328.81;40830 B11328.65"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09331 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (74053) 16777216, degreeTerms% "09331 1;0933\
    5 -1;19348 -1;19838 -1;20985 -1;21064 -1;26881 -1;27227 -1;31070 -1;31231 -1;26894 -1;2723\
    4 -1;31083 -1;31237 -1;36892 -1;36979 -1;38057 -1;38102 -1;35212 -1;35387 -1;35950 -1;3608\
    4 -1;39506 -1;39597 -1;40087 -1;40192 -1;39510 -1;39601 -1;40091 -1;40196 -1;40654 -1;4069\
    1 -1;40754 -1;40830 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09335 B11328.33;19348 B11328.82;19838 B11328.36;20985 B11328.67;21064 B11328.37;26881 B11328.8\
    3;27227 B11328.116;31070 B11328.69;31231 B11328.41;26894 B11328.84;27234 B11328.117;31083 B113\
    28.71;31237 B11328.45;36892 B11328.85;36979 B11328.105;38057 B11328.73;38102 B11328.49;35212 B\
    11328.86;35387 B11328.52;35950 B11328.75;36084 B11328.53;39506 B11328.87;39597 B11328.56;4008\
    7 B11328.77;40192 B11328.57;39510 B11328.88;39601 B11328.60;40091 B11328.79;40196 B11328.61;40\
    654 B11328.107;40691 B11328.106;40754 B11328.81;40830 B11328.65"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09331 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1507857) 67108864, degreeTerms% "09331 1;09\
    334 -1;22554 -1;23056 -1;26694 -1;27172 -1;26881 -1;27227 -1;31070 -1;31231 -1;28931 -1;30\
    616 -1;35645 -1;36948 -1;36892 -1;36979 -1;38057 -1;38102 -1;38496 -1;38602 -1;39337 -1;39\
    428 -1;39506 -1;39597 -1;40087 -1;40192 -1;40407 -1;40462 -1;40580 -1;40621 -1;40654 -1;40\
    691 -1;40754 -1;40830 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09334 B11328.33;22554 B11328.90;23056 B11328.38;26694 B11328.68;27172 B11328.39;26881 B11328.8\
    3;27227 B11328.116;31070 B11328.69;31231 B11328.41;28931 B11328.91;30616 B11328.46;35645 B1132\
    8.72;36948 B11328.47;36892 B11328.85;36979 B11328.105;38057 B11328.73;38102 B11328.49;38496 B1\
    1328.92;38602 B11328.54;39337 B11328.76;39428 B11328.55;39506 B11328.87;39597 B11328.56;40087 \
    B11328.77;40192 B11328.57;40407 B11328.93;40462 B11328.62;40580 B11328.80;40621 B11328.63;4065\
    4 B11328.107;40691 B11328.106;40754 B11328.81;40830 B11328.65"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09331 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-2530715) 67108864, degreeTerms% "09331 1;09\
    333 -1;22576 -1;23074 -1;26707 -1;27185 -1;26894 -1;27234 -1;31083 -1;31237 -1;28931 -1;30\
    616 -1;35645 -1;36948 -1;36892 -1;36979 -1;38057 -1;38102 -1;38530 -1;38606 -1;39341 -1;39\
    432 -1;39510 -1;39601 -1;40091 -1;40196 -1;40407 -1;40462 -1;40580 -1;40621 -1;40654 -1;40\
    691 -1;40754 -1;40830 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09333 B11328.33;22576 B11328.113;23074 B11328.42;26707 B11328.70;27185 B11328.43;26894 B11328.\
    84;27234 B11328.117;31083 B11328.71;31237 B11328.45;28931 B11328.91;30616 B11328.46;35645 B113\
    28.72;36948 B11328.47;36892 B11328.85;36979 B11328.105;38057 B11328.73;38102 B11328.49;38530 B\
    11328.95;38606 B11328.58;39341 B11328.78;39432 B11328.59;39510 B11328.88;39601 B11328.60;4009\
    1 B11328.79;40196 B11328.61;40407 B11328.93;40462 B11328.62;40580 B11328.80;40621 B11328.63;40\
    654 B11328.107;40691 B11328.106;40754 B11328.81;40830 B11328.65"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09331 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1202649) 33554432, degreeTerms% "09331 1;09\
    332 -1;34743 -1;34827 -1;34987 -1;35336 -1;35212 -1;35387 -1;35950 -1;36084 -1;38496 -1;38\
    602 -1;39337 -1;39428 -1;39506 -1;39597 -1;40087 -1;40192 -1;38530 -1;38606 -1;39341 -1;39\
    432 -1;39510 -1;39601 -1;40091 -1;40196 -1;40407 -1;40462 -1;40580 -1;40621 -1;40654 -1;40\
    691 -1;40754 -1;40830 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09332 B11328.33;34743 B11328.96;34827 B11328.50;34987 B11328.74;35336 B11328.51;35212 B11328.8\
    6;35387 B11328.52;35950 B11328.75;36084 B11328.53;38496 B11328.92;38602 B11328.54;39337 B11328\
    .76;39428 B11328.55;39506 B11328.87;39597 B11328.56;40087 B11328.77;40192 B11328.57;38530 B113\
    28.95;38606 B11328.58;39341 B11328.78;39432 B11328.59;39510 B11328.88;39601 B11328.60;40091 B1\
    1328.79;40196 B11328.61;40407 B11328.93;40462 B11328.62;40580 B11328.80;40621 B11328.63;40654 \
    B11328.107;40691 B11328.106;40754 B11328.81;40830 B11328.65"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03583 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2630961) 67108864, degreeTerms% "03583 1;03584 \
    -1;09344 -1;11393 -1;11575 -1;11879 -1;13720 -1;14952 -1;15224 -1;15600 -1;13753 -1;14985 -1;1\
    5195 -1;15618 -1;15172 -1;15555 -1;15816 -1;15869 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03584 B11328.0;09344 B11328.1;11393 B11328.2;13720 B11328.3;14952 B11328.4;13753 B11328.5;1498\
    5 B11328.6;15172 B11328.7;15555 B11328.8;11575 B11328.118;11879 B11328.10;15224 B11328.104;156\
    00 B11328.12;15195 B11328.100;15618 B11328.14;15816 B11328.109;15869 B11328.16"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03583 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-327961) 67108864, degreeTerms% "03583 1;03598 -\
    1;08509 -1;11393 -1;11371 -1;11879 -1;11296 -1;14952 -1;14936 -1;15600 -1;11322 -1;14985 -1;14\
    976 -1;15618 -1;11854 -1;15555 -1;15547 -1;15869 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03598 B11328.0;08509 B11328.17;11296 B11328.18;11322 B11328.19;11854 B11328.20;11371 B113\
      28.21;14936 B11328.22;14976 B11328.98;15547 B11328.24;11393 B11328.2;14952 B11328.4;1498\
      5 B11328.6;15555 B11328.8;11879 B11328.10;15600 B11328.12;15618 B11328.14;15869 B11328.1\
      6"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03583 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1337807) 67108864, degreeTerms% "03583 1;03586 \
    -1;09255 -1;11575 -1;11371 -1;11879 -1;13689 -1;15224 -1;14936 -1;15600 -1;13651 -1;15195 -1;1\
    4976 -1;15618 -1;15159 -1;15816 -1;15547 -1;15869 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03586 B11328.0;09255 B11328.119;11371 B11328.21;13689 B11328.26;14936 B11328.22;13651 B11328.1\
    10;14976 B11328.98;15159 B11328.28;15547 B11328.24;11575 B11328.118;11879 B11328.10;15224 B113\
    28.104;15600 B11328.12;15195 B11328.100;15618 B11328.14;15816 B11328.109;15869 B11328.16"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03583 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (33379) 4194304, degreeTerms% "03583 1;03593 -1;\
    09212 -1;13720 -1;11296 -1;14952 -1;13689 -1;15224 -1;14936 -1;15600 -1;11507 -1;15172 -1;1185\
    4 -1;15555 -1;15159 -1;15816 -1;15547 -1;15869 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03593 B11328.0;09212 B11328.30;11296 B11328.18;11507 B11328.31;11854 B11328.20;13689 B113\
      28.26;14936 B11328.22;15159 B11328.28;15547 B11328.24;13720 B11328.3;14952 B11328.4;1517\
      2 B11328.7;15555 B11328.8;15224 B11328.104;15600 B11328.12;15816 B11328.109;15869 B11328\
      .16"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03583 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1135759) 67108864, degreeTerms% "03583 1;0\
    3589 -1;09239 -1;13753 -1;11322 -1;14985 -1;13651 -1;15195 -1;14976 -1;15618 -1;11507 -1;1\
    5172 -1;11854 -1;15555 -1;15159 -1;15816 -1;15547 -1;15869 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03589 B11328.0;09239 B11328.32;11322 B11328.19;11507 B11328.31;11854 B11328.20;13651 B113\
      28.110;14976 B11328.98;15159 B11328.28;15547 B11328.24;13753 B11328.5;14985 B11328.6;151\
      72 B11328.7;15555 B11328.8;15195 B11328.100;15618 B11328.14;15816 B11328.109;15869 B1132\
      8.16"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09338 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1597529) 67108864, degreeTerms% "09338 1;0\
    9344 -1;17892 -1;19797 -1;19839 -1;21065 -1;23060 -1;27174 -1;27232 -1;31233 -1;23064 -1;2\
    7183 -1;27229 -1;31236 -1;30619 -1;36950 -1;36980 -1;38103 -1;34828 -1;35337 -1;35388 -1;3\
    6085 -1;38603 -1;39429 -1;39600 -1;40193 -1;38605 -1;39431 -1;39598 -1;40195 -1;40463 -1;4\
    0622 -1;40692 -1;40831 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09344 B11328.33;17892 B11328.34;19797 B11328.35;19839 B11328.120;21065 B11328.37;23060 B11328.\
    38;27174 B11328.39;27232 B11328.116;31233 B11328.41;23064 B11328.42;27183 B11328.43;27229 B113\
    28.117;31236 B11328.45;30619 B11328.46;36950 B11328.47;36980 B11328.121;38103 B11328.49;34828 \
    B11328.50;35337 B11328.51;35388 B11328.122;36085 B11328.53;38603 B11328.54;39429 B11328.55;396\
    00 B11328.56;40193 B11328.57;38605 B11328.58;39431 B11328.59;39598 B11328.60;40195 B11328.61;4\
    0463 B11328.62;40622 B11328.63;40692 B11328.123;40831 B11328.65"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09338 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-303567) 67108864, degreeTerms% "09338 1;09\
    343 -1;18906 -1;19797 -1;20986 -1;21065 -1;26696 -1;27174 -1;31072 -1;31233 -1;26705 -1;27\
    183 -1;31081 -1;31236 -1;35647 -1;36950 -1;38058 -1;38103 -1;34988 -1;35337 -1;35951 -1;36\
    085 -1;39338 -1;39429 -1;40088 -1;40193 -1;39340 -1;39431 -1;40090 -1;40195 -1;40581 -1;40\
    622 -1;40755 -1;40831 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09343 B11328.33;18906 B11328.66;19797 B11328.35;20986 B11328.67;21065 B11328.37;26696 B11328.6\
    8;27174 B11328.39;31072 B11328.69;31233 B11328.41;26705 B11328.70;27183 B11328.43;31081 B11328\
    .71;31236 B11328.45;35647 B11328.72;36950 B11328.47;38058 B11328.73;38103 B11328.49;34988 B113\
    28.74;35337 B11328.51;35951 B11328.75;36085 B11328.53;39338 B11328.76;39429 B11328.55;40088 B1\
    1328.77;40193 B11328.57;39340 B11328.78;39431 B11328.59;40090 B11328.79;40195 B11328.61;40581 \
    B11328.80;40622 B11328.63;40755 B11328.81;40831 B11328.65"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09338 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1376685) 67108864, degreeTerms% "09338 1;0\
    9342 -1;19349 -1;19839 -1;20986 -1;21065 -1;26892 -1;27232 -1;31072 -1;31233 -1;26883 -1;2\
    7229 -1;31081 -1;31236 -1;36894 -1;36980 -1;38058 -1;38103 -1;35213 -1;35388 -1;35951 -1;3\
    6085 -1;39509 -1;39600 -1;40088 -1;40193 -1;39507 -1;39598 -1;40090 -1;40195 -1;40655 -1;4\
    0692 -1;40755 -1;40831 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09342 B11328.33;19349 B11328.124;19839 B11328.120;20986 B11328.67;21065 B11328.37;26892 B11328\
    .83;27232 B11328.116;31072 B11328.69;31233 B11328.41;26883 B11328.84;27229 B11328.117;31081 B1\
    1328.71;31236 B11328.45;36894 B11328.125;36980 B11328.121;38058 B11328.73;38103 B11328.49;3521\
    3 B11328.126;35388 B11328.122;35951 B11328.75;36085 B11328.53;39509 B11328.87;39600 B11328.56;\
    40088 B11328.77;40193 B11328.57;39507 B11328.88;39598 B11328.60;40090 B11328.79;40195 B11328.6\
    1;40655 B11328.127;40692 B11328.123;40755 B11328.81;40831 B11328.65"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09338 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-341835) 16777216, degreeTerms% "09338 1;09\
    341 -1;22561 -1;23060 -1;26696 -1;27174 -1;26892 -1;27232 -1;31072 -1;31233 -1;28934 -1;30\
    619 -1;35647 -1;36950 -1;36894 -1;36980 -1;38058 -1;38103 -1;38504 -1;38603 -1;39338 -1;39\
    429 -1;39509 -1;39600 -1;40088 -1;40193 -1;40408 -1;40463 -1;40581 -1;40622 -1;40655 -1;40\
    692 -1;40755 -1;40831 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09341 B11328.33;22561 B11328.90;23060 B11328.38;26696 B11328.68;27174 B11328.39;26892 B11328.8\
    3;27232 B11328.116;31072 B11328.69;31233 B11328.41;28934 B11328.91;30619 B11328.46;35647 B1132\
    8.72;36950 B11328.47;36894 B11328.125;36980 B11328.121;38058 B11328.73;38103 B11328.49;38504 B\
    11328.92;38603 B11328.54;39338 B11328.76;39429 B11328.55;39509 B11328.87;39600 B11328.56;4008\
    8 B11328.77;40193 B11328.57;40408 B11328.93;40463 B11328.62;40581 B11328.80;40622 B11328.63;40\
    655 B11328.127;40692 B11328.123;40755 B11328.81;40831 B11328.65"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11376
end
end

/- ENReplay.Batches.Degree.B0178 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows11392


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09338 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-193213) 33554432, degreeTerms% "09338 1;09340 -\
    1;22566 -1;23064 -1;26705 -1;27183 -1;26883 -1;27229 -1;31081 -1;31236 -1;28934 -1;30619 -1;35\
    647 -1;36950 -1;36894 -1;36980 -1;38058 -1;38103 -1;38515 -1;38605 -1;39340 -1;39431 -1;39507 \
    -1;39598 -1;40090 -1;40195 -1;40408 -1;40463 -1;40581 -1;40622 -1;40655 -1;40692 -1;40755 -1;4\
    0831 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09340 B11328.33;22566 B11328.113;23064 B11328.42;26705 B11328.70;27183 B11328.43;26883 B11328.\
    84;27229 B11328.117;31081 B11328.71;31236 B11328.45;28934 B11328.91;30619 B11328.46;35647 B113\
    28.72;36950 B11328.47;36894 B11328.125;36980 B11328.121;38058 B11328.73;38103 B11328.49;38515 \
    B11328.95;38605 B11328.58;39340 B11328.78;39431 B11328.59;39507 B11328.88;39598 B11328.60;4009\
    0 B11328.79;40195 B11328.61;40408 B11328.93;40463 B11328.62;40581 B11328.80;40622 B11328.63;40\
    655 B11328.127;40692 B11328.123;40755 B11328.81;40831 B11328.65"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09338 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-3408807) 67108864, degreeTerms% "09338 1;09\
    339 -1;34744 -1;34828 -1;34988 -1;35337 -1;35213 -1;35388 -1;35951 -1;36085 -1;38504 -1;38\
    603 -1;39338 -1;39429 -1;39509 -1;39600 -1;40088 -1;40193 -1;38515 -1;38605 -1;39340 -1;39\
    431 -1;39507 -1;39598 -1;40090 -1;40195 -1;40408 -1;40463 -1;40581 -1;40622 -1;40655 -1;40\
    692 -1;40755 -1;40831 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09339 B11328.33;34744 B11328.96;34828 B11328.50;34988 B11328.74;35337 B11328.51;35213 B11328.1\
    26;35388 B11328.122;35951 B11328.75;36085 B11328.53;38504 B11328.92;38603 B11328.54;39338 B113\
    28.76;39429 B11328.55;39509 B11328.87;39600 B11328.56;40088 B11328.77;40193 B11328.57;38515 B1\
    1328.95;38605 B11328.58;39340 B11328.78;39431 B11328.59;39507 B11328.88;39598 B11328.60;40090 \
    B11328.79;40195 B11328.61;40408 B11328.93;40463 B11328.62;40581 B11328.80;40622 B11328.63;4065\
    5 B11328.127;40692 B11328.123;40755 B11328.81;40831 B11328.65"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03604 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-701933) 33554432, degreeTerms% "03604 1;03605 -\
    1;09351 -1;11473 -1;11530 -1;11885 -1;13727 -1;15073 -1;15131 -1;15636 -1;13825 -1;15124 -1;15\
    202 -1;15680 -1;15201 -1;15679 -1;15800 -1;15876 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03605 B11328.0;09351 B11328.1;11473 B11328.2;13727 B11328.3;15073 B11328.4;13825 B11328.5;1512\
    4 B11328.6;15201 B11328.128;15679 B11328.8;11530 B11328.9;11885 B11328.10;15131 B11328.104;156\
    36 B11328.12;15202 B11328.100;15680 B11328.14;15800 B11328.102;15876 B11328.16"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03604 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-626121) 67108864, degreeTerms% "03604 1;03613 -\
    1;08525 -1;11473 -1;11425 -1;11885 -1;11423 -1;15073 -1;15047 -1;15636 -1;11470 -1;15124 -1;15\
    072 -1;15680 -1;11883 -1;15679 -1;15633 -1;15876 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03613 B11328.0;08525 B11328.17;11423 B11328.18;11470 B11328.19;11883 B11328.20;11425 B113\
      28.21;15047 B11328.22;15072 B11328.23;15633 B11328.24;11473 B11328.2;15073 B11328.4;1512\
      4 B11328.6;15679 B11328.8;11885 B11328.10;15636 B11328.12;15680 B11328.14;15876 B11328.1\
      6"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03604 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-421081) 33554432, degreeTerms% "03604 1;03607 -\
    1;09221 -1;11530 -1;11425 -1;11885 -1;13625 -1;15131 -1;15047 -1;15636 -1;13725 -1;15202 -1;15\
    072 -1;15680 -1;15128 -1;15800 -1;15633 -1;15876 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03607 B11328.0;09221 B11328.25;11425 B11328.21;13625 B11328.26;15047 B11328.22;13725 B113\
      28.27;15072 B11328.23;15128 B11328.129;15633 B11328.24;11530 B11328.9;11885 B11328.10;15\
      131 B11328.104;15636 B11328.12;15202 B11328.100;15680 B11328.14;15800 B11328.102;15876 B\
      11328.16"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03604 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-37867) 8388608, degreeTerms% "03604 1;03610 -1;\
    09219 -1;13727 -1;11423 -1;15073 -1;13625 -1;15131 -1;15047 -1;15636 -1;11527 -1;15201 -1;1188\
    3 -1;15679 -1;15128 -1;15800 -1;15633 -1;15876 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03610 B11328.29;09219 B11328.30;11423 B11328.18;11527 B11328.31;11883 B11328.20;13625 B11328.2\
    6;15047 B11328.22;15128 B11328.129;15633 B11328.24;13727 B11328.3;15073 B11328.4;15201 B11328.\
    128;15679 B11328.8;15131 B11328.104;15636 B11328.12;15800 B11328.102;15876 B11328.16"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03604 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-453687) 67108864, degreeTerms% "03604 1;03609 -\
    1;09347 -1;13825 -1;11470 -1;15124 -1;13725 -1;15202 -1;15072 -1;15680 -1;11527 -1;15201 -1;11\
    883 -1;15679 -1;15128 -1;15800 -1;15633 -1;15876 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03609 B11328.0;09347 B11328.32;11470 B11328.19;11527 B11328.31;11883 B11328.20;13725 B113\
      28.27;15072 B11328.23;15128 B11328.129;15633 B11328.24;13825 B11328.5;15124 B11328.6;152\
      01 B11328.128;15679 B11328.8;15202 B11328.100;15680 B11328.14;15800 B11328.102;15876 B11\
      328.16"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09345 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2292373) 67108864, degreeTerms% "09345 1;09\
    351 -1;17893 -1;19800 -1;19835 -1;21066 -1;23061 -1;27190 -1;27223 -1;31239 -1;23075 -1;27\
    195 -1;27230 -1;31243 -1;30622 -1;36962 -1;36976 -1;38104 -1;34830 -1;35339 -1;35385 -1;36\
    090 -1;38607 -1;39433 -1;39595 -1;40197 -1;38609 -1;39435 -1;39599 -1;40199 -1;40464 -1;40\
    623 -1;40689 -1;40832 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09351 B11328.33;17893 B11328.34;19800 B11328.35;19835 B11328.36;21066 B11328.37;23061 B11328.3\
    8;27190 B11328.39;27223 B11328.116;31239 B11328.41;23075 B11328.42;27195 B11328.43;27230 B1132\
    8.117;31243 B11328.45;30622 B11328.46;36962 B11328.47;36976 B11328.105;38104 B11328.49;34830 B\
    11328.50;35339 B11328.51;35385 B11328.52;36090 B11328.53;38607 B11328.54;39433 B11328.55;3959\
    5 B11328.56;40197 B11328.57;38609 B11328.58;39435 B11328.59;39599 B11328.60;40199 B11328.61;40\
    464 B11328.62;40623 B11328.63;40689 B11328.106;40832 B11328.65"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09345 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-179443) 16777216, degreeTerms% "09345 1;09350 -\
    1;18918 -1;19800 -1;20991 -1;21066 -1;26712 -1;27190 -1;31085 -1;31239 -1;26717 -1;27195 -1;31\
    092 -1;31243 -1;35665 -1;36962 -1;38061 -1;38104 -1;34999 -1;35339 -1;35956 -1;36090 -1;39342 \
    -1;39433 -1;40092 -1;40197 -1;39344 -1;39435 -1;40094 -1;40199 -1;40582 -1;40623 -1;40756 -1;4\
    0832 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09350 B11328.33;18918 B11328.66;19800 B11328.35;20991 B11328.67;21066 B11328.37;26712 B11328.6\
    8;27190 B11328.39;31085 B11328.69;31239 B11328.41;26717 B11328.70;27195 B11328.43;31092 B11328\
    .71;31243 B11328.45;35665 B11328.72;36962 B11328.47;38061 B11328.73;38104 B11328.49;34999 B113\
    28.74;35339 B11328.51;35956 B11328.75;36090 B11328.53;39342 B11328.76;39433 B11328.55;40092 B1\
    1328.77;40197 B11328.57;39344 B11328.78;39435 B11328.59;40094 B11328.79;40199 B11328.61;40582 \
    B11328.80;40623 B11328.63;40756 B11328.81;40832 B11328.65"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09345 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1047657) 33554432, degreeTerms% "09345 1;09\
    349 -1;19342 -1;19835 -1;20991 -1;21066 -1;26877 -1;27223 -1;31085 -1;31239 -1;26890 -1;27\
    230 -1;31092 -1;31243 -1;36888 -1;36976 -1;38061 -1;38104 -1;35208 -1;35385 -1;35956 -1;36\
    090 -1;39504 -1;39595 -1;40092 -1;40197 -1;39508 -1;39599 -1;40094 -1;40199 -1;40652 -1;40\
    689 -1;40756 -1;40832 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09349 B11328.33;19342 B11328.82;19835 B11328.36;20991 B11328.67;21066 B11328.37;26877 B11328.8\
    3;27223 B11328.116;31085 B11328.69;31239 B11328.41;26890 B11328.84;27230 B11328.117;31092 B113\
    28.71;31243 B11328.45;36888 B11328.85;36976 B11328.105;38061 B11328.73;38104 B11328.49;35208 B\
    11328.86;35385 B11328.52;35956 B11328.75;36090 B11328.53;39504 B11328.87;39595 B11328.56;4009\
    2 B11328.77;40197 B11328.57;39508 B11328.88;39599 B11328.60;40094 B11328.79;40199 B11328.61;40\
    652 B11328.107;40689 B11328.106;40756 B11328.81;40832 B11328.65"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09345 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1121703) 67108864, degreeTerms% "09345 1;0\
    9348 -1;22562 -1;23061 -1;26712 -1;27190 -1;26877 -1;27223 -1;31085 -1;31239 -1;28939 -1;3\
    0622 -1;35665 -1;36962 -1;36888 -1;36976 -1;38061 -1;38104 -1;38511 -1;38607 -1;39342 -1;3\
    9433 -1;39504 -1;39595 -1;40092 -1;40197 -1;40409 -1;40464 -1;40582 -1;40623 -1;40652 -1;4\
    0689 -1;40756 -1;40832 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09348 B11328.33;22562 B11328.90;23061 B11328.38;26712 B11328.68;27190 B11328.39;26877 B11328.8\
    3;27223 B11328.116;31085 B11328.69;31239 B11328.41;28939 B11328.91;30622 B11328.46;35665 B1132\
    8.72;36962 B11328.47;36888 B11328.85;36976 B11328.105;38061 B11328.73;38104 B11328.49;38511 B1\
    1328.92;38607 B11328.54;39342 B11328.76;39433 B11328.55;39504 B11328.87;39595 B11328.56;40092 \
    B11328.77;40197 B11328.57;40409 B11328.93;40464 B11328.62;40582 B11328.80;40623 B11328.63;4065\
    2 B11328.107;40689 B11328.106;40756 B11328.81;40832 B11328.65"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09345 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-202089) 16777216, degreeTerms% "09345 1;09\
    347 -1;22577 -1;23075 -1;26717 -1;27195 -1;26890 -1;27230 -1;31092 -1;31243 -1;28939 -1;30\
    622 -1;35665 -1;36962 -1;36888 -1;36976 -1;38061 -1;38104 -1;38531 -1;38609 -1;39344 -1;39\
    435 -1;39508 -1;39599 -1;40094 -1;40199 -1;40409 -1;40464 -1;40582 -1;40623 -1;40652 -1;40\
    689 -1;40756 -1;40832 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09347 B11328.33;22577 B11328.94;23075 B11328.42;26717 B11328.70;27195 B11328.43;26890 B11328.8\
    4;27230 B11328.117;31092 B11328.71;31243 B11328.45;28939 B11328.91;30622 B11328.46;35665 B1132\
    8.72;36962 B11328.47;36888 B11328.85;36976 B11328.105;38061 B11328.73;38104 B11328.49;38531 B1\
    1328.95;38609 B11328.58;39344 B11328.78;39435 B11328.59;39508 B11328.88;39599 B11328.60;40094 \
    B11328.79;40199 B11328.61;40409 B11328.93;40464 B11328.62;40582 B11328.80;40623 B11328.63;4065\
    2 B11328.107;40689 B11328.106;40756 B11328.81;40832 B11328.65"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09345 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1099941) 33554432, degreeTerms% "09345 1;0\
    9346 -1;34746 -1;34830 -1;34999 -1;35339 -1;35208 -1;35385 -1;35956 -1;36090 -1;38511 -1;3\
    8607 -1;39342 -1;39433 -1;39504 -1;39595 -1;40092 -1;40197 -1;38531 -1;38609 -1;39344 -1;3\
    9435 -1;39508 -1;39599 -1;40094 -1;40199 -1;40409 -1;40464 -1;40582 -1;40623 -1;40652 -1;4\
    0689 -1;40756 -1;40832 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09346 B11328.33;34746 B11328.96;34830 B11328.50;34999 B11328.74;35339 B11328.51;35208 B11328.8\
    6;35385 B11328.52;35956 B11328.75;36090 B11328.53;38511 B11328.92;38607 B11328.54;39342 B11328\
    .76;39433 B11328.55;39504 B11328.87;39595 B11328.56;40092 B11328.77;40197 B11328.57;38531 B113\
    28.95;38609 B11328.58;39344 B11328.78;39435 B11328.59;39508 B11328.88;39599 B11328.60;40094 B1\
    1328.79;40199 B11328.61;40409 B11328.93;40464 B11328.62;40582 B11328.80;40623 B11328.63;40652 \
    B11328.107;40689 B11328.106;40756 B11328.81;40832 B11328.65"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03620 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-576111) 67108864, degreeTerms% "03620 1;03622 \
    -1;09357 -1;11479 -1;11536 -1;11891 -1;13767 -2;15099 -2;15143 -2;15649 -2;15213 -1;15685 -1;1\
    5805 -1;15881 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03622 B11328.0;09357 B11328.32;11479 B11328.19;11536 B11328.31;11891 B11328.97;13767 B113\
      28.27;15099 B11328.23;15143 B11328.129;15649 B11328.24;13767 B11328.130;15099 B11328.131\
      \x3b15143 B11328.128;15649 B11328.99;15213 B11328.100;15685 B11328.101;15805 B11328.102;\
      15881 B11328.16"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03620 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-2059289) 67108864, degreeTerms% "03620 1;0\
    3629 -1;08531 -1;11479 -1;11431 -1;11891 -1;11443 -2;15099 -2;15053 -2;15649 -2;11895 -1;1\
    5685 -1;15653 -1;15881 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03629 B11328.0;08531 B11328.17;11431 B11328.18;11479 B11328.19;11891 B11328.97;11443 B113\
      28.21;15053 B11328.22;15099 B11328.23;15649 B11328.24;11443 B11328.2;15053 B11328.4;1509\
      9 B11328.131;15649 B11328.99;11895 B11328.103;15653 B11328.12;15685 B11328.101;15881 B11\
      328.16"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03620 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1158795) 67108864, degreeTerms% "03620 1;0\
    3625 -1;09227 -1;11536 -1;11431 -1;11891 -1;13638 -2;15143 -2;15053 -2;15649 -2;15154 -1;1\
    5805 -1;15653 -1;15881 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03625 B11328.0;09227 B11328.30;11431 B11328.18;11536 B11328.31;11891 B11328.97;13638 B113\
      28.26;15053 B11328.22;15143 B11328.129;15649 B11328.24;13638 B11328.3;15053 B11328.4;151\
      43 B11328.128;15649 B11328.99;15154 B11328.104;15653 B11328.12;15805 B11328.102;15881 B1\
      1328.16"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11392
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11408


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03620 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-122565) 16777216, degreeTerms% "03620 1;03621 -\
    1;09260 -1;13767 -1;11443 -1;15099 -1;13638 -1;15143 -1;15053 -1;15649 -1;11547 -1;15213 -1;11\
    895 -1;15685 -1;15154 -1;15805 -1;15653 -1;15881 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03621 B11328.132;09260 B11328.25;11443 B11328.21;13638 B11328.26;15053 B11328.22;13767 B11328.\
    27;15099 B11328.23;15143 B11328.129;15649 B11328.24;11547 B11328.9;11895 B11328.103;15154 B113\
    28.104;15653 B11328.12;15213 B11328.100;15685 B11328.101;15805 B11328.102;15881 B11328.16"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-122565) 16777216, degreeTerms% "03620 1;03621 -\
    1;09260 -1;13767 -1;11443 -1;15099 -1;13638 -1;15143 -1;15053 -1;15649 -1;11547 -1;15213 -1;11\
    895 -1;15685 -1;15154 -1;15805 -1;15653 -1;15881 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09352 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2698877) 67108864, degreeTerms% "09352 1;09357 \
    -1;17894 -1;19801 -1;19836 -1;21067 -1;23065 -2;27192 -2;27225 -2;31241 -2;30624 -1;36963 -1;3\
    6977 -1;38105 -1;34831 -1;35340 -1;35386 -1;36091 -1;38608 -2;39434 -2;39596 -2;40198 -2;4046\
    5 -1;40624 -1;40690 -1;40833 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09357 B11328.33;17894 B11328.34;19801 B11328.35;19836 B11328.36;21067 B11328.37;23065 B11328.3\
    8;27192 B11328.39;27225 B11328.116;31241 B11328.41;23065 B11328.42;27192 B11328.43;27225 B1132\
    8.117;31241 B11328.45;30624 B11328.46;36963 B11328.47;36977 B11328.105;38105 B11328.49;34831 B\
    11328.50;35340 B11328.51;35386 B11328.52;36091 B11328.53;38608 B11328.54;39434 B11328.55;3959\
    6 B11328.56;40198 B11328.57;38608 B11328.58;39434 B11328.59;39596 B11328.60;40198 B11328.61;40\
    465 B11328.62;40624 B11328.63;40690 B11328.106;40833 B11328.65"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09352 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-3582691) 67108864, degreeTerms% "09352 1;09356 \
    -1;18919 -1;19801 -1;20992 -1;21067 -1;26714 -2;27192 -2;31087 -2;31241 -2;35667 -1;36963 -1;3\
    8062 -1;38105 -1;35000 -1;35340 -1;35957 -1;36091 -1;39343 -2;39434 -2;40093 -2;40198 -2;4058\
    3 -1;40624 -1;40757 -1;40833 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09356 B11328.33;18919 B11328.66;19801 B11328.35;20992 B11328.67;21067 B11328.37;26714 B11328.6\
    8;27192 B11328.39;31087 B11328.69;31241 B11328.41;26714 B11328.70;27192 B11328.43;31087 B11328\
    .71;31241 B11328.45;35667 B11328.72;36963 B11328.47;38062 B11328.73;38105 B11328.49;35000 B113\
    28.74;35340 B11328.51;35957 B11328.75;36091 B11328.53;39343 B11328.76;39434 B11328.55;40093 B1\
    1328.77;40198 B11328.57;39343 B11328.78;39434 B11328.59;40093 B11328.79;40198 B11328.61;40583 \
    B11328.80;40624 B11328.63;40757 B11328.81;40833 B11328.65"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09352 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-3132489) 67108864, degreeTerms% "09352 1;09355 \
    -1;19343 -1;19836 -1;20992 -1;21067 -1;26879 -2;27225 -2;31087 -2;31241 -2;36889 -1;36977 -1;3\
    8062 -1;38105 -1;35209 -1;35386 -1;35957 -1;36091 -1;39505 -2;39596 -2;40093 -2;40198 -2;4065\
    3 -1;40690 -1;40757 -1;40833 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09355 B11328.33;19343 B11328.82;19836 B11328.36;20992 B11328.67;21067 B11328.37;26879 B11328.8\
    3;27225 B11328.116;31087 B11328.69;31241 B11328.41;26879 B11328.84;27225 B11328.117;31087 B113\
    28.71;31241 B11328.45;36889 B11328.85;36977 B11328.105;38062 B11328.73;38105 B11328.49;35209 B\
    11328.86;35386 B11328.52;35957 B11328.75;36091 B11328.53;39505 B11328.87;39596 B11328.56;4009\
    3 B11328.77;40198 B11328.57;39505 B11328.88;39596 B11328.60;40093 B11328.79;40198 B11328.61;40\
    653 B11328.107;40690 B11328.106;40757 B11328.81;40833 B11328.65"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09352 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-256429) 33554432, degreeTerms% "09352 1;09354 -\
    1;22568 -1;23065 -1;26714 -1;27192 -1;26879 -1;27225 -1;31087 -1;31241 -1;28941 -1;30624 -1;35\
    667 -1;36963 -1;36889 -1;36977 -1;38062 -1;38105 -1;38518 -1;38608 -1;39343 -1;39434 -1;39505 \
    -1;39596 -1;40093 -1;40198 -1;40410 -1;40465 -1;40583 -1;40624 -1;40653 -1;40690 -1;40757 -1;4\
    0833 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09354 B11328.115;22568 B11328.90;23065 B11328.38;26714 B11328.68;27192 B11328.39;26879 B11328.\
    83;27225 B11328.116;31087 B11328.69;31241 B11328.41;28941 B11328.91;30624 B11328.46;35667 B113\
    28.72;36963 B11328.47;36889 B11328.85;36977 B11328.105;38062 B11328.73;38105 B11328.49;38518 B\
    11328.92;38608 B11328.54;39343 B11328.76;39434 B11328.55;39505 B11328.87;39596 B11328.56;4009\
    3 B11328.77;40198 B11328.57;40410 B11328.93;40465 B11328.62;40583 B11328.80;40624 B11328.63;40\
    653 B11328.107;40690 B11328.106;40757 B11328.81;40833 B11328.65"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-256429) 33554432, degreeTerms% "09352 1;09354 -\
    1;22568 -1;23065 -1;26714 -1;27192 -1;26879 -1;27225 -1;31087 -1;31241 -1;28941 -1;30624 -1;35\
    667 -1;36963 -1;36889 -1;36977 -1;38062 -1;38105 -1;38518 -1;38608 -1;39343 -1;39434 -1;39505 \
    -1;39596 -1;40093 -1;40198 -1;40410 -1;40465 -1;40583 -1;40624 -1;40653 -1;40690 -1;40757 -1;4\
    0833 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09352 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-3332481) 67108864, degreeTerms% "09352 1;09353 \
    -1;34747 -1;34831 -1;35000 -1;35340 -1;35209 -1;35386 -1;35957 -1;36091 -1;38518 -2;38608 -2;3\
    9343 -2;39434 -2;39505 -2;39596 -2;40093 -2;40198 -2;40410 -1;40465 -1;40583 -1;40624 -1;4065\
    3 -1;40690 -1;40757 -1;40833 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09353 B11328.33;34747 B11328.96;34831 B11328.50;35000 B11328.74;35340 B11328.51;35209 B11328.8\
    6;35386 B11328.52;35957 B11328.75;36091 B11328.53;38518 B11328.92;38608 B11328.54;39343 B11328\
    .76;39434 B11328.55;39505 B11328.87;39596 B11328.56;40093 B11328.77;40198 B11328.57;38518 B113\
    28.95;38608 B11328.58;39343 B11328.78;39434 B11328.59;39505 B11328.88;39596 B11328.60;40093 B1\
    1328.79;40198 B11328.61;40410 B11328.93;40465 B11328.62;40583 B11328.80;40624 B11328.63;40653 \
    B11328.107;40690 B11328.106;40757 B11328.81;40833 B11328.65"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03648 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1100649) 67108864, degreeTerms% "03648 1;03651 \
    -1;09363 -1;11610 -1;11641 -1;11907 -1;14108 -2;15263 -2;15294 -2;15703 -2;15570 -1;15821 -1;1\
    5837 -1;15890 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03651 B11328.133;09363 B11328.134;11610 B11328.135;11641 B11328.136;11907 B11328.137;14108 B11\
    328.138;15263 B11328.139;15294 B11328.140;15703 B11328.141;14108 B11328.142;15263 B11328.143;1\
    5294 B11328.144;15703 B11328.145;15570 B11328.146;15821 B11328.147;15837 B11328.148;15890 B113\
    28.149"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03648 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-371367) 33554432, degreeTerms% "03648 1;03652 -\
    1;09362 -1;11610 -1;11639 -1;11907 -1;14106 -2;15263 -2;15292 -2;15703 -2;15568 -1;15821 -1;15\
    835 -1;15890 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03652 B11328.133;09362 B11328.150;11610 B11328.135;11639 B11328.151;11907 B11328.137;14106 B11\
    328.152;15263 B11328.139;15292 B11328.153;15703 B11328.141;14106 B11328.154;15263 B11328.143;1\
    5292 B11328.155;15703 B11328.145;15568 B11328.156;15821 B11328.147;15835 B11328.157;15890 B113\
    28.149"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03648 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-372767) 33554432, degreeTerms% "03648 1;03650 \
    -1;09459 -1;11641 -1;11639 -1;11907 -1;14304 -2;15294 -2;15292 -2;15703 -2;15696 -1;15837 -1;1\
    5835 -1;15890 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03650 B11328.133;09459 B11328.158;11639 B11328.151;11641 B11328.136;11907 B11328.137;14304 B11\
    328.159;15292 B11328.153;15294 B11328.140;15703 B11328.141;14304 B11328.160;15292 B11328.155;1\
    5294 B11328.144;15703 B11328.145;15696 B11328.161;15835 B11328.157;15837 B11328.148;15890 B113\
    28.149"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03648 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-246519) 33554432, degreeTerms% "03648 1;03649 \
    -1;12202 -1;14108 -1;14106 -1;15263 -1;14304 -1;15294 -1;15292 -1;15703 -1;14392 -1;15570 -1;1\
    5568 -1;15821 -1;15696 -1;15837 -1;15835 -1;15890 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03649 B11328.162;12202 B11328.163;14106 B11328.152;14108 B11328.138;15263 B11328.139;14304 B11\
    328.159;15292 B11328.153;15294 B11328.140;15703 B11328.141;14392 B11328.164;15568 B11328.156;1\
    5570 B11328.146;15821 B11328.147;15696 B11328.161;15835 B11328.157;15837 B11328.148;15890 B113\
    28.149"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-246519) 33554432, degreeTerms% "03648 1;03649 \
    -1;12202 -1;14108 -1;14106 -1;15263 -1;14304 -1;15294 -1;15292 -1;15703 -1;14392 -1;15570 -1;1\
    5568 -1;15821 -1;15696 -1;15837 -1;15835 -1;15890 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09358 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1118283) 67108864, degreeTerms% "09358 1;0\
    9363 -1;17895 -1;19844 -1;19853 -1;21068 -1;23127 -2;27239 -2;27247 -2;31246 -2;30720 -1;3\
    6984 -1;36989 -1;38106 -1;34834 -1;35394 -1;35404 -1;36094 -1;38671 -2;39710 -2;39723 -2;4\
    0276 -2;40512 -1;40769 -1;40779 -1;40870 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09363 B11328.150;17895 B11328.165;19844 B11328.166;19853 B11328.167;21068 B11328.168;23127 B11\
    328.169;27239 B11328.170;27247 B11328.171;31246 B11328.172;23127 B11328.173;27239 B11328.174;2\
    7247 B11328.175;31246 B11328.176;30720 B11328.177;36984 B11328.178;36989 B11328.179;38106 B113\
    28.180;34834 B11328.181;35394 B11328.182;35404 B11328.183;36094 B11328.184;38671 B11328.185;39\
    710 B11328.186;39723 B11328.187;40276 B11328.188;38671 B11328.189;39710 B11328.190;39723 B1132\
    8.191;40276 B11328.192;40512 B11328.193;40769 B11328.194;40779 B11328.195;40870 B11328.196"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09358 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-133723) 16777216, degreeTerms% "09358 1;09362 \
    -1;19355 -1;19844 -1;20995 -1;21068 -1;26905 -2;27239 -2;31095 -2;31246 -2;36909 -1;36984 -1;3\
    8065 -1;38106 -1;35219 -1;35394 -1;35960 -1;36094 -1;39605 -2;39710 -2;40200 -2;40276 -2;4069\
    3 -1;40769 -1;40834 -1;40870 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09362 B11328.150;19355 B11328.197;19844 B11328.166;20995 B11328.198;21068 B11328.168;26905 B11\
    328.199;27239 B11328.170;31095 B11328.200;31246 B11328.172;26905 B11328.201;27239 B11328.174;3\
    1095 B11328.202;31246 B11328.176;36909 B11328.203;36984 B11328.178;38065 B11328.204;38106 B113\
    28.180;35219 B11328.205;35394 B11328.182;35960 B11328.206;36094 B11328.184;39605 B11328.207;39\
    710 B11328.186;40200 B11328.208;40276 B11328.188;39605 B11328.209;39710 B11328.190;40200 B1132\
    8.210;40276 B11328.192;40693 B11328.211;40769 B11328.194;40834 B11328.212;40870 B11328.196"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09358 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-471783) 33554432, degreeTerms% "09358 1;09361 \
    -1;19360 -1;19853 -1;20995 -1;21068 -1;26928 -2;27247 -2;31095 -2;31246 -2;36930 -1;36989 -1;3\
    8065 -1;38106 -1;35225 -1;35404 -1;35960 -1;36094 -1;39618 -2;39723 -2;40200 -2;40276 -2;4070\
    3 -1;40779 -1;40834 -1;40870 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09361 B11328.150;19360 B11328.213;19853 B11328.167;20995 B11328.198;21068 B11328.168;26928 B11\
    328.214;27247 B11328.171;31095 B11328.200;31246 B11328.172;26928 B11328.215;27247 B11328.175;3\
    1095 B11328.202;31246 B11328.176;36930 B11328.216;36989 B11328.179;38065 B11328.204;38106 B113\
    28.180;35225 B11328.217;35404 B11328.183;35960 B11328.206;36094 B11328.184;39618 B11328.218;39\
    723 B11328.187;40200 B11328.208;40276 B11328.188;39618 B11328.219;39723 B11328.191;40200 B1132\
    8.210;40276 B11328.192;40703 B11328.220;40779 B11328.195;40834 B11328.212;40870 B11328.196"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11408
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11424


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09358 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-481335) 33554432, degreeTerms% "09358 1;09360 -\
    1;22620 -1;23127 -1;26905 -1;27239 -1;26928 -1;27247 -1;31095 -1;31246 -1;30375 -1;30720 -1;36\
    909 -1;36984 -1;36930 -1;36989 -1;38065 -1;38106 -1;38610 -1;38671 -1;39605 -1;39710 -1;39618 \
    -1;39723 -1;40200 -1;40276 -1;40466 -1;40512 -1;40693 -1;40769 -1;40703 -1;40779 -1;40834 -1;4\
    0870 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09360 B11328.221;22620 B11328.222;23127 B11328.169;26905 B11328.199;27239 B11328.170;26928 B11\
    328.214;27247 B11328.171;31095 B11328.200;31246 B11328.172;30375 B11328.223;30720 B11328.177;3\
    6909 B11328.203;36984 B11328.178;36930 B11328.216;36989 B11328.179;38065 B11328.204;38106 B113\
    28.180;38610 B11328.224;38671 B11328.185;39605 B11328.207;39710 B11328.186;39618 B11328.218;39\
    723 B11328.187;40200 B11328.208;40276 B11328.188;40466 B11328.225;40512 B11328.193;40693 B1132\
    8.211;40769 B11328.194;40703 B11328.220;40779 B11328.195;40834 B11328.212;40870 B11328.196"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-481335) 33554432, degreeTerms% "09358 1;09360 -\
    1;22620 -1;23127 -1;26905 -1;27239 -1;26928 -1;27247 -1;31095 -1;31246 -1;30375 -1;30720 -1;36\
    909 -1;36984 -1;36930 -1;36989 -1;38065 -1;38106 -1;38610 -1;38671 -1;39605 -1;39710 -1;39618 \
    -1;39723 -1;40200 -1;40276 -1;40466 -1;40512 -1;40693 -1;40769 -1;40703 -1;40779 -1;40834 -1;4\
    0870 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09358 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2604357) 67108864, degreeTerms% "09358 1;09359 \
    -1;34750 -1;34834 -1;35219 -1;35394 -1;35225 -1;35404 -1;35960 -1;36094 -1;38610 -2;38671 -2;3\
    9605 -2;39710 -2;39618 -2;39723 -2;40200 -2;40276 -2;40466 -1;40512 -1;40693 -1;40769 -1;4070\
    3 -1;40779 -1;40834 -1;40870 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09359 B11328.150;34750 B11328.226;34834 B11328.181;35219 B11328.205;35394 B11328.182;35225 B11\
    328.217;35404 B11328.183;35960 B11328.206;36094 B11328.184;38610 B11328.224;38671 B11328.185;3\
    9605 B11328.207;39710 B11328.186;39618 B11328.218;39723 B11328.187;40200 B11328.208;40276 B113\
    28.188;38610 B11328.227;38671 B11328.189;39605 B11328.209;39710 B11328.190;39618 B11328.219;39\
    723 B11328.191;40200 B11328.210;40276 B11328.192;40466 B11328.225;40512 B11328.193;40693 B1132\
    8.211;40769 B11328.194;40703 B11328.220;40779 B11328.195;40834 B11328.212;40870 B11328.196"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03661 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1171737) 67108864, degreeTerms% "03661 1;03664 \
    -1;09368 -1;11616 -2;11911 -1;14114 -2;15270 -4;15708 -2;15575 -1;15827 -2;15895 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03664 B11328.133;09368 B11328.150;11616 B11328.135;11616 B11328.151;11911 B11328.137;14114 B11\
    328.152;15270 B11328.139;15270 B11328.153;15708 B11328.141;14114 B11328.154;15270 B11328.143;1\
    5270 B11328.155;15708 B11328.145;15575 B11328.156;15827 B11328.228;15827 B11328.157;15895 B113\
    28.149"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03661 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-191743) 33554432, degreeTerms% "03661 1;03663 -\
    1;09386 -1;11616 -1;11658 -1;11911 -1;14154 -2;15270 -2;15318 -2;15708 -2;15606 -1;15827 -1;15\
    851 -1;15895 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03663 B11328.229;09386 B11328.134;11616 B11328.135;11658 B11328.136;11911 B11328.137;14154 B11\
    328.138;15270 B11328.139;15318 B11328.140;15708 B11328.141;14154 B11328.142;15270 B11328.143;1\
    5318 B11328.144;15708 B11328.145;15606 B11328.146;15827 B11328.228;15851 B11328.148;15895 B113\
    28.149"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-191743) 33554432, degreeTerms% "03661 1;03663 -\
    1;09386 -1;11616 -1;11658 -1;11911 -1;14154 -2;15270 -2;15318 -2;15708 -2;15606 -1;15827 -1;15\
    851 -1;15895 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03661 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-496669) 67108864, degreeTerms% "03661 1;03662 -\
    1;12208 -1;14114 -1;14154 -2;15270 -2;15318 -1;15708 -1;14397 -1;15575 -1;15606 -2;15827 -2;15\
    851 -1;15895 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03662 B11328.162;12208 B11328.163;14114 B11328.152;14154 B11328.138;15270 B11328.139;14154 B11\
    328.159;15270 B11328.153;15318 B11328.140;15708 B11328.141;14397 B11328.164;15575 B11328.156;1\
    5606 B11328.146;15827 B11328.228;15606 B11328.161;15827 B11328.157;15851 B11328.148;15895 B113\
    28.149"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-496669) 67108864, degreeTerms% "03661 1;03662 -\
    1;12208 -1;14114 -1;14154 -2;15270 -2;15318 -1;15708 -1;14397 -1;15575 -1;15606 -2;15827 -2;15\
    851 -1;15895 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09364 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-914951) 33554432, degreeTerms% "09364 1;09368 -\
    1;17896 -1;19845 -2;21069 -1;23128 -2;27240 -4;31247 -2;30721 -1;36985 -2;38107 -1;34835 -1;35\
    395 -2;36095 -1;38672 -2;39711 -4;40277 -2;40513 -1;40770 -2;40871 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09368 B11328.150;17896 B11328.165;19845 B11328.166;19845 B11328.167;21069 B11328.168;23128 B11\
    328.169;27240 B11328.170;27240 B11328.171;31247 B11328.172;23128 B11328.173;27240 B11328.174;2\
    7240 B11328.175;31247 B11328.176;30721 B11328.177;36985 B11328.230;36985 B11328.179;38107 B113\
    28.180;34835 B11328.181;35395 B11328.182;35395 B11328.183;36095 B11328.184;38672 B11328.185;39\
    711 B11328.186;39711 B11328.187;40277 B11328.188;38672 B11328.189;39711 B11328.190;39711 B1132\
    8.191;40277 B11328.192;40513 B11328.193;40770 B11328.194;40770 B11328.195;40871 B11328.196"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09364 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (58753) 16777216, degreeTerms% "09364 1;0936\
    7 -1;19356 -1;19845 -1;20996 -1;21069 -1;26907 -2;27240 -2;31096 -2;31247 -2;36911 -1;3698\
    5 -1;38066 -1;38107 -1;35220 -1;35395 -1;35961 -1;36095 -1;39606 -2;39711 -2;40201 -2;4027\
    7 -2;40694 -1;40770 -1;40835 -1;40871 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09367 B11328.231;19356 B11328.197;19845 B11328.166;20996 B11328.198;21069 B11328.168;26907 B11\
    328.199;27240 B11328.170;31096 B11328.200;31247 B11328.172;26907 B11328.201;27240 B11328.174;3\
    1096 B11328.202;31247 B11328.176;36911 B11328.203;36985 B11328.230;38066 B11328.204;38107 B113\
    28.180;35220 B11328.205;35395 B11328.182;35961 B11328.206;36095 B11328.184;39606 B11328.207;39\
    711 B11328.186;40201 B11328.208;40277 B11328.188;39606 B11328.209;39711 B11328.190;40201 B1132\
    8.210;40277 B11328.192;40694 B11328.211;40770 B11328.194;40835 B11328.212;40871 B11328.196"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (58753) 16777216, degreeTerms% "09364 1;0936\
    7 -1;19356 -1;19845 -1;20996 -1;21069 -1;26907 -2;27240 -2;31096 -2;31247 -2;36911 -1;3698\
    5 -1;38066 -1;38107 -1;35220 -1;35395 -1;35961 -1;36095 -1;39606 -2;39711 -2;40201 -2;4027\
    7 -2;40694 -1;40770 -1;40835 -1;40871 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09364 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-268065) 67108864, degreeTerms% "09364 1;09366 \
    -1;22621 -1;23128 -1;26907 -2;27240 -2;31096 -1;31247 -1;30376 -1;30721 -1;36911 -2;36985 -2;3\
    8066 -1;38107 -1;38611 -1;38672 -1;39606 -2;39711 -2;40201 -1;40277 -1;40467 -1;40513 -1;4069\
    4 -2;40770 -2;40835 -1;40871 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09366 B11328.221;22621 B11328.222;23128 B11328.169;26907 B11328.199;27240 B11328.170;26907 B11\
    328.214;27240 B11328.171;31096 B11328.200;31247 B11328.172;30376 B11328.223;30721 B11328.177;3\
    6911 B11328.203;36985 B11328.230;36911 B11328.216;36985 B11328.179;38066 B11328.204;38107 B113\
    28.180;38611 B11328.224;38672 B11328.185;39606 B11328.207;39711 B11328.186;39606 B11328.218;39\
    711 B11328.187;40201 B11328.208;40277 B11328.188;40467 B11328.225;40513 B11328.193;40694 B1132\
    8.211;40770 B11328.194;40694 B11328.220;40770 B11328.195;40835 B11328.212;40871 B11328.196"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-268065) 67108864, degreeTerms% "09364 1;09366 \
    -1;22621 -1;23128 -1;26907 -2;27240 -2;31096 -1;31247 -1;30376 -1;30721 -1;36911 -2;36985 -2;3\
    8066 -1;38107 -1;38611 -1;38672 -1;39606 -2;39711 -2;40201 -1;40277 -1;40467 -1;40513 -1;4069\
    4 -2;40770 -2;40835 -1;40871 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09364 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-672523) 16777216, degreeTerms% "09364 1;09365 \
    -1;34751 -1;34835 -1;35220 -2;35395 -2;35961 -1;36095 -1;38611 -2;38672 -2;39606 -4;39711 -4;4\
    0201 -2;40277 -2;40467 -1;40513 -1;40694 -2;40770 -2;40835 -1;40871 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09365 B11328.150;34751 B11328.226;34835 B11328.181;35220 B11328.205;35395 B11328.182;35220 B11\
    328.217;35395 B11328.183;35961 B11328.206;36095 B11328.184;38611 B11328.224;38672 B11328.185;3\
    9606 B11328.207;39711 B11328.186;39606 B11328.218;39711 B11328.187;40201 B11328.208;40277 B113\
    28.188;38611 B11328.227;38672 B11328.189;39606 B11328.209;39711 B11328.190;39606 B11328.219;39\
    711 B11328.191;40201 B11328.210;40277 B11328.192;40467 B11328.225;40513 B11328.193;40694 B1132\
    8.211;40770 B11328.194;40694 B11328.220;40770 B11328.195;40835 B11328.212;40871 B11328.196"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03680 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-2181923) 67108864, degreeTerms% "03680 1;0\
    3685 -1;09375 -1;11623 -1;11648 -1;11917 -1;14063 -1;15270 -1;15299 -1;15715 -1;14121 -1;1\
    5277 -1;15313 -1;15721 -1;15526 -1;15827 -1;15847 -1;15901 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03685 B11328.133;09375 B11328.150;11623 B11328.135;11648 B11328.151;11917 B11328.137;14063 B11\
    328.152;15270 B11328.232;15299 B11328.153;15715 B11328.141;14121 B11328.154;15277 B11328.233;1\
    5313 B11328.155;15721 B11328.145;15526 B11328.156;15827 B11328.147;15847 B11328.234;15901 B113\
    28.149"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03680 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-551001) 33554432, degreeTerms% "03680 1;03684 \
    -1;09393 -1;11623 -1;11677 -1;11917 -1;14133 -1;15270 -1;15342 -1;15715 -1;14161 -1;15277 -1;1\
    5349 -1;15721 -1;15585 -1;15827 -1;15865 -1;15901 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03684 B11328.133;09393 B11328.134;11623 B11328.135;11677 B11328.136;11917 B11328.137;14133 B11\
    328.138;15270 B11328.232;15342 B11328.140;15715 B11328.141;14161 B11328.142;15277 B11328.233;1\
    5349 B11328.144;15721 B11328.145;15585 B11328.146;15827 B11328.147;15865 B11328.148;15901 B113\
    28.149"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11424
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11440


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03680 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-167069) 16777216, degreeTerms% "03680 1;03683 -\
    1;09466 -1;11648 -1;11677 -1;11917 -1;14265 -1;15299 -1;15342 -1;15715 -1;14311 -1;15313 -1;15\
    349 -1;15721 -1;15673 -1;15847 -1;15865 -1;15901 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03683 B11328.133;09466 B11328.158;11648 B11328.151;11677 B11328.136;11917 B11328.137;14265 B11\
    328.159;15299 B11328.153;15342 B11328.140;15715 B11328.141;14311 B11328.160;15313 B11328.155;1\
    5349 B11328.144;15721 B11328.145;15673 B11328.161;15847 B11328.234;15865 B11328.148;15901 B113\
    28.149"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03680 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-581639) 67108864, degreeTerms% "03680 1;03682 -\
    1;12160 -1;14063 -1;14133 -1;15270 -1;14265 -1;15299 -1;15342 -1;15715 -1;14365 -1;15526 -1;15\
    585 -1;15827 -1;15673 -1;15847 -1;15865 -1;15901 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03682 B11328.133;12160 B11328.163;14063 B11328.152;14133 B11328.138;15270 B11328.232;14265 B11\
    328.159;15299 B11328.153;15342 B11328.140;15715 B11328.141;14365 B11328.164;15526 B11328.156;1\
    5585 B11328.146;15827 B11328.147;15673 B11328.161;15847 B11328.234;15865 B11328.148;15901 B113\
    28.149"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03680 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-327497) 33554432, degreeTerms% "03680 1;03681 -\
    1;12215 -1;14121 -1;14161 -1;15277 -1;14311 -1;15313 -1;15349 -1;15721 -1;14365 -1;15526 -1;15\
    585 -1;15827 -1;15673 -1;15847 -1;15865 -1;15901 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03681 B11328.133;12215 B11328.235;14121 B11328.154;14161 B11328.142;15277 B11328.233;14311 B11\
    328.160;15313 B11328.155;15349 B11328.144;15721 B11328.145;14365 B11328.164;15526 B11328.156;1\
    5585 B11328.146;15827 B11328.147;15673 B11328.161;15847 B11328.234;15865 B11328.148;15901 B113\
    28.149"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09369 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1207867) 67108864, degreeTerms% "09369 1;09\
    375 -1;17897 -1;19846 -1;19854 -1;21070 -1;23119 -1;27240 -1;27248 -1;31248 -1;23129 -1;27\
    241 -1;27250 -1;31249 -1;30712 -1;36985 -1;36991 -1;38108 -1;34837 -1;35398 -1;35407 -1;36\
    098 -1;38673 -1;39712 -1;39724 -1;40278 -1;38674 -1;39713 -1;39725 -1;40279 -1;40514 -1;40\
    771 -1;40780 -1;40872 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09375 B11328.150;17897 B11328.165;19846 B11328.166;19854 B11328.167;21070 B11328.168;23119 B11\
    328.169;27240 B11328.236;27248 B11328.171;31248 B11328.172;23129 B11328.173;27241 B11328.237;2\
    7250 B11328.175;31249 B11328.176;30712 B11328.177;36985 B11328.178;36991 B11328.238;38108 B113\
    28.180;34837 B11328.181;35398 B11328.182;35407 B11328.183;36098 B11328.184;38673 B11328.185;39\
    712 B11328.186;39724 B11328.187;40278 B11328.188;38674 B11328.189;39713 B11328.190;39725 B1132\
    8.191;40279 B11328.192;40514 B11328.193;40771 B11328.194;40780 B11328.195;40872 B11328.196"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09369 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1219479) 67108864, degreeTerms% "09369 1;09\
    374 -1;19357 -1;19846 -1;20997 -1;21070 -1;26906 -1;27240 -1;31097 -1;31248 -1;26908 -1;27\
    241 -1;31098 -1;31249 -1;36910 -1;36985 -1;38067 -1;38108 -1;35222 -1;35398 -1;35963 -1;36\
    098 -1;39607 -1;39712 -1;40202 -1;40278 -1;39608 -1;39713 -1;40203 -1;40279 -1;40695 -1;40\
    771 -1;40836 -1;40872 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09374 B11328.150;19357 B11328.197;19846 B11328.166;20997 B11328.198;21070 B11328.168;26906 B11\
    328.199;27240 B11328.236;31097 B11328.200;31248 B11328.172;26908 B11328.201;27241 B11328.237;3\
    1098 B11328.202;31249 B11328.176;36910 B11328.203;36985 B11328.178;38067 B11328.204;38108 B113\
    28.180;35222 B11328.205;35398 B11328.182;35963 B11328.206;36098 B11328.184;39607 B11328.207;39\
    712 B11328.186;40202 B11328.208;40278 B11328.188;39608 B11328.209;39713 B11328.190;40203 B1132\
    8.210;40279 B11328.192;40695 B11328.211;40771 B11328.194;40836 B11328.212;40872 B11328.196"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09369 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-494575) 33554432, degreeTerms% "09369 1;09373 -\
    1;19361 -1;19854 -1;20997 -1;21070 -1;26918 -1;27248 -1;31097 -1;31248 -1;26929 -1;27250 -1;31\
    098 -1;31249 -1;36920 -1;36991 -1;38067 -1;38108 -1;35227 -1;35407 -1;35963 -1;36098 -1;39619 \
    -1;39724 -1;40202 -1;40278 -1;39620 -1;39725 -1;40203 -1;40279 -1;40704 -1;40780 -1;40836 -1;4\
    0872 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09373 B11328.150;19361 B11328.213;19854 B11328.167;20997 B11328.198;21070 B11328.168;26918 B11\
    328.214;27248 B11328.171;31097 B11328.200;31248 B11328.172;26929 B11328.215;27250 B11328.175;3\
    1098 B11328.202;31249 B11328.176;36920 B11328.216;36991 B11328.238;38067 B11328.204;38108 B113\
    28.180;35227 B11328.217;35407 B11328.183;35963 B11328.206;36098 B11328.184;39619 B11328.218;39\
    724 B11328.187;40202 B11328.208;40278 B11328.188;39620 B11328.219;39725 B11328.191;40203 B1132\
    8.210;40279 B11328.192;40704 B11328.220;40780 B11328.195;40836 B11328.212;40872 B11328.196"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09369 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-698465) 33554432, degreeTerms% "09369 1;09372 -\
    1;22613 -1;23119 -1;26906 -1;27240 -1;26918 -1;27248 -1;31097 -1;31248 -1;30368 -1;30712 -1;36\
    910 -1;36985 -1;36920 -1;36991 -1;38067 -1;38108 -1;38612 -1;38673 -1;39607 -1;39712 -1;39619 \
    -1;39724 -1;40202 -1;40278 -1;40468 -1;40514 -1;40695 -1;40771 -1;40704 -1;40780 -1;40836 -1;4\
    0872 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09372 B11328.150;22613 B11328.222;23119 B11328.169;26906 B11328.199;27240 B11328.236;26918 B11\
    328.214;27248 B11328.171;31097 B11328.200;31248 B11328.172;30368 B11328.223;30712 B11328.177;3\
    6910 B11328.203;36985 B11328.178;36920 B11328.216;36991 B11328.238;38067 B11328.204;38108 B113\
    28.180;38612 B11328.224;38673 B11328.185;39607 B11328.207;39712 B11328.186;39619 B11328.218;39\
    724 B11328.187;40202 B11328.208;40278 B11328.188;40468 B11328.225;40514 B11328.193;40695 B1132\
    8.211;40771 B11328.194;40704 B11328.220;40780 B11328.195;40836 B11328.212;40872 B11328.196"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09369 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-744769) 67108864, degreeTerms% "09369 1;09371 -\
    1;22622 -1;23129 -1;26908 -1;27241 -1;26929 -1;27250 -1;31098 -1;31249 -1;30368 -1;30712 -1;36\
    910 -1;36985 -1;36920 -1;36991 -1;38067 -1;38108 -1;38613 -1;38674 -1;39608 -1;39713 -1;39620 \
    -1;39725 -1;40203 -1;40279 -1;40468 -1;40514 -1;40695 -1;40771 -1;40704 -1;40780 -1;40836 -1;4\
    0872 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09371 B11328.150;22622 B11328.239;23129 B11328.173;26908 B11328.201;27241 B11328.237;26929 B11\
    328.215;27250 B11328.175;31098 B11328.202;31249 B11328.176;30368 B11328.223;30712 B11328.177;3\
    6910 B11328.203;36985 B11328.178;36920 B11328.216;36991 B11328.238;38067 B11328.204;38108 B113\
    28.180;38613 B11328.227;38674 B11328.189;39608 B11328.209;39713 B11328.190;39620 B11328.219;39\
    725 B11328.191;40203 B11328.210;40279 B11328.192;40468 B11328.225;40514 B11328.193;40695 B1132\
    8.211;40771 B11328.194;40704 B11328.220;40780 B11328.195;40836 B11328.212;40872 B11328.196"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09369 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-2680013) 67108864, degreeTerms% "09369 1;09\
    370 -1;34753 -1;34837 -1;35222 -1;35398 -1;35227 -1;35407 -1;35963 -1;36098 -1;38612 -1;38\
    673 -1;39607 -1;39712 -1;39619 -1;39724 -1;40202 -1;40278 -1;38613 -1;38674 -1;39608 -1;39\
    713 -1;39620 -1;39725 -1;40203 -1;40279 -1;40468 -1;40514 -1;40695 -1;40771 -1;40704 -1;40\
    780 -1;40836 -1;40872 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09370 B11328.150;34753 B11328.226;34837 B11328.181;35222 B11328.205;35398 B11328.182;35227 B11\
    328.217;35407 B11328.183;35963 B11328.206;36098 B11328.184;38612 B11328.224;38673 B11328.185;3\
    9607 B11328.207;39712 B11328.186;39619 B11328.218;39724 B11328.187;40202 B11328.208;40278 B113\
    28.188;38613 B11328.227;38674 B11328.189;39608 B11328.209;39713 B11328.190;39620 B11328.219;39\
    725 B11328.191;40203 B11328.210;40279 B11328.192;40468 B11328.225;40514 B11328.193;40695 B1132\
    8.211;40771 B11328.194;40704 B11328.220;40780 B11328.195;40836 B11328.212;40872 B11328.196"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09376 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (72553) 67108864, degreeTerms% "09376 1;0938\
    1 -1;17898 -1;19848 -1;19856 -1;21071 -1;23131 -2;27242 -2;27251 -2;31250 -2;30723 -1;3698\
    6 -1;36992 -1;38109 -1;34836 -1;35397 -1;35406 -1;36097 -1;38675 -2;39714 -2;39726 -2;4028\
    0 -2;40515 -1;40772 -1;40781 -1;40873 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09381 B11328.150;17898 B11328.165;19848 B11328.166;19856 B11328.167;21071 B11328.168;23131 B11\
    328.169;27242 B11328.170;27251 B11328.171;31250 B11328.172;23131 B11328.173;27242 B11328.174;2\
    7251 B11328.175;31250 B11328.176;30723 B11328.177;36986 B11328.178;36992 B11328.179;38109 B113\
    28.180;34836 B11328.181;35397 B11328.182;35406 B11328.183;36097 B11328.184;38675 B11328.185;39\
    714 B11328.186;39726 B11328.187;40280 B11328.188;38675 B11328.189;39714 B11328.190;39726 B1132\
    8.191;40280 B11328.192;40515 B11328.193;40772 B11328.194;40781 B11328.195;40873 B11328.196"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09376 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (223641) 33554432, degreeTerms% "09376 1;09380 -\
    1;19358 -1;19848 -1;20998 -1;21071 -1;26909 -2;27242 -2;31099 -2;31250 -2;36912 -1;36986 -1;38\
    068 -1;38109 -1;35221 -1;35397 -1;35962 -1;36097 -1;39609 -2;39714 -2;40204 -2;40280 -2;40696 \
    -1;40772 -1;40837 -1;40873 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09380 B11328.150;19358 B11328.197;19848 B11328.166;20998 B11328.198;21071 B11328.168;26909 B11\
    328.199;27242 B11328.170;31099 B11328.200;31250 B11328.172;26909 B11328.201;27242 B11328.174;3\
    1099 B11328.202;31250 B11328.176;36912 B11328.203;36986 B11328.178;38068 B11328.204;38109 B113\
    28.180;35221 B11328.205;35397 B11328.182;35962 B11328.206;36097 B11328.184;39609 B11328.207;39\
    714 B11328.186;40204 B11328.208;40280 B11328.188;39609 B11328.209;39714 B11328.190;40204 B1132\
    8.210;40280 B11328.192;40696 B11328.211;40772 B11328.194;40837 B11328.212;40873 B11328.196"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09376 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (280221) 67108864, degreeTerms% "09376 1;09379 -\
    1;19362 -1;19856 -1;20998 -1;21071 -1;26930 -2;27251 -2;31099 -2;31250 -2;36931 -1;36992 -1;38\
    068 -1;38109 -1;35226 -1;35406 -1;35962 -1;36097 -1;39621 -2;39726 -2;40204 -2;40280 -2;40705 \
    -1;40781 -1;40837 -1;40873 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09379 B11328.150;19362 B11328.213;19856 B11328.167;20998 B11328.198;21071 B11328.168;26930 B11\
    328.214;27251 B11328.171;31099 B11328.200;31250 B11328.172;26930 B11328.215;27251 B11328.175;3\
    1099 B11328.202;31250 B11328.176;36931 B11328.216;36992 B11328.179;38068 B11328.204;38109 B113\
    28.180;35226 B11328.217;35406 B11328.183;35962 B11328.206;36097 B11328.184;39621 B11328.218;39\
    726 B11328.187;40204 B11328.208;40280 B11328.188;39621 B11328.219;39726 B11328.191;40204 B1132\
    8.210;40280 B11328.192;40705 B11328.220;40781 B11328.195;40837 B11328.212;40873 B11328.196"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09376 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-443905) 67108864, degreeTerms% "09376 1;09\
    378 -1;22623 -1;23131 -1;26909 -1;27242 -1;26930 -1;27251 -1;31099 -1;31250 -1;30377 -1;30\
    723 -1;36912 -1;36986 -1;36931 -1;36992 -1;38068 -1;38109 -1;38614 -1;38675 -1;39609 -1;39\
    714 -1;39621 -1;39726 -1;40204 -1;40280 -1;40469 -1;40515 -1;40696 -1;40772 -1;40705 -1;40\
    781 -1;40837 -1;40873 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09378 B11328.221;22623 B11328.222;23131 B11328.169;26909 B11328.199;27242 B11328.170;26930 B11\
    328.214;27251 B11328.171;31099 B11328.200;31250 B11328.172;30377 B11328.223;30723 B11328.177;3\
    6912 B11328.203;36986 B11328.178;36931 B11328.216;36992 B11328.179;38068 B11328.204;38109 B113\
    28.180;38614 B11328.224;38675 B11328.185;39609 B11328.207;39714 B11328.186;39621 B11328.218;39\
    726 B11328.187;40204 B11328.208;40280 B11328.188;40469 B11328.225;40515 B11328.193;40696 B1132\
    8.211;40772 B11328.194;40705 B11328.220;40781 B11328.195;40837 B11328.212;40873 B11328.196"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-443905) 67108864, degreeTerms% "09376 1;09\
    378 -1;22623 -1;23131 -1;26909 -1;27242 -1;26930 -1;27251 -1;31099 -1;31250 -1;30377 -1;30\
    723 -1;36912 -1;36986 -1;36931 -1;36992 -1;38068 -1;38109 -1;38614 -1;38675 -1;39609 -1;39\
    714 -1;39621 -1;39726 -1;40204 -1;40280 -1;40469 -1;40515 -1;40696 -1;40772 -1;40705 -1;40\
    781 -1;40837 -1;40873 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09376 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-742335) 67108864, degreeTerms% "09376 1;09377 \
    -1;34752 -1;34836 -1;35221 -1;35397 -1;35226 -1;35406 -1;35962 -1;36097 -1;38614 -2;38675 -2;3\
    9609 -2;39714 -2;39621 -2;39726 -2;40204 -2;40280 -2;40469 -1;40515 -1;40696 -1;40772 -1;4070\
    5 -1;40781 -1;40837 -1;40873 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09377 B11328.150;34752 B11328.226;34836 B11328.181;35221 B11328.205;35397 B11328.182;35226 B11\
    328.217;35406 B11328.183;35962 B11328.206;36097 B11328.184;38614 B11328.224;38675 B11328.185;3\
    9609 B11328.207;39714 B11328.186;39621 B11328.218;39726 B11328.187;40204 B11328.208;40280 B113\
    28.188;38614 B11328.227;38675 B11328.189;39609 B11328.209;39714 B11328.190;39621 B11328.219;39\
    726 B11328.191;40204 B11328.210;40280 B11328.192;40469 B11328.225;40515 B11328.193;40696 B1132\
    8.211;40772 B11328.194;40705 B11328.220;40781 B11328.195;40837 B11328.212;40873 B11328.196"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03657 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-58671) 67108864, degreeTerms% "03657 1;03659 -\
    1;09387 -1;11615 -1;11659 -1;11910 -1;14156 -2;15269 -2;15319 -2;15707 -2;15608 -1;15826 -1;15\
    852 -1;15894 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03659 B11328.133;09387 B11328.158;11615 B11328.151;11659 B11328.136;11910 B11328.137;14156 B11\
    328.159;15269 B11328.153;15319 B11328.140;15707 B11328.141;14156 B11328.160;15269 B11328.155;1\
    5319 B11328.144;15707 B11328.145;15608 B11328.161;15826 B11328.157;15852 B11328.148;15894 B113\
    28.149"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11440
end
end

/- ENReplay.Batches.Degree.B0179 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows11456


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03657 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-71757) 16777216, degreeTerms% "03657 1;0366\
    3 -1;09367 -1;11615 -1;11614 -1;11910 -1;14112 -2;15269 -2;15268 -2;15707 -2;15573 -1;1582\
    6 -1;15825 -1;15894 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03663 B11328.133;09367 B11328.150;11614 B11328.135;11615 B11328.151;11910 B11328.137;14112 B11\
    328.152;15268 B11328.139;15269 B11328.153;15707 B11328.141;14112 B11328.154;15268 B11328.143;1\
    5269 B11328.155;15707 B11328.145;15573 B11328.156;15825 B11328.228;15826 B11328.157;15894 B113\
    28.149"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03657 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-68193) 33554432, degreeTerms% "03657 1;0366\
    0 -1;09385 -1;11659 -1;11614 -1;11910 -1;14153 -2;15319 -2;15268 -2;15707 -2;15605 -1;1585\
    2 -1;15825 -1;15894 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03660 B11328.133;09385 B11328.134;11614 B11328.135;11659 B11328.136;11910 B11328.137;14153 B11\
    328.138;15268 B11328.139;15319 B11328.140;15707 B11328.141;14153 B11328.142;15268 B11328.143;1\
    5319 B11328.144;15707 B11328.145;15605 B11328.146;15825 B11328.228;15852 B11328.148;15894 B113\
    28.149"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03657 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-95695) 16777216, degreeTerms% "03657 1;0365\
    8 -1;12207 -1;14156 -1;14112 -1;15269 -1;14153 -1;15319 -1;15268 -1;15707 -1;14396 -1;1560\
    8 -1;15573 -1;15826 -1;15605 -1;15852 -1;15825 -1;15894 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03658 B11328.162;12207 B11328.163;14112 B11328.152;14153 B11328.138;15268 B11328.139;14156 B11\
    328.159;15269 B11328.153;15319 B11328.140;15707 B11328.141;14396 B11328.164;15573 B11328.156;1\
    5605 B11328.146;15825 B11328.228;15608 B11328.161;15826 B11328.157;15852 B11328.148;15894 B113\
    28.149"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-95695) 16777216, degreeTerms% "03657 1;0365\
    8 -1;12207 -1;14156 -1;14112 -1;15269 -1;14153 -1;15319 -1;15268 -1;15707 -1;14396 -1;1560\
    8 -1;15573 -1;15826 -1;15605 -1;15852 -1;15825 -1;15894 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09382 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-330491) 33554432, degreeTerms% "09382 1;09387 -\
    1;17899 -1;19849 -1;19857 -1;21072 -1;23135 -2;27243 -2;27252 -2;31251 -2;30727 -1;36987 -1;36\
    993 -1;38110 -1;34838 -1;35399 -1;35408 -1;36099 -1;38678 -2;39718 -2;39730 -2;40285 -2;40518 \
    -1;40776 -1;40785 -1;40878 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09387 B11328.150;17899 B11328.165;19849 B11328.166;19857 B11328.167;21072 B11328.168;23135 B11\
    328.169;27243 B11328.170;27252 B11328.171;31251 B11328.172;23135 B11328.173;27243 B11328.174;2\
    7252 B11328.175;31251 B11328.176;30727 B11328.177;36987 B11328.230;36993 B11328.179;38110 B113\
    28.180;34838 B11328.181;35399 B11328.182;35408 B11328.183;36099 B11328.184;38678 B11328.185;39\
    718 B11328.186;39730 B11328.187;40285 B11328.188;38678 B11328.189;39718 B11328.190;39730 B1132\
    8.191;40285 B11328.192;40518 B11328.193;40776 B11328.194;40785 B11328.195;40878 B11328.196"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09382 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-52849) 8388608, degreeTerms% "09382 1;0938\
    6 -1;19356 -1;19849 -1;20999 -1;21072 -1;26911 -2;27243 -2;31100 -2;31251 -2;36914 -1;3698\
    7 -1;38069 -1;38110 -1;35220 -1;35399 -1;35964 -1;36099 -1;39613 -2;39718 -2;40209 -2;4028\
    5 -2;40700 -1;40776 -1;40842 -1;40878 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09386 B11328.150;19356 B11328.240;19849 B11328.166;20999 B11328.198;21072 B11328.168;26911 B11\
    328.199;27243 B11328.170;31100 B11328.200;31251 B11328.172;26911 B11328.201;27243 B11328.174;3\
    1100 B11328.202;31251 B11328.176;36914 B11328.203;36987 B11328.230;38069 B11328.204;38110 B113\
    28.180;35220 B11328.241;35399 B11328.182;35964 B11328.206;36099 B11328.184;39613 B11328.207;39\
    718 B11328.186;40209 B11328.208;40285 B11328.188;39613 B11328.209;39718 B11328.190;40209 B1132\
    8.210;40285 B11328.192;40700 B11328.211;40776 B11328.194;40842 B11328.212;40878 B11328.196"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09382 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-246305) 67108864, degreeTerms% "09382 1;09385 -\
    1;19363 -1;19857 -1;20999 -1;21072 -1;26932 -2;27252 -2;31100 -2;31251 -2;36933 -1;36993 -1;38\
    069 -1;38110 -1;35228 -1;35408 -1;35964 -1;36099 -1;39625 -2;39730 -2;40209 -2;40285 -2;40709 \
    -1;40785 -1;40842 -1;40878 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09385 B11328.150;19363 B11328.213;19857 B11328.167;20999 B11328.198;21072 B11328.168;26932 B11\
    328.214;27252 B11328.171;31100 B11328.200;31251 B11328.172;26932 B11328.215;27252 B11328.175;3\
    1100 B11328.202;31251 B11328.176;36933 B11328.216;36993 B11328.179;38069 B11328.204;38110 B113\
    28.180;35228 B11328.217;35408 B11328.183;35964 B11328.206;36099 B11328.184;39625 B11328.218;39\
    730 B11328.187;40209 B11328.208;40285 B11328.188;39625 B11328.219;39730 B11328.191;40209 B1132\
    8.210;40285 B11328.192;40709 B11328.220;40785 B11328.195;40842 B11328.212;40878 B11328.196"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09382 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (10807) 67108864, degreeTerms% "09382 1;0938\
    4 -1;22627 -1;23135 -1;26911 -1;27243 -1;26932 -1;27252 -1;31100 -1;31251 -1;30381 -1;3072\
    7 -1;36914 -1;36987 -1;36933 -1;36993 -1;38069 -1;38110 -1;38617 -1;38678 -1;39613 -1;3971\
    8 -1;39625 -1;39730 -1;40209 -1;40285 -1;40472 -1;40518 -1;40700 -1;40776 -1;40709 -1;4078\
    5 -1;40842 -1;40878 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09384 B11328.221;22627 B11328.222;23135 B11328.169;26911 B11328.199;27243 B11328.170;26932 B11\
    328.214;27252 B11328.171;31100 B11328.200;31251 B11328.172;30381 B11328.223;30727 B11328.177;3\
    6914 B11328.203;36987 B11328.230;36933 B11328.216;36993 B11328.179;38069 B11328.204;38110 B113\
    28.180;38617 B11328.224;38678 B11328.185;39613 B11328.207;39718 B11328.186;39625 B11328.218;39\
    730 B11328.187;40209 B11328.208;40285 B11328.188;40472 B11328.225;40518 B11328.193;40700 B1132\
    8.211;40776 B11328.194;40709 B11328.220;40785 B11328.195;40842 B11328.212;40878 B11328.196"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (10807) 67108864, degreeTerms% "09382 1;0938\
    4 -1;22627 -1;23135 -1;26911 -1;27243 -1;26932 -1;27252 -1;31100 -1;31251 -1;30381 -1;3072\
    7 -1;36914 -1;36987 -1;36933 -1;36993 -1;38069 -1;38110 -1;38617 -1;38678 -1;39613 -1;3971\
    8 -1;39625 -1;39730 -1;40209 -1;40285 -1;40472 -1;40518 -1;40700 -1;40776 -1;40709 -1;4078\
    5 -1;40842 -1;40878 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09382 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-930017) 67108864, degreeTerms% "09382 1;09383 -\
    1;34754 -1;34838 -1;35220 -1;35399 -1;35228 -1;35408 -1;35964 -1;36099 -1;38617 -2;38678 -2;39\
    613 -2;39718 -2;39625 -2;39730 -2;40209 -2;40285 -2;40472 -1;40518 -1;40700 -1;40776 -1;40709 \
    -1;40785 -1;40842 -1;40878 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09383 B11328.150;34754 B11328.226;34838 B11328.181;35220 B11328.241;35399 B11328.182;35228 B11\
    328.217;35408 B11328.183;35964 B11328.206;36099 B11328.184;38617 B11328.224;38678 B11328.185;3\
    9613 B11328.207;39718 B11328.186;39625 B11328.218;39730 B11328.187;40209 B11328.208;40285 B113\
    28.188;38617 B11328.227;38678 B11328.189;39613 B11328.209;39718 B11328.190;39625 B11328.219;39\
    730 B11328.191;40209 B11328.210;40285 B11328.192;40472 B11328.225;40518 B11328.193;40700 B1132\
    8.211;40776 B11328.194;40709 B11328.220;40785 B11328.195;40842 B11328.212;40878 B11328.196"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03675 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1425395) 67108864, degreeTerms% "03675 1;0\
    3679 -1;09394 -1;11622 -1;11679 -1;11916 -1;14135 -1;15269 -1;15344 -1;15714 -1;14163 -1;1\
    5276 -1;15351 -1;15720 -1;15588 -1;15826 -1;15867 -1;15900 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03679 B11328.133;09394 B11328.134;11622 B11328.135;11679 B11328.136;11916 B11328.137;14135 B11\
    328.138;15269 B11328.232;15344 B11328.140;15714 B11328.141;14163 B11328.142;15276 B11328.233;1\
    5351 B11328.144;15720 B11328.145;15588 B11328.146;15826 B11328.147;15867 B11328.148;15900 B113\
    28.149"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03675 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1052987) 67108864, degreeTerms% "03675 1;0\
    3684 -1;09374 -1;11622 -1;11646 -1;11916 -1;14061 -1;15269 -1;15297 -1;15714 -1;14119 -1;1\
    5276 -1;15311 -1;15720 -1;15523 -1;15826 -1;15845 -1;15900 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03684 B11328.133;09374 B11328.150;11622 B11328.135;11646 B11328.151;11916 B11328.137;14061 B11\
    328.152;15269 B11328.232;15297 B11328.242;15714 B11328.141;14119 B11328.154;15276 B11328.233;1\
    5311 B11328.155;15720 B11328.145;15523 B11328.156;15826 B11328.147;15845 B11328.234;15900 B113\
    28.149"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03675 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-401227) 33554432, degreeTerms% "03675 1;03678 \
    -1;09465 -1;11679 -1;11646 -1;11916 -1;14264 -1;15344 -1;15297 -1;15714 -1;14310 -1;15351 -1;1\
    5311 -1;15720 -1;15672 -1;15867 -1;15845 -1;15900 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03678 B11328.133;09465 B11328.158;11646 B11328.151;11679 B11328.136;11916 B11328.137;14264 B11\
    328.159;15297 B11328.242;15344 B11328.140;15714 B11328.141;14310 B11328.160;15311 B11328.155;1\
    5351 B11328.144;15720 B11328.145;15672 B11328.161;15845 B11328.234;15867 B11328.148;15900 B113\
    28.149"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03675 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-27935) 2097152, degreeTerms% "03675 1;0367\
    7 -1;12159 -1;14135 -1;14061 -1;15269 -1;14264 -1;15344 -1;15297 -1;15714 -1;14364 -1;1558\
    8 -1;15523 -1;15826 -1;15672 -1;15867 -1;15845 -1;15900 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03677 B11328.133;12159 B11328.163;14061 B11328.152;14135 B11328.138;15269 B11328.232;14264 B11\
    328.159;15297 B11328.242;15344 B11328.140;15714 B11328.141;14364 B11328.164;15523 B11328.156;1\
    5588 B11328.146;15826 B11328.147;15672 B11328.161;15845 B11328.234;15867 B11328.148;15900 B113\
    28.149"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03675 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-406043) 33554432, degreeTerms% "03675 1;03676 \
    -1;12214 -1;14163 -1;14119 -1;15276 -1;14310 -1;15351 -1;15311 -1;15720 -1;14364 -1;15588 -1;1\
    5523 -1;15826 -1;15672 -1;15867 -1;15845 -1;15900 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03676 B11328.133;12214 B11328.235;14119 B11328.154;14163 B11328.142;15276 B11328.233;14310 B11\
    328.160;15311 B11328.155;15351 B11328.144;15720 B11328.145;14364 B11328.164;15523 B11328.156;1\
    5588 B11328.146;15826 B11328.147;15672 B11328.161;15845 B11328.234;15867 B11328.148;15900 B113\
    28.149"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09388 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-269479) 67108864, degreeTerms% "09388 1;09\
    394 -1;17900 -1;19850 -1;19860 -1;21073 -1;23132 -1;27243 -1;27256 -1;31252 -1;23136 -1;27\
    244 -1;27257 -1;31253 -1;30724 -1;36987 -1;36996 -1;38111 -1;34839 -1;35401 -1;35411 -1;36\
    101 -1;38679 -1;39719 -1;39733 -1;40286 -1;38680 -1;39720 -1;39734 -1;40287 -1;40519 -1;40\
    777 -1;40787 -1;40879 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09394 B11328.150;17900 B11328.165;19850 B11328.166;19860 B11328.167;21073 B11328.168;23132 B11\
    328.169;27243 B11328.236;27256 B11328.171;31252 B11328.172;23136 B11328.173;27244 B11328.237;2\
    7257 B11328.175;31253 B11328.176;30724 B11328.177;36987 B11328.178;36996 B11328.179;38111 B113\
    28.180;34839 B11328.181;35401 B11328.182;35411 B11328.183;36101 B11328.184;38679 B11328.185;39\
    719 B11328.186;39733 B11328.187;40286 B11328.188;38680 B11328.189;39720 B11328.190;39734 B1132\
    8.191;40287 B11328.192;40519 B11328.193;40777 B11328.194;40787 B11328.195;40879 B11328.196"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11456
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11472


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09388 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (458259) 67108864, degreeTerms% "09388 1;0939\
    3 -1;19357 -1;19850 -1;21000 -1;21073 -1;26910 -1;27243 -1;31101 -1;31252 -1;26912 -1;2724\
    4 -1;31103 -1;31253 -1;36913 -1;36987 -1;38071 -1;38111 -1;35222 -1;35401 -1;35966 -1;3610\
    1 -1;39614 -1;39719 -1;40210 -1;40286 -1;39615 -1;39720 -1;40211 -1;40287 -1;40701 -1;4077\
    7 -1;40843 -1;40879 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09393 B11328.150;19357 B11328.240;19850 B11328.166;21000 B11328.198;21073 B11328.168;26910 B11\
    328.199;27243 B11328.236;31101 B11328.200;31252 B11328.172;26912 B11328.201;27244 B11328.237;3\
    1103 B11328.202;31253 B11328.176;36913 B11328.203;36987 B11328.178;38071 B11328.204;38111 B113\
    28.180;35222 B11328.241;35401 B11328.182;35966 B11328.206;36101 B11328.184;39614 B11328.207;39\
    719 B11328.186;40210 B11328.208;40286 B11328.188;39615 B11328.209;39720 B11328.190;40211 B1132\
    8.210;40287 B11328.192;40701 B11328.211;40777 B11328.194;40843 B11328.212;40879 B11328.196"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09388 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-28519) 33554432, degreeTerms% "09388 1;0939\
    2 -1;19366 -1;19860 -1;21000 -1;21073 -1;26935 -1;27256 -1;31101 -1;31252 -1;26937 -1;2725\
    7 -1;31103 -1;31253 -1;36935 -1;36996 -1;38071 -1;38111 -1;35231 -1;35411 -1;35966 -1;3610\
    1 -1;39628 -1;39733 -1;40210 -1;40286 -1;39629 -1;39734 -1;40211 -1;40287 -1;40711 -1;4078\
    7 -1;40843 -1;40879 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09392 B11328.150;19366 B11328.213;19860 B11328.167;21000 B11328.198;21073 B11328.168;26935 B11\
    328.214;27256 B11328.171;31101 B11328.200;31252 B11328.172;26937 B11328.215;27257 B11328.175;3\
    1103 B11328.202;31253 B11328.176;36935 B11328.216;36996 B11328.179;38071 B11328.204;38111 B113\
    28.180;35231 B11328.217;35411 B11328.183;35966 B11328.206;36101 B11328.184;39628 B11328.218;39\
    733 B11328.187;40210 B11328.208;40286 B11328.188;39629 B11328.219;39734 B11328.191;40211 B1132\
    8.210;40287 B11328.192;40711 B11328.220;40787 B11328.195;40843 B11328.212;40879 B11328.196"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09388 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-201871) 67108864, degreeTerms% "09388 1;09391 -\
    1;22624 -1;23132 -1;26910 -1;27243 -1;26935 -1;27256 -1;31101 -1;31252 -1;30378 -1;30724 -1;36\
    913 -1;36987 -1;36935 -1;36996 -1;38071 -1;38111 -1;38618 -1;38679 -1;39614 -1;39719 -1;39628 \
    -1;39733 -1;40210 -1;40286 -1;40473 -1;40519 -1;40701 -1;40777 -1;40711 -1;40787 -1;40843 -1;4\
    0879 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09391 B11328.150;22624 B11328.222;23132 B11328.169;26910 B11328.199;27243 B11328.236;26935 B11\
    328.214;27256 B11328.171;31101 B11328.200;31252 B11328.172;30378 B11328.223;30724 B11328.177;3\
    6913 B11328.203;36987 B11328.178;36935 B11328.216;36996 B11328.179;38071 B11328.204;38111 B113\
    28.180;38618 B11328.224;38679 B11328.185;39614 B11328.207;39719 B11328.186;39628 B11328.218;39\
    733 B11328.187;40210 B11328.208;40286 B11328.188;40473 B11328.225;40519 B11328.193;40701 B1132\
    8.211;40777 B11328.194;40711 B11328.220;40787 B11328.195;40843 B11328.212;40879 B11328.196"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09388 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (236433) 33554432, degreeTerms% "09388 1;0939\
    0 -1;22628 -1;23136 -1;26912 -1;27244 -1;26937 -1;27257 -1;31103 -1;31253 -1;30378 -1;3072\
    4 -1;36913 -1;36987 -1;36935 -1;36996 -1;38071 -1;38111 -1;38619 -1;38680 -1;39615 -1;3972\
    0 -1;39629 -1;39734 -1;40211 -1;40287 -1;40473 -1;40519 -1;40701 -1;40777 -1;40711 -1;4078\
    7 -1;40843 -1;40879 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09390 B11328.150;22628 B11328.239;23136 B11328.173;26912 B11328.201;27244 B11328.237;26937 B11\
    328.215;27257 B11328.175;31103 B11328.202;31253 B11328.176;30378 B11328.223;30724 B11328.177;3\
    6913 B11328.203;36987 B11328.178;36935 B11328.216;36996 B11328.179;38071 B11328.204;38111 B113\
    28.180;38619 B11328.227;38680 B11328.189;39615 B11328.209;39720 B11328.190;39629 B11328.219;39\
    734 B11328.191;40211 B11328.210;40287 B11328.192;40473 B11328.225;40519 B11328.193;40701 B1132\
    8.211;40777 B11328.194;40711 B11328.220;40787 B11328.195;40843 B11328.212;40879 B11328.196"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09388 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (719) 67108864, degreeTerms% "09388 1;09389 -1;34\
    755 -1;34839 -1;35222 -1;35401 -1;35231 -1;35411 -1;35966 -1;36101 -1;38618 -1;38679 -1;39614 \
    -1;39719 -1;39628 -1;39733 -1;40210 -1;40286 -1;38619 -1;38680 -1;39615 -1;39720 -1;39629 -1;3\
    9734 -1;40211 -1;40287 -1;40473 -1;40519 -1;40701 -1;40777 -1;40711 -1;40787 -1;40843 -1;4087\
    9 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09389 B11328.150;34755 B11328.226;34839 B11328.181;35222 B11328.241;35401 B11328.182;35231 B11\
    328.217;35411 B11328.183;35966 B11328.206;36101 B11328.184;38618 B11328.224;38679 B11328.185;3\
    9614 B11328.207;39719 B11328.186;39628 B11328.218;39733 B11328.187;40210 B11328.208;40286 B113\
    28.188;38619 B11328.227;38680 B11328.189;39615 B11328.209;39720 B11328.190;39629 B11328.219;39\
    734 B11328.191;40211 B11328.210;40287 B11328.192;40473 B11328.225;40519 B11328.193;40701 B1132\
    8.211;40777 B11328.194;40711 B11328.220;40787 B11328.195;40843 B11328.212;40879 B11328.196"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03696 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-3362275) 67108864, degreeTerms% "03696 1;03700 \
    -1;09401 -1;11635 -1;11666 -1;11922 -1;14142 -1;15281 -1;15323 -1;15727 -1;14170 -1;15287 -1;1\
    5337 -1;15732 -1;15595 -1;15831 -1;15860 -1;15910 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03700 B11328.133;09401 B11328.134;11635 B11328.135;11666 B11328.136;11922 B11328.137;14142 B11\
    328.138;15281 B11328.139;15323 B11328.243;15727 B11328.141;14170 B11328.142;15287 B11328.143;1\
    5337 B11328.144;15732 B11328.145;15595 B11328.146;15831 B11328.147;15860 B11328.244;15910 B113\
    28.149"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03696 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-4116219) 67108864, degreeTerms% "03696 1;03701 \
    -1;09400 -1;11635 -1;11664 -1;11922 -1;14140 -1;15281 -1;15322 -1;15727 -1;14168 -1;15287 -1;1\
    5335 -1;15732 -1;15592 -1;15831 -1;15859 -1;15910 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03701 B11328.133;09400 B11328.150;11635 B11328.135;11664 B11328.151;11922 B11328.137;14140 B11\
    328.152;15281 B11328.139;15322 B11328.245;15727 B11328.141;14168 B11328.154;15287 B11328.143;1\
    5335 B11328.155;15732 B11328.145;15592 B11328.156;15831 B11328.147;15859 B11328.246;15910 B113\
    28.149"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03696 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-171689) 16777216, degreeTerms% "03696 1;03699 -\
    1;09423 -1;11666 -1;11664 -1;11922 -1;14092 -1;15323 -1;15322 -1;15727 -1;14199 -1;15337 -1;15\
    335 -1;15732 -1;15561 -1;15860 -1;15859 -1;15910 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03699 B11328.133;09423 B11328.158;11664 B11328.151;11666 B11328.136;11922 B11328.137;14092 B11\
    328.159;15322 B11328.245;15323 B11328.243;15727 B11328.141;14199 B11328.160;15335 B11328.155;1\
    5337 B11328.144;15732 B11328.145;15561 B11328.161;15859 B11328.246;15860 B11328.244;15910 B113\
    28.149"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03696 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-765079) 67108864, degreeTerms% "03696 1;03698 -\
    1;12171 -1;14142 -1;14140 -1;15281 -1;14092 -1;15323 -1;15322 -1;15727 -1;14370 -1;15595 -1;15\
    592 -1;15831 -1;15561 -1;15860 -1;15859 -1;15910 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03698 B11328.133;12171 B11328.247;14140 B11328.152;14142 B11328.138;15281 B11328.139;14092 B11\
    328.159;15322 B11328.245;15323 B11328.243;15727 B11328.141;14370 B11328.248;15592 B11328.156;1\
    5595 B11328.146;15831 B11328.147;15561 B11328.161;15859 B11328.246;15860 B11328.244;15910 B113\
    28.149"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03696 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-29309) 2097152, degreeTerms% "03696 1;03697 -1;\
    12221 -1;14170 -1;14168 -1;15287 -1;14199 -1;15337 -1;15335 -1;15732 -1;14370 -1;15595 -1;1559\
    2 -1;15831 -1;15561 -1;15860 -1;15859 -1;15910 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03697 B11328.133;12221 B11328.235;14168 B11328.154;14170 B11328.142;15287 B11328.143;14199 B11\
    328.160;15335 B11328.155;15337 B11328.144;15732 B11328.145;14370 B11328.248;15592 B11328.156;1\
    5595 B11328.146;15831 B11328.147;15561 B11328.161;15859 B11328.246;15860 B11328.244;15910 B113\
    28.149"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09395 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-26743) 4194304, degreeTerms% "09395 1;0940\
    1 -1;17901 -1;19852 -1;19858 -1;21074 -1;23133 -1;27245 -1;27253 -1;31254 -1;23137 -1;2724\
    6 -1;27255 -1;31255 -1;30725 -1;36988 -1;36995 -1;38113 -1;34840 -1;35402 -1;35410 -1;3610\
    3 -1;38681 -1;39721 -1;39731 -1;40288 -1;38682 -1;39722 -1;39732 -1;40289 -1;40520 -1;4077\
    8 -1;40786 -1;40880 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09401 B11328.150;17901 B11328.165;19852 B11328.166;19858 B11328.167;21074 B11328.168;23133 B11\
    328.169;27245 B11328.170;27253 B11328.171;31254 B11328.172;23137 B11328.173;27246 B11328.174;2\
    7255 B11328.175;31255 B11328.176;30725 B11328.177;36988 B11328.178;36995 B11328.179;38113 B113\
    28.180;34840 B11328.181;35402 B11328.182;35410 B11328.183;36103 B11328.184;38681 B11328.185;39\
    721 B11328.186;39731 B11328.187;40288 B11328.188;38682 B11328.189;39722 B11328.190;39732 B1132\
    8.191;40289 B11328.192;40520 B11328.193;40778 B11328.194;40786 B11328.195;40880 B11328.196"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09395 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1103811) 67108864, degreeTerms% "09395 1;0\
    9400 -1;19359 -1;19852 -1;21002 -1;21074 -1;26914 -1;27245 -1;31104 -1;31254 -1;26916 -1;2\
    7246 -1;31106 -1;31255 -1;36916 -1;36988 -1;38073 -1;38113 -1;35223 -1;35402 -1;35968 -1;3\
    6103 -1;39616 -1;39721 -1;40212 -1;40288 -1;39617 -1;39722 -1;40213 -1;40289 -1;40702 -1;4\
    0778 -1;40844 -1;40880 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09400 B11328.150;19359 B11328.197;19852 B11328.166;21002 B11328.198;21074 B11328.168;26914 B11\
    328.199;27245 B11328.170;31104 B11328.200;31254 B11328.172;26916 B11328.201;27246 B11328.174;3\
    1106 B11328.202;31255 B11328.176;36916 B11328.203;36988 B11328.178;38073 B11328.204;38113 B113\
    28.180;35223 B11328.205;35402 B11328.182;35968 B11328.206;36103 B11328.184;39616 B11328.207;39\
    721 B11328.186;40212 B11328.208;40288 B11328.188;39617 B11328.209;39722 B11328.190;40213 B1132\
    8.210;40289 B11328.192;40702 B11328.211;40778 B11328.194;40844 B11328.212;40880 B11328.196"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09395 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-596473) 67108864, degreeTerms% "09395 1;09\
    399 -1;19364 -1;19858 -1;21002 -1;21074 -1;26931 -1;27253 -1;31104 -1;31254 -1;26933 -1;27\
    255 -1;31106 -1;31255 -1;36932 -1;36995 -1;38073 -1;38113 -1;35230 -1;35410 -1;35968 -1;36\
    103 -1;39626 -1;39731 -1;40212 -1;40288 -1;39627 -1;39732 -1;40213 -1;40289 -1;40710 -1;40\
    786 -1;40844 -1;40880 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09399 B11328.150;19364 B11328.213;19858 B11328.167;21002 B11328.198;21074 B11328.168;26931 B11\
    328.214;27253 B11328.171;31104 B11328.200;31254 B11328.172;26933 B11328.215;27255 B11328.175;3\
    1106 B11328.202;31255 B11328.176;36932 B11328.216;36995 B11328.179;38073 B11328.204;38113 B113\
    28.180;35230 B11328.217;35410 B11328.183;35968 B11328.206;36103 B11328.184;39626 B11328.218;39\
    731 B11328.187;40212 B11328.208;40288 B11328.188;39627 B11328.219;39732 B11328.191;40213 B1132\
    8.210;40289 B11328.192;40710 B11328.220;40786 B11328.195;40844 B11328.212;40880 B11328.196"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09395 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-301715) 33554432, degreeTerms% "09395 1;09\
    398 -1;22625 -1;23133 -1;26914 -1;27245 -1;26931 -1;27253 -1;31104 -1;31254 -1;30379 -1;30\
    725 -1;36916 -1;36988 -1;36932 -1;36995 -1;38073 -1;38113 -1;38620 -1;38681 -1;39616 -1;39\
    721 -1;39626 -1;39731 -1;40212 -1;40288 -1;40474 -1;40520 -1;40702 -1;40778 -1;40710 -1;40\
    786 -1;40844 -1;40880 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09398 B11328.150;22625 B11328.222;23133 B11328.169;26914 B11328.199;27245 B11328.170;26931 B11\
    328.214;27253 B11328.171;31104 B11328.200;31254 B11328.172;30379 B11328.223;30725 B11328.177;3\
    6916 B11328.203;36988 B11328.178;36932 B11328.216;36995 B11328.179;38073 B11328.204;38113 B113\
    28.180;38620 B11328.224;38681 B11328.185;39616 B11328.207;39721 B11328.186;39626 B11328.218;39\
    731 B11328.187;40212 B11328.208;40288 B11328.188;40474 B11328.225;40520 B11328.193;40702 B1132\
    8.211;40778 B11328.194;40710 B11328.220;40786 B11328.195;40844 B11328.212;40880 B11328.196"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09395 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-331421) 33554432, degreeTerms% "09395 1;09\
    397 -1;22629 -1;23137 -1;26916 -1;27246 -1;26933 -1;27255 -1;31106 -1;31255 -1;30379 -1;30\
    725 -1;36916 -1;36988 -1;36932 -1;36995 -1;38073 -1;38113 -1;38621 -1;38682 -1;39617 -1;39\
    722 -1;39627 -1;39732 -1;40213 -1;40289 -1;40474 -1;40520 -1;40702 -1;40778 -1;40710 -1;40\
    786 -1;40844 -1;40880 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09397 B11328.150;22629 B11328.239;23137 B11328.173;26916 B11328.201;27246 B11328.174;26933 B11\
    328.215;27255 B11328.175;31106 B11328.202;31255 B11328.176;30379 B11328.223;30725 B11328.177;3\
    6916 B11328.203;36988 B11328.178;36932 B11328.216;36995 B11328.179;38073 B11328.204;38113 B113\
    28.180;38621 B11328.227;38682 B11328.189;39617 B11328.209;39722 B11328.190;39627 B11328.219;39\
    732 B11328.191;40213 B11328.210;40289 B11328.192;40474 B11328.225;40520 B11328.193;40702 B1132\
    8.211;40778 B11328.194;40710 B11328.220;40786 B11328.195;40844 B11328.212;40880 B11328.196"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09395 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (2595) 8388608, degreeTerms% "09395 1;09396 \
    -1;34756 -1;34840 -1;35223 -1;35402 -1;35230 -1;35410 -1;35968 -1;36103 -1;38620 -1;38681 \
    -1;39616 -1;39721 -1;39626 -1;39731 -1;40212 -1;40288 -1;38621 -1;38682 -1;39617 -1;39722 \
    -1;39627 -1;39732 -1;40213 -1;40289 -1;40474 -1;40520 -1;40702 -1;40778 -1;40710 -1;40786 \
    -1;40844 -1;40880 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09396 B11328.150;34756 B11328.226;34840 B11328.181;35223 B11328.205;35402 B11328.182;35230 B11\
    328.217;35410 B11328.183;35968 B11328.206;36103 B11328.184;38620 B11328.224;38681 B11328.185;3\
    9616 B11328.207;39721 B11328.186;39626 B11328.218;39731 B11328.187;40212 B11328.208;40288 B113\
    28.188;38621 B11328.227;38682 B11328.189;39617 B11328.209;39722 B11328.190;39627 B11328.219;39\
    732 B11328.191;40213 B11328.210;40289 B11328.192;40474 B11328.225;40520 B11328.193;40702 B1132\
    8.211;40778 B11328.194;40710 B11328.220;40786 B11328.195;40844 B11328.212;40880 B11328.196"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11472
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11488


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03713 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1506875) 67108864, degreeTerms% "03713 1;03717 \
    -1;09407 -1;11686 -2;11927 -1;14056 -1;15294 -2;15743 -1;14176 -1;15365 -2;15783 -1;15514 -1;1\
    5837 -2;15915 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03717 B11328.133;09407 B11328.150;11686 B11328.135;11686 B11328.151;11927 B11328.137;14056 B11\
    328.152;15294 B11328.232;15294 B11328.242;15743 B11328.141;14176 B11328.154;15365 B11328.233;1\
    5365 B11328.249;15783 B11328.145;15514 B11328.156;15837 B11328.147;15837 B11328.234;15915 B113\
    28.149"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03713 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-78255) 8388608, degreeTerms% "03713 1;03716 -1;\
    09473 -1;11686 -1;11754 -1;11927 -1;14245 -1;15294 -1;15404 -1;15743 -1;14318 -1;15365 -1;1541\
    6 -1;15783 -1;15635 -1;15837 -1;15877 -1;15915 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03716 B11328.229;09473 B11328.134;11686 B11328.135;11754 B11328.136;11927 B11328.137;14245 B11\
    328.138;15294 B11328.232;15404 B11328.250;15743 B11328.141;14318 B11328.142;15365 B11328.233;1\
    5416 B11328.144;15783 B11328.145;15635 B11328.146;15837 B11328.147;15877 B11328.251;15915 B113\
    28.149"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-78255) 8388608, degreeTerms% "03713 1;03716 -1;\
    09473 -1;11686 -1;11754 -1;11927 -1;14245 -1;15294 -1;15404 -1;15743 -1;14318 -1;15365 -1;1541\
    6 -1;15783 -1;15635 -1;15837 -1;15877 -1;15915 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03713 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-209937) 16777216, degreeTerms% "03713 1;03715 -\
    1;12141 -1;14056 -1;14245 -2;15294 -2;15404 -1;15743 -1;14330 -1;15514 -1;15635 -2;15837 -2;15\
    877 -1;15915 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03715 B11328.133;12141 B11328.163;14056 B11328.152;14245 B11328.138;15294 B11328.232;14245 B11\
    328.159;15294 B11328.242;15404 B11328.250;15743 B11328.141;14330 B11328.164;15514 B11328.156;1\
    5635 B11328.146;15837 B11328.147;15635 B11328.161;15837 B11328.234;15877 B11328.251;15915 B113\
    28.149"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03713 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-824493) 67108864, degreeTerms% "03713 1;03714 -\
    1;12227 -1;14176 -1;14318 -2;15365 -2;15416 -1;15783 -1;14330 -1;15514 -1;15635 -2;15837 -2;15\
    877 -1;15915 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03714 B11328.133;12227 B11328.235;14176 B11328.154;14318 B11328.142;15365 B11328.233;14318 B11\
    328.160;15365 B11328.249;15416 B11328.144;15783 B11328.145;14330 B11328.164;15514 B11328.156;1\
    5635 B11328.146;15837 B11328.147;15635 B11328.161;15837 B11328.234;15877 B11328.251;15915 B113\
    28.149"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09402 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1506681) 33554432, degreeTerms% "09402 1;09407 \
    -1;17902 -1;19861 -2;21075 -1;23118 -1;27247 -2;31257 -1;23138 -1;27259 -2;31266 -1;30710 -1;3\
    6989 -2;38114 -1;34848 -1;35428 -2;36118 -1;38683 -1;39735 -2;40290 -1;38691 -1;39746 -2;4029\
    9 -1;40521 -1;40788 -2;40881 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09407 B11328.150;17902 B11328.165;19861 B11328.166;19861 B11328.167;21075 B11328.168;23118 B11\
    328.169;27247 B11328.236;27247 B11328.252;31257 B11328.172;23138 B11328.173;27259 B11328.237;2\
    7259 B11328.253;31266 B11328.176;30710 B11328.177;36989 B11328.178;36989 B11328.238;38114 B113\
    28.180;34848 B11328.181;35428 B11328.182;35428 B11328.183;36118 B11328.184;38683 B11328.185;39\
    735 B11328.186;39735 B11328.187;40290 B11328.188;38691 B11328.189;39746 B11328.190;39746 B1132\
    8.191;40299 B11328.192;40521 B11328.193;40788 B11328.194;40788 B11328.195;40881 B11328.196"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09402 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-356029) 33554432, degreeTerms% "09402 1;09406 -\
    1;19367 -1;19861 -1;21004 -1;21075 -1;26917 -1;27247 -1;31108 -1;31257 -1;26938 -1;27259 -1;31\
    116 -1;31266 -1;36918 -1;36989 -1;38075 -1;38114 -1;35239 -1;35428 -1;35976 -1;36118 -1;39630 \
    -1;39735 -1;40214 -1;40290 -1;39641 -1;39746 -1;40223 -1;40299 -1;40712 -1;40788 -1;40845 -1;4\
    0881 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09406 B11328.231;19367 B11328.197;19861 B11328.166;21004 B11328.198;21075 B11328.168;26917 B11\
    328.199;27247 B11328.236;31108 B11328.200;31257 B11328.172;26938 B11328.201;27259 B11328.237;3\
    1116 B11328.202;31266 B11328.176;36918 B11328.203;36989 B11328.178;38075 B11328.204;38114 B113\
    28.180;35239 B11328.205;35428 B11328.182;35976 B11328.206;36118 B11328.184;39630 B11328.207;39\
    735 B11328.186;40214 B11328.208;40290 B11328.188;39641 B11328.209;39746 B11328.190;40223 B1132\
    8.210;40299 B11328.192;40712 B11328.211;40788 B11328.194;40845 B11328.212;40881 B11328.196"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-356029) 33554432, degreeTerms% "09402 1;09406 -\
    1;19367 -1;19861 -1;21004 -1;21075 -1;26917 -1;27247 -1;31108 -1;31257 -1;26938 -1;27259 -1;31\
    116 -1;31266 -1;36918 -1;36989 -1;38075 -1;38114 -1;35239 -1;35428 -1;35976 -1;36118 -1;39630 \
    -1;39735 -1;40214 -1;40290 -1;39641 -1;39746 -1;40223 -1;40299 -1;40712 -1;40788 -1;40845 -1;4\
    0881 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09402 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-298803) 16777216, degreeTerms% "09402 1;09405 -\
    1;22612 -1;23118 -1;26917 -2;27247 -2;31108 -1;31257 -1;30366 -1;30710 -1;36918 -2;36989 -2;38\
    075 -1;38114 -1;38622 -1;38683 -1;39630 -2;39735 -2;40214 -1;40290 -1;40475 -1;40521 -1;40712 \
    -2;40788 -2;40845 -1;40881 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09405 B11328.150;22612 B11328.222;23118 B11328.169;26917 B11328.199;27247 B11328.236;26917 B11\
    328.214;27247 B11328.252;31108 B11328.200;31257 B11328.172;30366 B11328.223;30710 B11328.177;3\
    6918 B11328.203;36989 B11328.178;36918 B11328.216;36989 B11328.238;38075 B11328.204;38114 B113\
    28.180;38622 B11328.224;38683 B11328.185;39630 B11328.207;39735 B11328.186;39630 B11328.218;39\
    735 B11328.187;40214 B11328.208;40290 B11328.188;40475 B11328.225;40521 B11328.193;40712 B1132\
    8.211;40788 B11328.194;40712 B11328.220;40788 B11328.195;40845 B11328.212;40881 B11328.196"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09402 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1826067) 67108864, degreeTerms% "09402 1;09404 \
    -1;22630 -1;23138 -1;26938 -2;27259 -2;31116 -1;31266 -1;30366 -1;30710 -1;36918 -2;36989 -2;3\
    8075 -1;38114 -1;38630 -1;38691 -1;39641 -2;39746 -2;40223 -1;40299 -1;40475 -1;40521 -1;4071\
    2 -2;40788 -2;40845 -1;40881 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09404 B11328.150;22630 B11328.239;23138 B11328.173;26938 B11328.201;27259 B11328.237;26938 B11\
    328.215;27259 B11328.253;31116 B11328.202;31266 B11328.176;30366 B11328.223;30710 B11328.177;3\
    6918 B11328.203;36989 B11328.178;36918 B11328.216;36989 B11328.238;38075 B11328.204;38114 B113\
    28.180;38630 B11328.227;38691 B11328.189;39641 B11328.209;39746 B11328.190;39641 B11328.219;39\
    746 B11328.191;40223 B11328.210;40299 B11328.192;40475 B11328.225;40521 B11328.193;40712 B1132\
    8.211;40788 B11328.194;40712 B11328.220;40788 B11328.195;40845 B11328.212;40881 B11328.196"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09402 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1018207) 33554432, degreeTerms% "09402 1;0\
    9403 -1;34763 -1;34848 -1;35239 -2;35428 -2;35976 -1;36118 -1;38622 -1;38683 -1;39630 -2;3\
    9735 -2;40214 -1;40290 -1;38630 -1;38691 -1;39641 -2;39746 -2;40223 -1;40299 -1;40475 -1;4\
    0521 -1;40712 -2;40788 -2;40845 -1;40881 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09403 B11328.150;34763 B11328.226;34848 B11328.181;35239 B11328.205;35428 B11328.182;35239 B11\
    328.217;35428 B11328.183;35976 B11328.206;36118 B11328.184;38622 B11328.224;38683 B11328.185;3\
    9630 B11328.207;39735 B11328.186;39630 B11328.218;39735 B11328.187;40214 B11328.208;40290 B113\
    28.188;38630 B11328.227;38691 B11328.189;39641 B11328.209;39746 B11328.190;39641 B11328.219;39\
    746 B11328.191;40223 B11328.210;40299 B11328.192;40475 B11328.225;40521 B11328.193;40712 B1132\
    8.211;40788 B11328.194;40712 B11328.220;40788 B11328.195;40845 B11328.212;40881 B11328.196"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03726 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-149035) 8388608, degreeTerms% "03726 1;03729 -\
    1;09412 -1;11692 -2;11932 -1;14069 -2;15306 -4;15754 -2;15519 -1;15842 -2;15919 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03729 B11328.133;09412 B11328.150;11692 B11328.135;11692 B11328.151;11932 B11328.137;14069 B11\
    328.152;15306 B11328.232;15306 B11328.242;15754 B11328.141;14069 B11328.154;15306 B11328.233;1\
    5306 B11328.249;15754 B11328.145;15519 B11328.156;15842 B11328.147;15842 B11328.234;15919 B113\
    28.149"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03726 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-389907) 33554432, degreeTerms% "03726 1;03728 \
    -1;09479 -1;11692 -1;11759 -1;11932 -1;14272 -2;15306 -2;15410 -2;15754 -2;15655 -1;15842 -1;1\
    5882 -1;15919 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03728 B11328.229;09479 B11328.134;11692 B11328.135;11759 B11328.136;11932 B11328.137;14272 B11\
    328.138;15306 B11328.232;15410 B11328.140;15754 B11328.141;14272 B11328.142;15306 B11328.233;1\
    5410 B11328.144;15754 B11328.145;15655 B11328.146;15842 B11328.147;15882 B11328.148;15919 B113\
    28.149"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-389907) 33554432, degreeTerms% "03726 1;03728 \
    -1;09479 -1;11692 -1;11759 -1;11932 -1;14272 -2;15306 -2;15410 -2;15754 -2;15655 -1;15842 -1;1\
    5882 -1;15919 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03726 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-282205) 33554432, degreeTerms% "03726 1;03727 \
    -1;12166 -1;14069 -1;14272 -2;15306 -2;15410 -1;15754 -1;14348 -1;15519 -1;15655 -2;15842 -2;1\
    5882 -1;15919 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03727 B11328.162;12166 B11328.163;14069 B11328.152;14272 B11328.138;15306 B11328.232;14272 B11\
    328.159;15306 B11328.242;15410 B11328.140;15754 B11328.141;14348 B11328.164;15519 B11328.156;1\
    5655 B11328.146;15842 B11328.147;15655 B11328.161;15842 B11328.234;15882 B11328.148;15919 B113\
    28.149"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-282205) 33554432, degreeTerms% "03726 1;03727 \
    -1;12166 -1;14069 -1;14272 -2;15306 -2;15410 -1;15754 -1;14348 -1;15519 -1;15655 -2;15842 -2;1\
    5882 -1;15919 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows11488
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11504


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09408 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (61189) 16777216, degreeTerms% "09408 1;09412 -1;\
    17903 -1;19862 -2;21076 -1;23120 -2;27249 -4;31259 -2;30711 -1;36990 -2;38115 -1;34849 -1;3542\
    9 -2;36119 -1;38684 -2;39736 -4;40291 -2;40522 -1;40789 -2;40882 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09412 B11328.150;17903 B11328.165;19862 B11328.166;19862 B11328.167;21076 B11328.168;23120 B11\
    328.169;27249 B11328.236;27249 B11328.252;31259 B11328.172;23120 B11328.173;27249 B11328.237;2\
    7249 B11328.253;31259 B11328.176;30711 B11328.177;36990 B11328.178;36990 B11328.238;38115 B113\
    28.180;34849 B11328.181;35429 B11328.182;35429 B11328.183;36119 B11328.184;38684 B11328.185;39\
    736 B11328.186;39736 B11328.187;40291 B11328.188;38684 B11328.189;39736 B11328.190;39736 B1132\
    8.191;40291 B11328.192;40522 B11328.193;40789 B11328.194;40789 B11328.195;40882 B11328.196"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09408 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-806831) 67108864, degreeTerms% "09408 1;09411 -\
    1;19368 -1;19862 -1;21005 -1;21076 -1;26919 -2;27249 -2;31109 -2;31259 -2;36919 -1;36990 -1;38\
    076 -1;38115 -1;35240 -1;35429 -1;35977 -1;36119 -1;39631 -2;39736 -2;40215 -2;40291 -2;40713 \
    -1;40789 -1;40846 -1;40882 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09411 B11328.231;19368 B11328.197;19862 B11328.166;21005 B11328.198;21076 B11328.168;26919 B11\
    328.199;27249 B11328.236;31109 B11328.200;31259 B11328.172;26919 B11328.201;27249 B11328.237;3\
    1109 B11328.202;31259 B11328.176;36919 B11328.203;36990 B11328.178;38076 B11328.204;38115 B113\
    28.180;35240 B11328.205;35429 B11328.182;35977 B11328.206;36119 B11328.184;39631 B11328.207;39\
    736 B11328.186;40215 B11328.208;40291 B11328.188;39631 B11328.209;39736 B11328.190;40215 B1132\
    8.210;40291 B11328.192;40713 B11328.211;40789 B11328.194;40846 B11328.212;40882 B11328.196"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-806831) 67108864, degreeTerms% "09408 1;09411 -\
    1;19368 -1;19862 -1;21005 -1;21076 -1;26919 -2;27249 -2;31109 -2;31259 -2;36919 -1;36990 -1;38\
    076 -1;38115 -1;35240 -1;35429 -1;35977 -1;36119 -1;39631 -2;39736 -2;40215 -2;40291 -2;40713 \
    -1;40789 -1;40846 -1;40882 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09408 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1195229) 67108864, degreeTerms% "09408 1;09410 \
    -1;22614 -1;23120 -1;26919 -2;27249 -2;31109 -1;31259 -1;30367 -1;30711 -1;36919 -2;36990 -2;3\
    8076 -1;38115 -1;38623 -1;38684 -1;39631 -2;39736 -2;40215 -1;40291 -1;40476 -1;40522 -1;4071\
    3 -2;40789 -2;40846 -1;40882 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09410 B11328.221;22614 B11328.222;23120 B11328.169;26919 B11328.199;27249 B11328.236;26919 B11\
    328.214;27249 B11328.252;31109 B11328.200;31259 B11328.172;30367 B11328.223;30711 B11328.177;3\
    6919 B11328.203;36990 B11328.178;36919 B11328.216;36990 B11328.238;38076 B11328.204;38115 B113\
    28.180;38623 B11328.224;38684 B11328.185;39631 B11328.207;39736 B11328.186;39631 B11328.218;39\
    736 B11328.187;40215 B11328.208;40291 B11328.188;40476 B11328.225;40522 B11328.193;40713 B1132\
    8.211;40789 B11328.194;40713 B11328.220;40789 B11328.195;40846 B11328.212;40882 B11328.196"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1195229) 67108864, degreeTerms% "09408 1;09410 \
    -1;22614 -1;23120 -1;26919 -2;27249 -2;31109 -1;31259 -1;30367 -1;30711 -1;36919 -2;36990 -2;3\
    8076 -1;38115 -1;38623 -1;38684 -1;39631 -2;39736 -2;40215 -1;40291 -1;40476 -1;40522 -1;4071\
    3 -2;40789 -2;40846 -1;40882 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09408 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-692991) 33554432, degreeTerms% "09408 1;09409 -\
    1;34764 -1;34849 -1;35240 -2;35429 -2;35977 -1;36119 -1;38623 -2;38684 -2;39631 -4;39736 -4;40\
    215 -2;40291 -2;40476 -1;40522 -1;40713 -2;40789 -2;40846 -1;40882 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09409 B11328.150;34764 B11328.226;34849 B11328.181;35240 B11328.205;35429 B11328.182;35240 B11\
    328.217;35429 B11328.183;35977 B11328.206;36119 B11328.184;38623 B11328.224;38684 B11328.185;3\
    9631 B11328.207;39736 B11328.186;39631 B11328.218;39736 B11328.187;40215 B11328.208;40291 B113\
    28.188;38623 B11328.227;38684 B11328.189;39631 B11328.209;39736 B11328.190;39631 B11328.219;39\
    736 B11328.191;40215 B11328.210;40291 B11328.192;40476 B11328.225;40522 B11328.193;40713 B1132\
    8.211;40789 B11328.194;40713 B11328.220;40789 B11328.195;40846 B11328.212;40882 B11328.196"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09413 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (409761) 67108864, degreeTerms% "09413 1;0941\
    8 -1;17904 -1;19864 -2;21077 -1;23122 -1;27251 -2;31260 -1;23140 -1;27261 -2;31267 -1;3071\
    4 -1;36992 -2;38116 -1;34844 -1;35422 -2;36113 -1;38685 -1;39737 -2;40292 -1;38692 -1;3974\
    7 -2;40300 -1;40523 -1;40790 -2;40883 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09418 B11328.150;17904 B11328.165;19864 B11328.166;19864 B11328.167;21077 B11328.168;23122 B11\
    328.169;27251 B11328.236;27251 B11328.252;31260 B11328.172;23140 B11328.173;27261 B11328.237;2\
    7261 B11328.253;31267 B11328.176;30714 B11328.177;36992 B11328.178;36992 B11328.238;38116 B113\
    28.180;34844 B11328.181;35422 B11328.182;35422 B11328.183;36113 B11328.184;38685 B11328.185;39\
    737 B11328.186;39737 B11328.187;40292 B11328.188;38692 B11328.189;39747 B11328.190;39747 B1132\
    8.191;40300 B11328.192;40523 B11328.193;40790 B11328.194;40790 B11328.195;40883 B11328.196"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09413 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (382639) 67108864, degreeTerms% "09413 1;0941\
    7 -1;19369 -1;19864 -1;21006 -1;21077 -1;26920 -1;27251 -1;31110 -1;31260 -1;26939 -1;2726\
    1 -1;31117 -1;31267 -1;36921 -1;36992 -1;38077 -1;38116 -1;35234 -1;35422 -1;35971 -1;3611\
    3 -1;39632 -1;39737 -1;40216 -1;40292 -1;39642 -1;39747 -1;40224 -1;40300 -1;40714 -1;4079\
    0 -1;40847 -1;40883 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09417 B11328.231;19369 B11328.197;19864 B11328.166;21006 B11328.198;21077 B11328.168;26920 B11\
    328.199;27251 B11328.236;31110 B11328.200;31260 B11328.172;26939 B11328.201;27261 B11328.237;3\
    1117 B11328.202;31267 B11328.176;36921 B11328.203;36992 B11328.178;38077 B11328.204;38116 B113\
    28.180;35234 B11328.205;35422 B11328.182;35971 B11328.206;36113 B11328.184;39632 B11328.207;39\
    737 B11328.186;40216 B11328.208;40292 B11328.188;39642 B11328.209;39747 B11328.190;40224 B1132\
    8.210;40300 B11328.192;40714 B11328.211;40790 B11328.194;40847 B11328.212;40883 B11328.196"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (382639) 67108864, degreeTerms% "09413 1;0941\
    7 -1;19369 -1;19864 -1;21006 -1;21077 -1;26920 -1;27251 -1;31110 -1;31260 -1;26939 -1;2726\
    1 -1;31117 -1;31267 -1;36921 -1;36992 -1;38077 -1;38116 -1;35234 -1;35422 -1;35971 -1;3611\
    3 -1;39632 -1;39737 -1;40216 -1;40292 -1;39642 -1;39747 -1;40224 -1;40300 -1;40714 -1;4079\
    0 -1;40847 -1;40883 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09413 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1234155) 67108864, degreeTerms% "09413 1;09416 \
    -1;22615 -1;23122 -1;26920 -2;27251 -2;31110 -1;31260 -1;30369 -1;30714 -1;36921 -2;36992 -2;3\
    8077 -1;38116 -1;38624 -1;38685 -1;39632 -2;39737 -2;40216 -1;40292 -1;40477 -1;40523 -1;4071\
    4 -2;40790 -2;40847 -1;40883 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09416 B11328.150;22615 B11328.222;23122 B11328.169;26920 B11328.199;27251 B11328.236;26920 B11\
    328.214;27251 B11328.252;31110 B11328.200;31260 B11328.172;30369 B11328.223;30714 B11328.177;3\
    6921 B11328.203;36992 B11328.178;36921 B11328.216;36992 B11328.238;38077 B11328.204;38116 B113\
    28.180;38624 B11328.224;38685 B11328.185;39632 B11328.207;39737 B11328.186;39632 B11328.218;39\
    737 B11328.187;40216 B11328.208;40292 B11328.188;40477 B11328.225;40523 B11328.193;40714 B1132\
    8.211;40790 B11328.194;40714 B11328.220;40790 B11328.195;40847 B11328.212;40883 B11328.196"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09413 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-79337) 4194304, degreeTerms% "09413 1;0941\
    5 -1;22631 -1;23140 -1;26939 -2;27261 -2;31117 -1;31267 -1;30369 -1;30714 -1;36921 -2;3699\
    2 -2;38077 -1;38116 -1;38631 -1;38692 -1;39642 -2;39747 -2;40224 -1;40300 -1;40477 -1;4052\
    3 -1;40714 -2;40790 -2;40847 -1;40883 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09415 B11328.150;22631 B11328.239;23140 B11328.173;26939 B11328.201;27261 B11328.237;26939 B11\
    328.215;27261 B11328.253;31117 B11328.202;31267 B11328.176;30369 B11328.223;30714 B11328.177;3\
    6921 B11328.203;36992 B11328.178;36921 B11328.216;36992 B11328.238;38077 B11328.204;38116 B113\
    28.180;38631 B11328.227;38692 B11328.189;39642 B11328.209;39747 B11328.190;39642 B11328.219;39\
    747 B11328.191;40224 B11328.210;40300 B11328.192;40477 B11328.225;40523 B11328.193;40714 B1132\
    8.211;40790 B11328.194;40714 B11328.220;40790 B11328.195;40847 B11328.212;40883 B11328.196"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09413 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-295205) 33554432, degreeTerms% "09413 1;09414 \
    -1;34759 -1;34844 -1;35234 -2;35422 -2;35971 -1;36113 -1;38624 -1;38685 -1;39632 -2;39737 -2;4\
    0216 -1;40292 -1;38631 -1;38692 -1;39642 -2;39747 -2;40224 -1;40300 -1;40477 -1;40523 -1;4071\
    4 -2;40790 -2;40847 -1;40883 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09414 B11328.150;34759 B11328.226;34844 B11328.181;35234 B11328.205;35422 B11328.182;35234 B11\
    328.217;35422 B11328.183;35971 B11328.206;36113 B11328.184;38624 B11328.224;38685 B11328.185;3\
    9632 B11328.207;39737 B11328.186;39632 B11328.218;39737 B11328.187;40216 B11328.208;40292 B113\
    28.188;38631 B11328.227;38692 B11328.189;39642 B11328.209;39747 B11328.190;39642 B11328.219;39\
    747 B11328.191;40224 B11328.210;40300 B11328.192;40477 B11328.225;40523 B11328.193;40714 B1132\
    8.211;40790 B11328.194;40714 B11328.220;40790 B11328.195;40847 B11328.212;40883 B11328.196"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03692 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-213949) 8388608, degreeTerms% "03692 1;03695 -\
    1;09424 -1;11665 -2;11921 -1;14094 -1;15323 -2;15726 -1;14201 -1;15336 -2;15731 -1;15564 -1;15\
    860 -2;15909 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03695 B11328.133;09424 B11328.158;11665 B11328.151;11665 B11328.136;11921 B11328.137;14094 B11\
    328.159;15323 B11328.153;15323 B11328.140;15726 B11328.141;14201 B11328.160;15336 B11328.155;1\
    5336 B11328.144;15731 B11328.145;15564 B11328.161;15860 B11328.157;15860 B11328.148;15909 B113\
    28.149"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03692 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-205963) 33554432, degreeTerms% "03692 1;03699 \
    -1;09399 -1;11665 -1;11634 -1;11921 -1;14139 -1;15323 -1;15280 -1;15726 -1;14167 -1;15336 -1;1\
    5286 -1;15731 -1;15591 -1;15860 -1;15830 -1;15909 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03699 B11328.254;09399 B11328.150;11634 B11328.135;11665 B11328.151;11921 B11328.137;14139 B11\
    328.152;15280 B11328.232;15323 B11328.153;15726 B11328.141;14167 B11328.154;15286 B11328.143;1\
    5336 B11328.155;15731 B11328.145;15591 B11328.156;15830 B11328.147;15860 B11328.157;15909 B113\
    28.149"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-205963) 33554432, degreeTerms% "03692 1;03699 \
    -1;09399 -1;11665 -1;11634 -1;11921 -1;14139 -1;15323 -1;15280 -1;15726 -1;14167 -1;15336 -1;1\
    5286 -1;15731 -1;15591 -1;15860 -1;15830 -1;15909 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03692 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1774749) 33554432, degreeTerms% "03692 1;0\
    3694 -1;12172 -1;14094 -1;14139 -2;15323 -2;15280 -1;15726 -1;14371 -1;15564 -1;15591 -2;1\
    5860 -2;15830 -1;15909 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03694 B11328.133;12172 B11328.247;14139 B11328.152;14139 B11328.138;15280 B11328.232;14094 B11\
    328.159;15323 B11328.153;15323 B11328.140;15726 B11328.141;14371 B11328.248;15591 B11328.156;1\
    5591 B11328.146;15830 B11328.147;15564 B11328.161;15860 B11328.157;15860 B11328.148;15909 B113\
    28.149"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11504
end
end
