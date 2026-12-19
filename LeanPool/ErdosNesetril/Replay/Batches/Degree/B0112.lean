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
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.P003
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.R004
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
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size6Mask00758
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
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.R005
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P028
public import LeanPool.ErdosNesetril.Replay.Keys.P056

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section

/- ENReplay.Batches.Degree.B0112 -/
section
/- ENReplay.Batches.Degree.B0112 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows07168


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06284 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-4856527) 67108864, degreeTerms% "06284 1;06\
    285 -1;24693 -1;25174 -1;24913 -1;25387 -1;27499 -1;28342 -1;27843 -1;29031 -1;28453 -1;28\
    563 -1;29105 -1;29237 -1;31389 -1;31435 -1;31746 -1;31800 -1;32129 -1;32180 -1;32604 -1;32\
    670 -1;33101 -1;33143 -1;33210 -1;33288 -1;33321 -1;33359 -1;33423 -1;33501 -1;33567 -1;33\
    645 -1;33723 -1;33814 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06285 R004.1464;24693 R004.1527;25174 R004.1481;24913 R004.1505;25387 R004.1482;27499 R004.151\
    7;28342 R004.1483;27843 R004.1506;29031 R004.1484;28453 R004.1523;28563 R004.1485;29105 R004.1\
    507;29237 R004.1486;31389 R004.1532;31435 R004.1487;31746 R004.1531;31800 R004.1488;32129 R004\
    .1535;32180 R004.1489;32604 R004.1509;32670 R004.1490;33101 R004.1519;33143 R004.1491;33210 R0\
    04.1510;33288 R004.1492;33321 R004.1524;33359 R004.1493;33423 R004.1511;33501 R004.1494;33567 \
    R004.1520;33645 R004.1495;33723 R004.1512;33814 R004.1496"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02754 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-6417855) 67108864, degreeTerms% "02754 1;02756 \
    -1;06297 -1;07859 -1;09683 -1;10702 -1;10332 -1;11241 -1;13584 -1;14023 -1;12543 -1;12995 -1;1\
    2950 -1;13797 -1;14668 -1;14878 -1;14813 -1;15116 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02756 P000.0000;06297 P000.0001;09683 P000.0002;07859 P000.0003;10702 P000.0004;12543 P000.004\
    6;12950 P000.0006;12995 P000.0007;13797 P000.0008;10332 P000.0034;13584 P000.0010;11241 P000.0\
    011;14023 P000.0012;14668 P000.0047;14813 P000.0014;14878 P000.0031;15116 P000.0016"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02754 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1209377) 33554432, degreeTerms% "02754 1;02763 \
    -1;05676 -1;07859 -1;07703 -1;10702 -1;10006 -1;11241 -1;13083 -1;14023 -1;09728 -1;12995 -1;1\
    0616 -1;13797 -1;13539 -1;14878 -1;13915 -1;15116 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02763 P000.0000;05676 P000.0029;07703 P000.0026;09728 P000.0036;10616 P000.0028;07859 P000.000\
    3;10702 P000.0004;12995 P000.0007;13797 P000.0008;10006 P000.0019;13083 P000.0020;13539 P000.0\
    023;13915 P000.0024;11241 P000.0011;14023 P000.0012;14878 P000.0031;15116 P000.0016"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02754 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (947895) 67108864, degreeTerms% "02754 1;0276\
    8 -1;05612 -1;09683 -1;07703 -1;10702 -1;09850 -1;13584 -1;13083 -1;14023 -1;07770 -1;1295\
    0 -1;10616 -1;13797 -1;11103 -1;14813 -1;13915 -1;15116 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02768 P000.0000;05612 P000.0025;07703 P000.0026;07770 P000.0027;10616 P000.0028;09683 P000.000\
    2;10702 P000.0004;12950 P000.0006;13797 P000.0008;09850 P000.0018;13083 P000.0020;11103 P000.0\
    022;13915 P000.0024;13584 P000.0010;14023 P000.0012;14813 P000.0014;15116 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02754 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1811655) 67108864, degreeTerms% "02754 1;02755 \
    -1;08269 -1;10332 -1;10006 -1;11241 -1;09850 -1;13584 -1;13083 -1;14023 -1;10321 -1;14668 -1;1\
    3539 -1;14878 -1;11103 -1;14813 -1;13915 -1;15116 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02755 P000.0000;08269 P000.0017;09850 P000.0018;10006 P000.0019;13083 P000.0020;10321 P000.004\
    0;11103 P000.0022;13539 P000.0023;13915 P000.0024;10332 P000.0034;13584 P000.0010;11241 P000.0\
    011;14023 P000.0012;14668 P000.0047;14813 P000.0014;14878 P000.0031;15116 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02754 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-2411649) 67108864, degreeTerms% "02754 1;02759 \
    -1;06279 -1;12543 -1;09728 -1;12995 -1;07770 -1;12950 -1;10616 -1;13797 -1;10321 -1;14668 -1;1\
    3539 -1;14878 -1;11103 -1;14813 -1;13915 -1;15116 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02759 P000.0000;06279 P000.0032;07770 P000.0027;09728 P000.0036;10616 P000.0028;12543 P000.004\
    6;12950 P000.0006;12995 P000.0007;13797 P000.0008;10321 P000.0040;11103 P000.0022;13539 P000.0\
    023;13915 P000.0024;14668 P000.0047;14813 P000.0014;14878 P000.0031;15116 P000.0016"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06291 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-3368767) 67108864, degreeTerms% "06291 1;06\
    297 -1;16562 -1;17335 -1;18646 -1;19631 -1;18719 -1;19741 -1;22979 -1;23345 -1;22189 -1;24\
    340 -1;25880 -1;26867 -1;26288 -1;27081 -1;30548 -1;31049 -1;25176 -1;25389 -1;28345 -1;29\
    034 -1;28566 -1;29240 -1;31436 -1;31801 -1;32181 -1;32671 -1;33144 -1;33289 -1;33360 -1;33\
    502 -1;33646 -1;33815 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06297 R004.1464;16562 R004.1465;17335 R004.1466;18646 R004.1467;19631 R004.1468;18719 R004.152\
    8;19741 R004.1470;22979 R004.1471;23345 R004.1472;22189 R004.1473;24340 R004.1474;25880 R004.1\
    475;26867 R004.1476;26288 R004.1529;27081 R004.1478;30548 R004.1479;31049 R004.1480;25176 R004\
    .1481;25389 R004.1482;28345 R004.1483;29034 R004.1484;28566 R004.1485;29240 R004.1486;31436 R0\
    04.1487;31801 R004.1488;32181 R004.1489;32671 R004.1490;33144 R004.1491;33289 R004.1492;33360 \
    R004.1493;33502 R004.1494;33646 R004.1495;33815 R004.1496"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06291 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (6226027) 67108864, degreeTerms% "06291 1;06296 -\
    1;16965 -1;17335 -1;19447 -1;19631 -1;19520 -1;19741 -1;23254 -1;23345 -1;24220 -1;24340 -1;26\
    614 -1;26867 -1;26991 -1;27081 -1;30989 -1;31049 -1;24926 -1;25389 -1;27860 -1;29034 -1;29108 \
    -1;29240 -1;31747 -1;31801 -1;32605 -1;32671 -1;33211 -1;33289 -1;33424 -1;33502 -1;33724 -1;3\
    3815 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06296 R004.1464;16965 R004.1497;17335 R004.1466;19447 R004.1498;19631 R004.1468;19520 R004.149\
    9;19741 R004.1470;23254 R004.1500;23345 R004.1472;24220 R004.1536;24340 R004.1474;26614 R004.1\
    502;26867 R004.1476;26991 R004.1530;27081 R004.1478;30989 R004.1504;31049 R004.1480;24926 R004\
    .1505;25389 R004.1482;27860 R004.1506;29034 R004.1484;29108 R004.1507;29240 R004.1486;31747 R0\
    04.1531;31801 R004.1488;32605 R004.1509;32671 R004.1490;33211 R004.1510;33289 R004.1492;33424 \
    R004.1511;33502 R004.1494;33724 R004.1512;33815 R004.1496"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06291 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-2212633) 67108864, degreeTerms% "06291 1;06\
    295 -1;18036 -1;18646 -1;19447 -1;19631 -1;22723 -1;22979 -1;23254 -1;23345 -1;24775 -1;25\
    880 -1;26614 -1;26867 -1;30497 -1;30548 -1;30989 -1;31049 -1;27494 -1;28345 -1;27860 -1;29\
    034 -1;31390 -1;31436 -1;31747 -1;31801 -1;33102 -1;33144 -1;33211 -1;33289 -1;33568 -1;33\
    646 -1;33724 -1;33815 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06295 R004.1464;18036 R004.1513;18646 R004.1467;19447 R004.1498;19631 R004.1468;22723 R004.151\
    4;22979 R004.1471;23254 R004.1500;23345 R004.1472;24775 R004.1515;25880 R004.1475;26614 R004.1\
    502;26867 R004.1476;30497 R004.1516;30548 R004.1479;30989 R004.1504;31049 R004.1480;27494 R004\
    .1517;28345 R004.1483;27860 R004.1506;29034 R004.1484;31390 R004.1532;31436 R004.1487;31747 R0\
    04.1531;31801 R004.1488;33102 R004.1519;33144 R004.1491;33211 R004.1510;33289 R004.1492;33568 \
    R004.1520;33646 R004.1495;33724 R004.1512;33815 R004.1496"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06291 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-402309) 67108864, degreeTerms% "06291 1;06294 -\
    1;18442 -1;18719 -1;19520 -1;19741 -1;22723 -1;22979 -1;23254 -1;23345 -1;26066 -1;26288 -1;26\
    991 -1;27081 -1;30497 -1;30548 -1;30989 -1;31049 -1;28456 -1;28566 -1;29108 -1;29240 -1;31390 \
    -1;31436 -1;31747 -1;31801 -1;33322 -1;33360 -1;33424 -1;33502 -1;33568 -1;33646 -1;33724 -1;3\
    3815 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06294 R004.1464;18442 R004.1521;18719 R004.1528;19520 R004.1499;19741 R004.1470;22723 R004.151\
    4;22979 R004.1471;23254 R004.1500;23345 R004.1472;26066 R004.1522;26288 R004.1529;26991 R004.1\
    530;27081 R004.1478;30497 R004.1516;30548 R004.1479;30989 R004.1504;31049 R004.1480;28456 R004\
    .1523;28566 R004.1485;29108 R004.1507;29240 R004.1486;31390 R004.1532;31436 R004.1487;31747 R0\
    04.1531;31801 R004.1488;33322 R004.1524;33360 R004.1493;33424 R004.1511;33502 R004.1494;33568 \
    R004.1520;33646 R004.1495;33724 R004.1512;33815 R004.1496"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06291 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-5906519) 67108864, degreeTerms% "06291 1;0\
    6293 -1;21805 -1;22189 -1;24220 -1;24340 -1;24775 -1;25880 -1;26614 -1;26867 -1;26066 -1;2\
    6288 -1;26991 -1;27081 -1;30497 -1;30548 -1;30989 -1;31049 -1;32141 -1;32181 -1;32605 -1;3\
    2671 -1;33102 -1;33144 -1;33211 -1;33289 -1;33322 -1;33360 -1;33424 -1;33502 -1;33568 -1;3\
    3646 -1;33724 -1;33815 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06293 R004.1464;21805 R004.1537;22189 R004.1473;24220 R004.1536;24340 R004.1474;24775 R004.151\
    5;25880 R004.1475;26614 R004.1502;26867 R004.1476;26066 R004.1522;26288 R004.1529;26991 R004.1\
    530;27081 R004.1478;30497 R004.1516;30548 R004.1479;30989 R004.1504;31049 R004.1480;32141 R004\
    .1535;32181 R004.1489;32605 R004.1509;32671 R004.1490;33102 R004.1519;33144 R004.1491;33211 R0\
    04.1510;33289 R004.1492;33322 R004.1524;33360 R004.1493;33424 R004.1511;33502 R004.1494;33568 \
    R004.1520;33646 R004.1495;33724 R004.1512;33815 R004.1496"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06291 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-5783765) 33554432, degreeTerms% "06291 1;0\
    6292 -1;24707 -1;25176 -1;24926 -1;25389 -1;27494 -1;28345 -1;27860 -1;29034 -1;28456 -1;2\
    8566 -1;29108 -1;29240 -1;31390 -1;31436 -1;31747 -1;31801 -1;32141 -1;32181 -1;32605 -1;3\
    2671 -1;33102 -1;33144 -1;33211 -1;33289 -1;33322 -1;33360 -1;33424 -1;33502 -1;33568 -1;3\
    3646 -1;33724 -1;33815 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06292 R004.1464;24707 R004.1527;25176 R004.1481;24926 R004.1505;25389 R004.1482;27494 R004.151\
    7;28345 R004.1483;27860 R004.1506;29034 R004.1484;28456 R004.1523;28566 R004.1485;29108 R004.1\
    507;29240 R004.1486;31390 R004.1532;31436 R004.1487;31747 R004.1531;31801 R004.1488;32141 R004\
    .1535;32181 R004.1489;32605 R004.1509;32671 R004.1490;33102 R004.1519;33144 R004.1491;33211 R0\
    04.1510;33289 R004.1492;33322 R004.1524;33360 R004.1493;33424 R004.1511;33502 R004.1494;33568 \
    R004.1520;33646 R004.1495;33724 R004.1512;33815 R004.1496"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06298 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-2015649) 33554432, degreeTerms% "06298 1;0\
    6304 -1;16563 -1;17336 -1;18657 -1;19632 -1;18723 -1;19742 -1;22982 -1;23346 -1;22205 -1;2\
    4342 -1;25892 -1;26869 -1;26298 -1;27082 -1;30549 -1;31050 -1;25155 -1;25380 -1;28331 -1;2\
    9023 -1;28552 -1;29224 -1;31437 -1;31802 -1;32182 -1;32672 -1;33145 -1;33290 -1;33361 -1;3\
    3503 -1;33647 -1;33816 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06304 R004.1464;16563 R004.1465;17336 R004.1466;18657 R004.1467;19632 R004.1468;18723 R004.146\
    9;19742 R004.1470;22982 R004.1471;23346 R004.1472;22205 R004.1473;24342 R004.1474;25892 R004.1\
    475;26869 R004.1476;26298 R004.1477;27082 R004.1478;30549 R004.1479;31050 R004.1480;25155 R004\
    .1481;25380 R004.1482;28331 R004.1483;29023 R004.1484;28552 R004.1485;29224 R004.1486;31437 R0\
    04.1487;31802 R004.1488;32182 R004.1489;32672 R004.1490;33145 R004.1491;33290 R004.1492;33361 \
    R004.1493;33503 R004.1494;33647 R004.1495;33816 R004.1496"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06298 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-332897) 33554432, degreeTerms% "06298 1;06\
    303 -1;16966 -1;17336 -1;19448 -1;19632 -1;19522 -1;19742 -1;23256 -1;23346 -1;24221 -1;24\
    342 -1;26616 -1;26869 -1;26993 -1;27082 -1;30990 -1;31050 -1;24921 -1;25380 -1;27853 -1;29\
    023 -1;29092 -1;29224 -1;31738 -1;31802 -1;32606 -1;32672 -1;33212 -1;33290 -1;33425 -1;33\
    503 -1;33725 -1;33816 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06303 R004.1464;16966 R004.1497;17336 R004.1466;19448 R004.1498;19632 R004.1468;19522 R004.149\
    9;19742 R004.1470;23256 R004.1500;23346 R004.1472;24221 R004.1501;24342 R004.1474;26616 R004.1\
    502;26869 R004.1476;26993 R004.1530;27082 R004.1478;30990 R004.1504;31050 R004.1480;24921 R004\
    .1505;25380 R004.1482;27853 R004.1506;29023 R004.1484;29092 R004.1507;29224 R004.1486;31738 R0\
    04.1508;31802 R004.1488;32606 R004.1509;32672 R004.1490;33212 R004.1510;33290 R004.1492;33425 \
    R004.1511;33503 R004.1494;33725 R004.1512;33816 R004.1496"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06298 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (2747821) 67108864, degreeTerms% "06298 1;06\
    302 -1;18049 -1;18657 -1;19448 -1;19632 -1;22726 -1;22982 -1;23256 -1;23346 -1;24798 -1;25\
    892 -1;26616 -1;26869 -1;30498 -1;30549 -1;30990 -1;31050 -1;27504 -1;28331 -1;27853 -1;29\
    023 -1;31382 -1;31437 -1;31738 -1;31802 -1;33103 -1;33145 -1;33212 -1;33290 -1;33569 -1;33\
    647 -1;33725 -1;33816 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06302 R004.1464;18049 R004.1513;18657 R004.1467;19448 R004.1498;19632 R004.1468;22726 R004.151\
    4;22982 R004.1471;23256 R004.1500;23346 R004.1472;24798 R004.1515;25892 R004.1475;26616 R004.1\
    502;26869 R004.1476;30498 R004.1516;30549 R004.1479;30990 R004.1504;31050 R004.1480;27504 R004\
    .1517;28331 R004.1483;27853 R004.1506;29023 R004.1484;31382 R004.1518;31437 R004.1487;31738 R0\
    04.1508;31802 R004.1488;33103 R004.1519;33145 R004.1491;33212 R004.1510;33290 R004.1492;33569 \
    R004.1520;33647 R004.1495;33725 R004.1512;33816 R004.1496"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06298 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1820213) 33554432, degreeTerms% "06298 1;0\
    6301 -1;18446 -1;18723 -1;19522 -1;19742 -1;22726 -1;22982 -1;23256 -1;23346 -1;26078 -1;2\
    6298 -1;26993 -1;27082 -1;30498 -1;30549 -1;30990 -1;31050 -1;28442 -1;28552 -1;29092 -1;2\
    9224 -1;31382 -1;31437 -1;31738 -1;31802 -1;33323 -1;33361 -1;33425 -1;33503 -1;33569 -1;3\
    3647 -1;33725 -1;33816 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06301 R004.1464;18446 R004.1521;18723 R004.1469;19522 R004.1499;19742 R004.1470;22726 R004.151\
    4;22982 R004.1471;23256 R004.1500;23346 R004.1472;26078 R004.1522;26298 R004.1477;26993 R004.1\
    530;27082 R004.1478;30498 R004.1516;30549 R004.1479;30990 R004.1504;31050 R004.1480;28442 R004\
    .1523;28552 R004.1485;29092 R004.1507;29224 R004.1486;31382 R004.1518;31437 R004.1487;31738 R0\
    04.1508;31802 R004.1488;33323 R004.1524;33361 R004.1493;33425 R004.1511;33503 R004.1494;33569 \
    R004.1520;33647 R004.1495;33725 R004.1512;33816 R004.1496"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07168
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07184


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06298 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-5777205) 67108864, degreeTerms% "06298 1;06\
    300 -1;21813 -1;22205 -1;24221 -1;24342 -1;24798 -1;25892 -1;26616 -1;26869 -1;26078 -1;26\
    298 -1;26993 -1;27082 -1;30498 -1;30549 -1;30990 -1;31050 -1;32142 -1;32182 -1;32606 -1;32\
    672 -1;33103 -1;33145 -1;33212 -1;33290 -1;33323 -1;33361 -1;33425 -1;33503 -1;33569 -1;33\
    647 -1;33725 -1;33816 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06300 R004.1464;21813 R004.1525;22205 R004.1473;24221 R004.1501;24342 R004.1474;24798 R004.151\
    5;25892 R004.1475;26616 R004.1502;26869 R004.1476;26078 R004.1522;26298 R004.1477;26993 R004.1\
    530;27082 R004.1478;30498 R004.1516;30549 R004.1479;30990 R004.1504;31050 R004.1480;32142 R004\
    .1526;32182 R004.1489;32606 R004.1509;32672 R004.1490;33103 R004.1519;33145 R004.1491;33212 R0\
    04.1510;33290 R004.1492;33323 R004.1524;33361 R004.1493;33425 R004.1511;33503 R004.1494;33569 \
    R004.1520;33647 R004.1495;33725 R004.1512;33816 R004.1496"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06298 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (305115) 67108864, degreeTerms% "06298 1;0629\
    9 -1;24696 -1;25155 -1;24921 -1;25380 -1;27504 -1;28331 -1;27853 -1;29023 -1;28442 -1;2855\
    2 -1;29092 -1;29224 -1;31382 -1;31437 -1;31738 -1;31802 -1;32142 -1;32182 -1;32606 -1;3267\
    2 -1;33103 -1;33145 -1;33212 -1;33290 -1;33323 -1;33361 -1;33425 -1;33503 -1;33569 -1;3364\
    7 -1;33725 -1;33816 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06299 R004.1464;24696 R004.1527;25155 R004.1481;24921 R004.1505;25380 R004.1482;27504 R004.151\
    7;28331 R004.1483;27853 R004.1506;29023 R004.1484;28442 R004.1523;28552 R004.1485;29092 R004.1\
    507;29224 R004.1486;31382 R004.1518;31437 R004.1487;31738 R004.1508;31802 R004.1488;32142 R004\
    .1526;32182 R004.1489;32606 R004.1509;32672 R004.1490;33103 R004.1519;33145 R004.1491;33212 R0\
    04.1510;33290 R004.1492;33323 R004.1524;33361 R004.1493;33425 R004.1511;33503 R004.1494;33569 \
    R004.1520;33647 R004.1495;33725 R004.1512;33816 R004.1496"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06305 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-5336961) 67108864, degreeTerms% "06305 1;06\
    311 -1;16565 -1;17337 -1;18658 -1;19633 -1;18725 -1;19744 -1;22983 -1;23347 -1;22208 -1;24\
    343 -1;25893 -1;26870 -1;26301 -1;27085 -1;30553 -1;31055 -1;25159 -1;25368 -1;28333 -1;29\
    009 -1;28555 -1;29228 -1;31441 -1;31807 -1;32185 -1;32676 -1;33147 -1;33291 -1;33364 -1;33\
    504 -1;33648 -1;33817 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06311 R004.1464;16565 R004.1465;17337 R004.1466;18658 R004.1467;19633 R004.1468;18725 R004.146\
    9;19744 R004.1470;22983 R004.1471;23347 R004.1472;22208 R004.1473;24343 R004.1474;25893 R004.1\
    475;26870 R004.1476;26301 R004.1477;27085 R004.1478;30553 R004.1479;31055 R004.1480;25159 R004\
    .1481;25368 R004.1533;28333 R004.1483;29009 R004.1534;28555 R004.1485;29228 R004.1486;31441 R0\
    04.1487;31807 R004.1488;32185 R004.1489;32676 R004.1490;33147 R004.1491;33291 R004.1492;33364 \
    R004.1493;33504 R004.1494;33648 R004.1495;33817 R004.1496"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06305 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-187379) 67108864, degreeTerms% "06305 1;06310 -\
    1;16939 -1;17337 -1;19449 -1;19633 -1;19524 -1;19744 -1;23257 -1;23347 -1;24222 -1;24343 -1;26\
    617 -1;26870 -1;26995 -1;27085 -1;30992 -1;31055 -1;24891 -1;25368 -1;27818 -1;29009 -1;29096 \
    -1;29228 -1;31741 -1;31807 -1;32610 -1;32676 -1;33213 -1;33291 -1;33426 -1;33504 -1;33726 -1;3\
    3817 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06310 R004.1464;16939 R004.1497;17337 R004.1466;19449 R004.1498;19633 R004.1468;19524 R004.149\
    9;19744 R004.1470;23257 R004.1500;23347 R004.1472;24222 R004.1501;24343 R004.1474;26617 R004.1\
    502;26870 R004.1476;26995 R004.1503;27085 R004.1478;30992 R004.1504;31055 R004.1480;24891 R004\
    .1505;25368 R004.1533;27818 R004.1506;29009 R004.1534;29096 R004.1507;29228 R004.1486;31741 R0\
    04.1508;31807 R004.1488;32610 R004.1509;32676 R004.1490;33213 R004.1510;33291 R004.1492;33426 \
    R004.1511;33504 R004.1494;33726 R004.1512;33817 R004.1496"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06305 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-3941663) 67108864, degreeTerms% "06305 1;06\
    309 -1;18031 -1;18658 -1;19449 -1;19633 -1;22727 -1;22983 -1;23257 -1;23347 -1;24771 -1;25\
    893 -1;26617 -1;26870 -1;30499 -1;30553 -1;30992 -1;31055 -1;27471 -1;28333 -1;27818 -1;29\
    009 -1;31384 -1;31441 -1;31741 -1;31807 -1;33105 -1;33147 -1;33213 -1;33291 -1;33570 -1;33\
    648 -1;33726 -1;33817 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06309 R004.1464;18031 R004.1513;18658 R004.1467;19449 R004.1498;19633 R004.1468;22727 R004.151\
    4;22983 R004.1471;23257 R004.1500;23347 R004.1472;24771 R004.1515;25893 R004.1475;26617 R004.1\
    502;26870 R004.1476;30499 R004.1516;30553 R004.1479;30992 R004.1504;31055 R004.1480;27471 R004\
    .1517;28333 R004.1483;27818 R004.1506;29009 R004.1534;31384 R004.1518;31441 R004.1487;31741 R0\
    04.1508;31807 R004.1488;33105 R004.1519;33147 R004.1491;33213 R004.1510;33291 R004.1492;33570 \
    R004.1520;33648 R004.1495;33726 R004.1512;33817 R004.1496"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06305 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-974179) 33554432, degreeTerms% "06305 1;06308 -\
    1;18450 -1;18725 -1;19524 -1;19744 -1;22727 -1;22983 -1;23257 -1;23347 -1;26083 -1;26301 -1;26\
    995 -1;27085 -1;30499 -1;30553 -1;30992 -1;31055 -1;28445 -1;28555 -1;29096 -1;29228 -1;31384 \
    -1;31441 -1;31741 -1;31807 -1;33326 -1;33364 -1;33426 -1;33504 -1;33570 -1;33648 -1;33726 -1;3\
    3817 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06308 R004.1464;18450 R004.1521;18725 R004.1469;19524 R004.1499;19744 R004.1470;22727 R004.151\
    4;22983 R004.1471;23257 R004.1500;23347 R004.1472;26083 R004.1522;26301 R004.1477;26995 R004.1\
    503;27085 R004.1478;30499 R004.1516;30553 R004.1479;30992 R004.1504;31055 R004.1480;28445 R004\
    .1523;28555 R004.1485;29096 R004.1507;29228 R004.1486;31384 R004.1518;31441 R004.1487;31741 R0\
    04.1508;31807 R004.1488;33326 R004.1524;33364 R004.1493;33426 R004.1511;33504 R004.1494;33570 \
    R004.1520;33648 R004.1495;33726 R004.1512;33817 R004.1496"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06305 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-198047) 4194304, degreeTerms% "06305 1;0630\
    7 -1;21815 -1;22208 -1;24222 -1;24343 -1;24771 -1;25893 -1;26617 -1;26870 -1;26083 -1;2630\
    1 -1;26995 -1;27085 -1;30499 -1;30553 -1;30992 -1;31055 -1;32145 -1;32185 -1;32610 -1;3267\
    6 -1;33105 -1;33147 -1;33213 -1;33291 -1;33326 -1;33364 -1;33426 -1;33504 -1;33570 -1;3364\
    8 -1;33726 -1;33817 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06307 R004.1464;21815 R004.1525;22208 R004.1473;24222 R004.1501;24343 R004.1474;24771 R004.151\
    5;25893 R004.1475;26617 R004.1502;26870 R004.1476;26083 R004.1522;26301 R004.1477;26995 R004.1\
    503;27085 R004.1478;30499 R004.1516;30553 R004.1479;30992 R004.1504;31055 R004.1480;32145 R004\
    .1526;32185 R004.1489;32610 R004.1509;32676 R004.1490;33105 R004.1519;33147 R004.1491;33213 R0\
    04.1510;33291 R004.1492;33326 R004.1524;33364 R004.1493;33426 R004.1511;33504 R004.1494;33570 \
    R004.1520;33648 R004.1495;33726 R004.1512;33817 R004.1496"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06305 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (43727) 8388608, degreeTerms% "06305 1;06306 \
    -1;24678 -1;25159 -1;24891 -1;25368 -1;27471 -1;28333 -1;27818 -1;29009 -1;28445 -1;28555 \
    -1;29096 -1;29228 -1;31384 -1;31441 -1;31741 -1;31807 -1;32145 -1;32185 -1;32610 -1;32676 \
    -1;33105 -1;33147 -1;33213 -1;33291 -1;33326 -1;33364 -1;33426 -1;33504 -1;33570 -1;33648 \
    -1;33726 -1;33817 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06306 R004.1464;24678 R004.1527;25159 R004.1481;24891 R004.1505;25368 R004.1533;27471 R004.151\
    7;28333 R004.1483;27818 R004.1506;29009 R004.1534;28445 R004.1523;28555 R004.1485;29096 R004.1\
    507;29228 R004.1486;31384 R004.1518;31441 R004.1487;31741 R004.1508;31807 R004.1488;32145 R004\
    .1526;32185 R004.1489;32610 R004.1509;32676 R004.1490;33105 R004.1519;33147 R004.1491;33213 R0\
    04.1510;33291 R004.1492;33326 R004.1524;33364 R004.1493;33426 R004.1511;33504 R004.1494;33570 \
    R004.1520;33648 R004.1495;33726 R004.1512;33817 R004.1496"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06312 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-8374455) 67108864, degreeTerms% "06312 1;06\
    318 -1;16566 -1;17338 -1;18661 -1;19635 -1;18724 -1;19743 -1;22984 -1;23348 -1;22209 -1;24\
    345 -1;25897 -1;26873 -1;26299 -1;27084 -1;30554 -1;31056 -1;25160 -1;25382 -1;28334 -1;29\
    025 -1;28554 -1;29227 -1;31442 -1;31808 -1;32186 -1;32677 -1;33148 -1;33292 -1;33363 -1;33\
    505 -1;33649 -1;33818 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06318 R004.1464;16566 R004.1465;17338 R004.1466;18661 R004.1467;19635 R004.1468;18724 R004.146\
    9;19743 R004.1470;22984 R004.1471;23348 R004.1472;22209 R004.1473;24345 R004.1474;25897 R004.1\
    475;26873 R004.1476;26299 R004.1477;27084 R004.1478;30554 R004.1479;31056 R004.1480;25160 R004\
    .1481;25382 R004.1482;28334 R004.1483;29025 R004.1484;28554 R004.1485;29227 R004.1486;31442 R0\
    04.1487;31808 R004.1488;32186 R004.1489;32677 R004.1490;33148 R004.1491;33292 R004.1492;33363 \
    R004.1493;33505 R004.1494;33649 R004.1495;33818 R004.1496"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06312 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-205197) 2097152, degreeTerms% "06312 1;0631\
    7 -1;16946 -1;17338 -1;19450 -1;19635 -1;19523 -1;19743 -1;23258 -1;23348 -1;24223 -1;2434\
    5 -1;26620 -1;26873 -1;26994 -1;27084 -1;30993 -1;31056 -1;24906 -1;25382 -1;27835 -1;2902\
    5 -1;29095 -1;29227 -1;31742 -1;31808 -1;32611 -1;32677 -1;33214 -1;33292 -1;33427 -1;3350\
    5 -1;33727 -1;33818 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06317 R004.1464;16946 R004.1497;17338 R004.1466;19450 R004.1498;19635 R004.1468;19523 R004.149\
    9;19743 R004.1470;23258 R004.1500;23348 R004.1472;24223 R004.1536;24345 R004.1474;26620 R004.1\
    502;26873 R004.1476;26994 R004.1530;27084 R004.1478;30993 R004.1504;31056 R004.1480;24906 R004\
    .1505;25382 R004.1482;27835 R004.1506;29025 R004.1484;29095 R004.1507;29227 R004.1486;31742 R0\
    04.1508;31808 R004.1488;32611 R004.1509;32677 R004.1490;33214 R004.1510;33292 R004.1492;33427 \
    R004.1511;33505 R004.1494;33727 R004.1512;33818 R004.1496"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06312 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-3897369) 33554432, degreeTerms% "06312 1;0\
    6316 -1;18051 -1;18661 -1;19450 -1;19635 -1;22728 -1;22984 -1;23258 -1;23348 -1;24799 -1;2\
    5897 -1;26620 -1;26873 -1;30500 -1;30554 -1;30993 -1;31056 -1;27501 -1;28334 -1;27835 -1;2\
    9025 -1;31385 -1;31442 -1;31742 -1;31808 -1;33106 -1;33148 -1;33214 -1;33292 -1;33571 -1;3\
    3649 -1;33727 -1;33818 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06316 R004.1464;18051 R004.1513;18661 R004.1467;19450 R004.1498;19635 R004.1468;22728 R004.151\
    4;22984 R004.1471;23258 R004.1500;23348 R004.1472;24799 R004.1515;25897 R004.1475;26620 R004.1\
    502;26873 R004.1476;30500 R004.1516;30554 R004.1479;30993 R004.1504;31056 R004.1480;27501 R004\
    .1517;28334 R004.1483;27835 R004.1506;29025 R004.1484;31385 R004.1518;31442 R004.1487;31742 R0\
    04.1508;31808 R004.1488;33106 R004.1519;33148 R004.1491;33214 R004.1510;33292 R004.1492;33571 \
    R004.1520;33649 R004.1495;33727 R004.1512;33818 R004.1496"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06312 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-4161589) 67108864, degreeTerms% "06312 1;0\
    6315 -1;18447 -1;18724 -1;19523 -1;19743 -1;22728 -1;22984 -1;23258 -1;23348 -1;26079 -1;2\
    6299 -1;26994 -1;27084 -1;30500 -1;30554 -1;30993 -1;31056 -1;28444 -1;28554 -1;29095 -1;2\
    9227 -1;31385 -1;31442 -1;31742 -1;31808 -1;33325 -1;33363 -1;33427 -1;33505 -1;33571 -1;3\
    3649 -1;33727 -1;33818 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06315 R004.1464;18447 R004.1521;18724 R004.1469;19523 R004.1499;19743 R004.1470;22728 R004.151\
    4;22984 R004.1471;23258 R004.1500;23348 R004.1472;26079 R004.1522;26299 R004.1477;26994 R004.1\
    530;27084 R004.1478;30500 R004.1516;30554 R004.1479;30993 R004.1504;31056 R004.1480;28444 R004\
    .1523;28554 R004.1485;29095 R004.1507;29227 R004.1486;31385 R004.1518;31442 R004.1487;31742 R0\
    04.1508;31808 R004.1488;33325 R004.1524;33363 R004.1493;33427 R004.1511;33505 R004.1494;33571 \
    R004.1520;33649 R004.1495;33727 R004.1512;33818 R004.1496"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06312 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-13841261) 67108864, degreeTerms% "06312 1;\
    06314 -1;21816 -1;22209 -1;24223 -1;24345 -1;24799 -1;25897 -1;26620 -1;26873 -1;26079 -1;\
    26299 -1;26994 -1;27084 -1;30500 -1;30554 -1;30993 -1;31056 -1;32146 -1;32186 -1;32611 -1;\
    32677 -1;33106 -1;33148 -1;33214 -1;33292 -1;33325 -1;33363 -1;33427 -1;33505 -1;33571 -1;\
    33649 -1;33727 -1;33818 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06314 R004.1464;21816 R004.1525;22209 R004.1473;24223 R004.1536;24345 R004.1474;24799 R004.151\
    5;25897 R004.1475;26620 R004.1502;26873 R004.1476;26079 R004.1522;26299 R004.1477;26994 R004.1\
    530;27084 R004.1478;30500 R004.1516;30554 R004.1479;30993 R004.1504;31056 R004.1480;32146 R004\
    .1526;32186 R004.1489;32611 R004.1509;32677 R004.1490;33106 R004.1519;33148 R004.1491;33214 R0\
    04.1510;33292 R004.1492;33325 R004.1524;33363 R004.1493;33427 R004.1511;33505 R004.1494;33571 \
    R004.1520;33649 R004.1495;33727 R004.1512;33818 R004.1496"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06312 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-4406017) 33554432, degreeTerms% "06312 1;0\
    6313 -1;24685 -1;25160 -1;24906 -1;25382 -1;27501 -1;28334 -1;27835 -1;29025 -1;28444 -1;2\
    8554 -1;29095 -1;29227 -1;31385 -1;31442 -1;31742 -1;31808 -1;32146 -1;32186 -1;32611 -1;3\
    2677 -1;33106 -1;33148 -1;33214 -1;33292 -1;33325 -1;33363 -1;33427 -1;33505 -1;33571 -1;3\
    3649 -1;33727 -1;33818 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06313 R004.1464;24685 R004.1527;25160 R004.1481;24906 R004.1505;25382 R004.1482;27501 R004.151\
    7;28334 R004.1483;27835 R004.1506;29025 R004.1484;28444 R004.1523;28554 R004.1485;29095 R004.1\
    507;29227 R004.1486;31385 R004.1518;31442 R004.1487;31742 R004.1508;31808 R004.1488;32146 R004\
    .1526;32186 R004.1489;32611 R004.1509;32677 R004.1490;33106 R004.1519;33148 R004.1491;33214 R0\
    04.1510;33292 R004.1492;33325 R004.1524;33363 R004.1493;33427 R004.1511;33505 R004.1494;33571 \
    R004.1520;33649 R004.1495;33727 R004.1512;33818 R004.1496"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06319 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-29131) 8388608, degreeTerms% "06319 1;0632\
    5 -1;16567 -1;17339 -1;18662 -1;19636 -1;18726 -1;19745 -1;22985 -1;23349 -1;22206 -1;2434\
    4 -1;25896 -1;26872 -1;26300 -1;27086 -1;30555 -1;31057 -1;25161 -1;25383 -1;28335 -1;2902\
    6 -1;28556 -1;29229 -1;31443 -1;31809 -1;32187 -1;32678 -1;33149 -1;33293 -1;33365 -1;3350\
    6 -1;33650 -1;33819 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06325 R004.1464;16567 R004.1465;17339 R004.1466;18662 R004.1467;19636 R004.1468;18726 R004.146\
    9;19745 R004.1470;22985 R004.1471;23349 R004.1472;22206 R004.1473;24344 R004.1474;25896 R004.1\
    475;26872 R004.1476;26300 R004.1477;27086 R004.1478;30555 R004.1479;31057 R004.1480;25161 R004\
    .1481;25383 R004.1482;28335 R004.1483;29026 R004.1484;28556 R004.1485;29229 R004.1486;31443 R0\
    04.1487;31809 R004.1488;32187 R004.1489;32678 R004.1490;33149 R004.1491;33293 R004.1492;33365 \
    R004.1493;33506 R004.1494;33650 R004.1495;33819 R004.1496"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06319 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-2775687) 67108864, degreeTerms% "06319 1;0\
    6324 -1;16952 -1;17339 -1;19451 -1;19636 -1;19526 -1;19745 -1;23259 -1;23349 -1;24222 -1;2\
    4344 -1;26619 -1;26872 -1;26995 -1;27086 -1;30994 -1;31057 -1;24912 -1;25383 -1;27842 -1;2\
    9026 -1;29097 -1;29229 -1;31743 -1;31809 -1;32612 -1;32678 -1;33215 -1;33293 -1;33428 -1;3\
    3506 -1;33728 -1;33819 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06324 R004.1464;16952 R004.1497;17339 R004.1466;19451 R004.1498;19636 R004.1468;19526 R004.149\
    9;19745 R004.1470;23259 R004.1500;23349 R004.1472;24222 R004.1536;24344 R004.1474;26619 R004.1\
    502;26872 R004.1476;26995 R004.1530;27086 R004.1478;30994 R004.1504;31057 R004.1480;24912 R004\
    .1505;25383 R004.1482;27842 R004.1506;29026 R004.1484;29097 R004.1507;29229 R004.1486;31743 R0\
    04.1508;31809 R004.1488;32612 R004.1509;32678 R004.1490;33215 R004.1510;33293 R004.1492;33428 \
    R004.1511;33506 R004.1494;33728 R004.1512;33819 R004.1496"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07184
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07200


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06319 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-3383135) 67108864, degreeTerms% "06319 1;06\
    323 -1;18050 -1;18662 -1;19451 -1;19636 -1;22729 -1;22985 -1;23259 -1;23349 -1;24793 -1;25\
    896 -1;26619 -1;26872 -1;30501 -1;30555 -1;30994 -1;31057 -1;27497 -1;28335 -1;27842 -1;29\
    026 -1;31386 -1;31443 -1;31743 -1;31809 -1;33107 -1;33149 -1;33215 -1;33293 -1;33572 -1;33\
    650 -1;33728 -1;33819 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06323 R004.1464;18050 R004.1513;18662 R004.1467;19451 R004.1498;19636 R004.1468;22729 R004.151\
    4;22985 R004.1471;23259 R004.1500;23349 R004.1472;24793 R004.1515;25896 R004.1475;26619 R004.1\
    502;26872 R004.1476;30501 R004.1516;30555 R004.1479;30994 R004.1504;31057 R004.1480;27497 R004\
    .1517;28335 R004.1483;27842 R004.1506;29026 R004.1484;31386 R004.1518;31443 R004.1487;31743 R0\
    04.1508;31809 R004.1488;33107 R004.1519;33149 R004.1491;33215 R004.1510;33293 R004.1492;33572 \
    R004.1520;33650 R004.1495;33728 R004.1512;33819 R004.1496"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06319 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-4340923) 67108864, degreeTerms% "06319 1;06\
    322 -1;18451 -1;18726 -1;19526 -1;19745 -1;22729 -1;22985 -1;23259 -1;23349 -1;26082 -1;26\
    300 -1;26995 -1;27086 -1;30501 -1;30555 -1;30994 -1;31057 -1;28446 -1;28556 -1;29097 -1;29\
    229 -1;31386 -1;31443 -1;31743 -1;31809 -1;33327 -1;33365 -1;33428 -1;33506 -1;33572 -1;33\
    650 -1;33728 -1;33819 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06322 R004.1464;18451 R004.1521;18726 R004.1469;19526 R004.1499;19745 R004.1470;22729 R004.151\
    4;22985 R004.1471;23259 R004.1500;23349 R004.1472;26082 R004.1522;26300 R004.1477;26995 R004.1\
    530;27086 R004.1478;30501 R004.1516;30555 R004.1479;30994 R004.1504;31057 R004.1480;28446 R004\
    .1523;28556 R004.1485;29097 R004.1507;29229 R004.1486;31386 R004.1518;31443 R004.1487;31743 R0\
    04.1508;31809 R004.1488;33327 R004.1524;33365 R004.1493;33428 R004.1511;33506 R004.1494;33572 \
    R004.1520;33650 R004.1495;33728 R004.1512;33819 R004.1496"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06319 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-824141) 67108864, degreeTerms% "06319 1;06321 -\
    1;21809 -1;22206 -1;24222 -1;24344 -1;24793 -1;25896 -1;26619 -1;26872 -1;26082 -1;26300 -1;26\
    995 -1;27086 -1;30501 -1;30555 -1;30994 -1;31057 -1;32131 -1;32187 -1;32612 -1;32678 -1;33107 \
    -1;33149 -1;33215 -1;33293 -1;33327 -1;33365 -1;33428 -1;33506 -1;33572 -1;33650 -1;33728 -1;3\
    3819 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06321 R004.1464;21809 R004.1537;22206 R004.1473;24222 R004.1536;24344 R004.1474;24793 R004.151\
    5;25896 R004.1475;26619 R004.1502;26872 R004.1476;26082 R004.1522;26300 R004.1477;26995 R004.1\
    530;27086 R004.1478;30501 R004.1516;30555 R004.1479;30994 R004.1504;31057 R004.1480;32131 R004\
    .1535;32187 R004.1489;32612 R004.1509;32678 R004.1490;33107 R004.1519;33149 R004.1491;33215 R0\
    04.1510;33293 R004.1492;33327 R004.1524;33365 R004.1493;33428 R004.1511;33506 R004.1494;33572 \
    R004.1520;33650 R004.1495;33728 R004.1512;33819 R004.1496"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06319 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-5510677) 33554432, degreeTerms% "06319 1;06\
    320 -1;24691 -1;25161 -1;24912 -1;25383 -1;27497 -1;28335 -1;27842 -1;29026 -1;28446 -1;28\
    556 -1;29097 -1;29229 -1;31386 -1;31443 -1;31743 -1;31809 -1;32131 -1;32187 -1;32612 -1;32\
    678 -1;33107 -1;33149 -1;33215 -1;33293 -1;33327 -1;33365 -1;33428 -1;33506 -1;33572 -1;33\
    650 -1;33728 -1;33819 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06320 R004.1464;24691 R004.1527;25161 R004.1481;24912 R004.1505;25383 R004.1482;27497 R004.151\
    7;28335 R004.1483;27842 R004.1506;29026 R004.1484;28446 R004.1523;28556 R004.1485;29097 R004.1\
    507;29229 R004.1486;31386 R004.1518;31443 R004.1487;31743 R004.1508;31809 R004.1488;32131 R004\
    .1535;32187 R004.1489;32612 R004.1509;32678 R004.1490;33107 R004.1519;33149 R004.1491;33215 R0\
    04.1510;33293 R004.1492;33327 R004.1524;33365 R004.1493;33428 R004.1511;33506 R004.1494;33572 \
    R004.1520;33650 R004.1495;33728 R004.1512;33819 R004.1496"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06326 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-2647123) 67108864, degreeTerms% "06326 1;06\
    332 -1;16568 -1;17340 -1;18659 -1;19638 -1;18725 -1;19746 -1;22986 -1;23351 -1;22210 -1;24\
    346 -1;25895 -1;26875 -1;26301 -1;27089 -1;30556 -1;31058 -1;25163 -1;25385 -1;28338 -1;29\
    029 -1;28559 -1;29232 -1;31444 -1;31810 -1;32188 -1;32679 -1;33150 -1;33294 -1;33366 -1;33\
    507 -1;33651 -1;33820 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06332 R004.1464;16568 R004.1465;17340 R004.1466;18659 R004.1467;19638 R004.1468;18725 R004.152\
    8;19746 R004.1470;22986 R004.1471;23351 R004.1472;22210 R004.1473;24346 R004.1474;25895 R004.1\
    475;26875 R004.1476;26301 R004.1529;27089 R004.1478;30556 R004.1479;31058 R004.1480;25163 R004\
    .1481;25385 R004.1482;28338 R004.1483;29029 R004.1484;28559 R004.1485;29232 R004.1486;31444 R0\
    04.1487;31810 R004.1488;32188 R004.1489;32679 R004.1490;33150 R004.1491;33294 R004.1492;33366 \
    R004.1493;33507 R004.1494;33651 R004.1495;33820 R004.1496"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06326 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-2490515) 67108864, degreeTerms% "06326 1;06\
    331 -1;16967 -1;17340 -1;19452 -1;19638 -1;19527 -1;19746 -1;23260 -1;23351 -1;24224 -1;24\
    346 -1;26622 -1;26875 -1;26997 -1;27089 -1;30995 -1;31058 -1;24923 -1;25385 -1;27856 -1;29\
    029 -1;29100 -1;29232 -1;31747 -1;31810 -1;32613 -1;32679 -1;33216 -1;33294 -1;33429 -1;33\
    507 -1;33729 -1;33820 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06331 R004.1464;16967 R004.1497;17340 R004.1466;19452 R004.1498;19638 R004.1468;19527 R004.149\
    9;19746 R004.1470;23260 R004.1500;23351 R004.1472;24224 R004.1501;24346 R004.1474;26622 R004.1\
    502;26875 R004.1476;26997 R004.1530;27089 R004.1478;30995 R004.1504;31058 R004.1480;24923 R004\
    .1505;25385 R004.1482;27856 R004.1506;29029 R004.1484;29100 R004.1507;29232 R004.1486;31747 R0\
    04.1508;31810 R004.1488;32613 R004.1509;32679 R004.1490;33216 R004.1510;33294 R004.1492;33429 \
    R004.1511;33507 R004.1494;33729 R004.1512;33820 R004.1496"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06326 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-304641) 67108864, degreeTerms% "06326 1;06330 -\
    1;18037 -1;18659 -1;19452 -1;19638 -1;22730 -1;22986 -1;23260 -1;23351 -1;24778 -1;25895 -1;26\
    622 -1;26875 -1;30502 -1;30556 -1;30995 -1;31058 -1;27492 -1;28338 -1;27856 -1;29029 -1;31390 \
    -1;31444 -1;31747 -1;31810 -1;33108 -1;33150 -1;33216 -1;33294 -1;33573 -1;33651 -1;33729 -1;3\
    3820 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06330 R004.1464;18037 R004.1513;18659 R004.1467;19452 R004.1498;19638 R004.1468;22730 R004.151\
    4;22986 R004.1471;23260 R004.1500;23351 R004.1472;24778 R004.1515;25895 R004.1475;26622 R004.1\
    502;26875 R004.1476;30502 R004.1516;30556 R004.1479;30995 R004.1504;31058 R004.1480;27492 R004\
    .1517;28338 R004.1483;27856 R004.1506;29029 R004.1484;31390 R004.1518;31444 R004.1487;31747 R0\
    04.1508;31810 R004.1488;33108 R004.1519;33150 R004.1491;33216 R004.1510;33294 R004.1492;33573 \
    R004.1520;33651 R004.1495;33729 R004.1512;33820 R004.1496"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06326 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-887119) 16777216, degreeTerms% "06326 1;06329 -\
    1;18448 -1;18725 -1;19527 -1;19746 -1;22730 -1;22986 -1;23260 -1;23351 -1;26081 -1;26301 -1;26\
    997 -1;27089 -1;30502 -1;30556 -1;30995 -1;31058 -1;28449 -1;28559 -1;29100 -1;29232 -1;31390 \
    -1;31444 -1;31747 -1;31810 -1;33328 -1;33366 -1;33429 -1;33507 -1;33573 -1;33651 -1;33729 -1;3\
    3820 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06329 R004.1464;18448 R004.1521;18725 R004.1528;19527 R004.1499;19746 R004.1470;22730 R004.151\
    4;22986 R004.1471;23260 R004.1500;23351 R004.1472;26081 R004.1522;26301 R004.1529;26997 R004.1\
    530;27089 R004.1478;30502 R004.1516;30556 R004.1479;30995 R004.1504;31058 R004.1480;28449 R004\
    .1523;28559 R004.1485;29100 R004.1507;29232 R004.1486;31390 R004.1518;31444 R004.1487;31747 R0\
    04.1508;31810 R004.1488;33328 R004.1524;33366 R004.1493;33429 R004.1511;33507 R004.1494;33573 \
    R004.1520;33651 R004.1495;33729 R004.1512;33820 R004.1496"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06326 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-2292363) 67108864, degreeTerms% "06326 1;06\
    328 -1;21817 -1;22210 -1;24224 -1;24346 -1;24778 -1;25895 -1;26622 -1;26875 -1;26081 -1;26\
    301 -1;26997 -1;27089 -1;30502 -1;30556 -1;30995 -1;31058 -1;32147 -1;32188 -1;32613 -1;32\
    679 -1;33108 -1;33150 -1;33216 -1;33294 -1;33328 -1;33366 -1;33429 -1;33507 -1;33573 -1;33\
    651 -1;33729 -1;33820 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06328 R004.1464;21817 R004.1525;22210 R004.1473;24224 R004.1501;24346 R004.1474;24778 R004.151\
    5;25895 R004.1475;26622 R004.1502;26875 R004.1476;26081 R004.1522;26301 R004.1529;26997 R004.1\
    530;27089 R004.1478;30502 R004.1516;30556 R004.1479;30995 R004.1504;31058 R004.1480;32147 R004\
    .1526;32188 R004.1489;32613 R004.1509;32679 R004.1490;33108 R004.1519;33150 R004.1491;33216 R0\
    04.1510;33294 R004.1492;33328 R004.1524;33366 R004.1493;33429 R004.1511;33507 R004.1494;33573 \
    R004.1520;33651 R004.1495;33729 R004.1512;33820 R004.1496"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06326 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-5029321) 67108864, degreeTerms% "06326 1;06\
    327 -1;24700 -1;25163 -1;24923 -1;25385 -1;27492 -1;28338 -1;27856 -1;29029 -1;28449 -1;28\
    559 -1;29100 -1;29232 -1;31390 -1;31444 -1;31747 -1;31810 -1;32147 -1;32188 -1;32613 -1;32\
    679 -1;33108 -1;33150 -1;33216 -1;33294 -1;33328 -1;33366 -1;33429 -1;33507 -1;33573 -1;33\
    651 -1;33729 -1;33820 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06327 R004.1464;24700 R004.1527;25163 R004.1481;24923 R004.1505;25385 R004.1482;27492 R004.151\
    7;28338 R004.1483;27856 R004.1506;29029 R004.1484;28449 R004.1523;28559 R004.1485;29100 R004.1\
    507;29232 R004.1486;31390 R004.1518;31444 R004.1487;31747 R004.1508;31810 R004.1488;32147 R004\
    .1526;32188 R004.1489;32613 R004.1509;32679 R004.1490;33108 R004.1519;33150 R004.1491;33216 R0\
    04.1510;33294 R004.1492;33328 R004.1524;33366 R004.1493;33429 R004.1511;33507 R004.1494;33573 \
    R004.1520;33651 R004.1495;33729 R004.1512;33820 R004.1496"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02555 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-641303) 16777216, degreeTerms% "02555 1;02557 \
    -1;06339 -1;07715 -1;09616 -1;10415 -1;10379 -1;11120 -1;13463 -1;13831 -1;12519 -1;12833 -1;1\
    2832 -1;13625 -1;14650 -1;14724 -1;14721 -1;15047 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02557 P000.0000;06339 P000.0001;09616 P003.1154;07715 P000.0003;10415 P000.0004;12519 P000.000\
    5;12832 R004.1538;12833 P000.0007;13625 P000.0008;10379 P000.0009;13463 P000.0045;11120 P000.0\
    011;13831 P000.0012;14650 P003.1155;14721 P000.0014;14724 P000.0015;15047 P000.0016"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02555 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1940101) 67108864, degreeTerms% "02555 1;0\
    2561 -1;05494 -1;07715 -1;07629 -1;10415 -1;09859 -1;11120 -1;13031 -1;13831 -1;09615 -1;1\
    2833 -1;10413 -1;13625 -1;13459 -1;14724 -1;13827 -1;15047 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02561 P000.0000;05494 P000.0029;07629 P000.0026;09615 P000.0030;10413 P000.0028;07715 P000.000\
    3;10415 P000.0004;12833 P000.0007;13625 P000.0008;09859 P000.0019;13031 P000.0020;13459 P000.0\
    023;13827 P000.0024;11120 P000.0011;13831 P000.0012;14724 P000.0015;15047 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02555 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-2628495) 67108864, degreeTerms% "02555 1;0\
    2562 -1;05493 -1;09616 -1;07629 -1;10415 -1;09857 -1;13463 -1;13031 -1;13831 -1;07712 -1;1\
    2832 -1;10413 -1;13625 -1;11116 -1;14721 -1;13827 -1;15047 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02562 P000.0035;05493 P000.0025;07629 P000.0026;07712 R004.1539;10413 P000.0028;09616 P003.115\
    4;10415 P000.0004;12832 R004.1538;13625 P000.0008;09857 P000.0018;13031 P000.0020;11116 P000.0\
    022;13827 P000.0024;13463 P000.0045;13831 P000.0012;14721 P000.0014;15047 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02555 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-984611) 67108864, degreeTerms% "02555 1;02556 \
    -1;08298 -1;10379 -1;09859 -1;11120 -1;09857 -1;13463 -1;13031 -1;13831 -1;10374 -1;14650 -1;1\
    3459 -1;14724 -1;11116 -1;14721 -1;13827 -1;15047 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02556 P000.0000;08298 P000.0017;09857 P000.0018;09859 P000.0019;13031 P000.0020;10374 P000.002\
    1;11116 P000.0022;13459 P000.0023;13827 P000.0024;10379 P000.0009;13463 P000.0045;11120 P000.0\
    011;13831 P000.0012;14650 P003.1155;14721 P000.0014;14724 P000.0015;15047 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02555 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1225137) 67108864, degreeTerms% "02555 1;0\
    2558 -1;06335 -1;12519 -1;09615 -1;12833 -1;07712 -1;12832 -1;10413 -1;13625 -1;10374 -1;1\
    4650 -1;13459 -1;14724 -1;11116 -1;14721 -1;13827 -1;15047 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02558 P000.0000;06335 P000.0032;07712 R004.1539;09615 P000.0030;10413 P000.0028;12519 P000.000\
    5;12832 R004.1538;12833 P000.0007;13625 P000.0008;10374 P000.0021;11116 P000.0022;13459 P000.0\
    023;13827 P000.0024;14650 P003.1155;14721 P000.0014;14724 P000.0015;15047 P000.0016"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06333 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-731511) 16777216, degreeTerms% "06333 1;06\
    339 -1;16569 -1;17341 -1;18663 -1;19639 -1;18730 -1;19751 -1;22989 -1;23352 -1;22220 -1;24\
    348 -1;25899 -1;26877 -1;26312 -1;27103 -1;30575 -1;31085 -1;25177 -1;25362 -1;28346 -1;29\
    003 -1;28573 -1;29254 -1;31463 -1;31837 -1;32200 -1;32698 -1;33151 -1;33295 -1;33367 -1;33\
    508 -1;33652 -1;33821 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06339 R004.1464;16569 R004.1465;17341 R004.1466;18663 R004.1467;19639 R004.1468;18730 R004.146\
    9;19751 R004.1470;22989 R004.1471;23352 R004.1472;22220 R004.1473;24348 R004.1474;25899 R004.1\
    475;26877 R004.1476;26312 R004.1477;27103 R004.1478;30575 R004.1479;31085 R004.1480;25177 R004\
    .1481;25362 R004.1533;28346 R004.1483;29003 R004.1534;28573 R004.1485;29254 R004.1486;31463 R0\
    04.1487;31837 R004.1488;32200 R004.1489;32698 R004.1490;33151 R004.1491;33295 R004.1492;33367 \
    R004.1540;33508 R004.1494;33652 R004.1495;33821 R004.1496"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07200
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07216


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06333 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-3217935) 67108864, degreeTerms% "06333 1;06\
    338 -1;16933 -1;17341 -1;19453 -1;19639 -1;19535 -1;19751 -1;23262 -1;23352 -1;24225 -1;24\
    348 -1;26624 -1;26877 -1;27005 -1;27103 -1;31001 -1;31085 -1;24886 -1;25362 -1;27813 -1;29\
    003 -1;29122 -1;29254 -1;31753 -1;31837 -1;32632 -1;32698 -1;33217 -1;33295 -1;33430 -1;33\
    508 -1;33730 -1;33821 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06338 R004.1464;16933 R004.1497;17341 R004.1466;19453 R004.1498;19639 R004.1468;19535 R004.149\
    9;19751 R004.1470;23262 R004.1500;23352 R004.1472;24225 R004.1501;24348 R004.1474;26624 R004.1\
    502;26877 R004.1476;27005 R004.1503;27103 R004.1478;31001 R004.1504;31085 R004.1480;24886 R004\
    .1505;25362 R004.1533;27813 R004.1506;29003 R004.1534;29122 R004.1507;29254 R004.1486;31753 R0\
    04.1508;31837 R004.1488;32632 R004.1509;32698 R004.1490;33217 R004.1510;33295 R004.1492;33430 \
    R004.1511;33508 R004.1494;33730 R004.1512;33821 R004.1496"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06333 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-121817) 4194304, degreeTerms% "06333 1;0633\
    7 -1;18027 -1;18663 -1;19453 -1;19639 -1;22733 -1;22989 -1;23262 -1;23352 -1;24765 -1;2589\
    9 -1;26624 -1;26877 -1;30503 -1;30575 -1;31001 -1;31085 -1;27465 -1;28346 -1;27813 -1;2900\
    3 -1;31391 -1;31463 -1;31753 -1;31837 -1;33109 -1;33151 -1;33217 -1;33295 -1;33574 -1;3365\
    2 -1;33730 -1;33821 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06337 R004.1464;18027 R004.1513;18663 R004.1467;19453 R004.1498;19639 R004.1468;22733 R004.151\
    4;22989 R004.1471;23262 R004.1500;23352 R004.1472;24765 R004.1515;25899 R004.1475;26624 R004.1\
    502;26877 R004.1476;30503 R004.1516;30575 R004.1479;31001 R004.1504;31085 R004.1480;27465 R004\
    .1517;28346 R004.1483;27813 R004.1506;29003 R004.1534;31391 R004.1518;31463 R004.1487;31753 R0\
    04.1508;31837 R004.1488;33109 R004.1519;33151 R004.1491;33217 R004.1510;33295 R004.1492;33574 \
    R004.1520;33652 R004.1495;33730 R004.1512;33821 R004.1496"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06333 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-486831) 16777216, degreeTerms% "06333 1;06336 -\
    1;18464 -1;18730 -1;19535 -1;19751 -1;22733 -1;22989 -1;23262 -1;23352 -1;26103 -1;26312 -1;27\
    005 -1;27103 -1;30503 -1;30575 -1;31001 -1;31085 -1;28463 -1;28573 -1;29122 -1;29254 -1;31391 \
    -1;31463 -1;31753 -1;31837 -1;33329 -1;33367 -1;33430 -1;33508 -1;33574 -1;33652 -1;33730 -1;3\
    3821 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06336 R004.1464;18464 R004.1521;18730 R004.1469;19535 R004.1499;19751 R004.1470;22733 R004.151\
    4;22989 R004.1471;23262 R004.1500;23352 R004.1472;26103 R004.1522;26312 R004.1477;27005 R004.1\
    503;27103 R004.1478;30503 R004.1516;30575 R004.1479;31001 R004.1504;31085 R004.1480;28463 R004\
    .1523;28573 R004.1485;29122 R004.1507;29254 R004.1486;31391 R004.1518;31463 R004.1487;31753 R0\
    04.1508;31837 R004.1488;33329 R004.1541;33367 R004.1540;33430 R004.1511;33508 R004.1494;33574 \
    R004.1520;33652 R004.1495;33730 R004.1512;33821 R004.1496"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06333 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-850699) 33554432, degreeTerms% "06333 1;06335 -\
    1;21818 -1;22220 -1;24225 -1;24348 -1;24765 -1;25899 -1;26624 -1;26877 -1;26103 -1;26312 -1;27\
    005 -1;27103 -1;30503 -1;30575 -1;31001 -1;31085 -1;32151 -1;32200 -1;32632 -1;32698 -1;33109 \
    -1;33151 -1;33217 -1;33295 -1;33329 -1;33367 -1;33430 -1;33508 -1;33574 -1;33652 -1;33730 -1;3\
    3821 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06335 R004.1464;21818 R004.1525;22220 R004.1473;24225 R004.1501;24348 R004.1474;24765 R004.151\
    5;25899 R004.1475;26624 R004.1502;26877 R004.1476;26103 R004.1522;26312 R004.1477;27005 R004.1\
    503;27103 R004.1478;30503 R004.1516;30575 R004.1479;31001 R004.1504;31085 R004.1480;32151 R004\
    .1535;32200 R004.1489;32632 R004.1509;32698 R004.1490;33109 R004.1519;33151 R004.1491;33217 R0\
    04.1510;33295 R004.1492;33329 R004.1541;33367 R004.1540;33430 R004.1511;33508 R004.1494;33574 \
    R004.1520;33652 R004.1495;33730 R004.1512;33821 R004.1496"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06333 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-594961) 16777216, degreeTerms% "06333 1;06334 -\
    1;24675 -1;25177 -1;24886 -1;25362 -1;27465 -1;28346 -1;27813 -1;29003 -1;28463 -1;28573 -1;29\
    122 -1;29254 -1;31391 -1;31463 -1;31753 -1;31837 -1;32151 -1;32200 -1;32632 -1;32698 -1;33109 \
    -1;33151 -1;33217 -1;33295 -1;33329 -1;33367 -1;33430 -1;33508 -1;33574 -1;33652 -1;33730 -1;3\
    3821 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06334 R004.1464;24675 R004.1527;25177 R004.1481;24886 R004.1505;25362 R004.1533;27465 R004.151\
    7;28346 R004.1483;27813 R004.1506;29003 R004.1534;28463 R004.1523;28573 R004.1485;29122 R004.1\
    507;29254 R004.1486;31391 R004.1518;31463 R004.1487;31753 R004.1508;31837 R004.1488;32151 R004\
    .1535;32200 R004.1489;32632 R004.1509;32698 R004.1490;33109 R004.1519;33151 R004.1491;33217 R0\
    04.1510;33295 R004.1492;33329 R004.1541;33367 R004.1540;33430 R004.1511;33508 R004.1494;33574 \
    R004.1520;33652 R004.1495;33730 R004.1512;33821 R004.1496"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02592 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-26313) 1048576, degreeTerms% "02592 1;02595 -1;\
    06346 -1;07721 -1;09649 -1;10436 -1;10365 -1;11087 -1;13470 -1;13844 -1;12532 -1;12846 -1;1285\
    7 -1;13645 -1;14657 -1;14731 -1;14774 -1;15060 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02595 P000.0000;06346 P000.0032;07721 P000.0027;09649 P000.0030;10436 P000.0028;12532 P000.000\
    5;12846 P000.0006;12857 R004.1542;13645 P000.0008;10365 P000.0021;11087 P000.0022;13470 P000.0\
    023;13844 P000.0024;14657 P003.1155;14731 P000.0014;14774 P000.0015;15060 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02592 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-29891) 33554432, degreeTerms% "02592 1;0260\
    4 -1;05508 -1;07721 -1;07641 -1;10436 -1;09810 -1;11087 -1;13039 -1;13844 -1;09634 -1;1284\
    6 -1;10455 -1;13645 -1;13506 -1;14731 -1;13882 -1;15060 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02604 P000.0000;05508 P000.0025;07641 P000.0026;07721 P000.0027;10436 P000.0028;09634 P003.115\
    4;10455 P000.0004;12846 P000.0006;13645 P000.0008;09810 P000.0018;13039 P000.0020;11087 P000.0\
    022;13844 P000.0024;13506 P000.0045;13882 P000.0012;14731 P000.0014;15060 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02592 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-37199) 33554432, degreeTerms% "02592 1;0259\
    9 -1;05528 -1;09649 -1;07641 -1;10436 -1;09878 -1;13470 -1;13039 -1;13844 -1;07744 -1;1285\
    7 -1;10455 -1;13645 -1;11157 -1;14774 -1;13882 -1;15060 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02599 P000.0000;05528 P000.0029;07641 P000.0026;09649 P000.0030;10436 P000.0028;07744 R004.154\
    3;10455 P000.0004;12857 R004.1542;13645 P000.0008;09878 P000.0019;13039 P000.0020;13470 P000.0\
    023;13844 P000.0024;11157 P000.0011;13882 P000.0012;14774 P000.0015;15060 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02592 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-261573) 16777216, degreeTerms% "02592 1;02593 -\
    1;08250 -1;10365 -1;09810 -1;11087 -1;09878 -1;13470 -1;13039 -1;13844 -1;10388 -1;14657 -1;13\
    506 -1;14731 -1;11157 -1;14774 -1;13882 -1;15060 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02593 P000.0000;08250 P000.0017;09810 P000.0018;09878 P000.0019;13039 P000.0020;10365 P000.002\
    1;11087 P000.0022;13470 P000.0023;13844 P000.0024;10388 P000.0009;13506 P000.0045;11157 P000.0\
    011;13882 P000.0012;14657 P003.1155;14731 P000.0014;14774 P000.0015;15060 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02592 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-2328271) 67108864, degreeTerms% "02592 1;02594 \
    -1;06356 -1;12532 -1;09634 -1;12846 -1;07744 -1;12857 -1;10455 -1;13645 -1;10388 -1;14657 -1;1\
    3506 -1;14731 -1;11157 -1;14774 -1;13882 -1;15060 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02594 P000.0000;06356 P000.0001;09634 P003.1154;07744 R004.1543;10455 P000.0004;12532 P000.000\
    5;12846 P000.0006;12857 R004.1542;13645 P000.0008;10388 P000.0009;13506 P000.0045;11157 P000.0\
    011;13882 P000.0012;14657 P003.1155;14731 P000.0014;14774 P000.0015;15060 P000.0016"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06340 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-7607021) 67108864, degreeTerms% "06340 1;0\
    6346 -1;16570 -1;17342 -1;18666 -1;19641 -1;18728 -1;19748 -1;22990 -1;23354 -1;22221 -1;2\
    4350 -1;25903 -1;26880 -1;26305 -1;27098 -1;30576 -1;31086 -1;25178 -1;25364 -1;28347 -1;2\
    9005 -1;28568 -1;29249 -1;31464 -1;31838 -1;32201 -1;32699 -1;33152 -1;33296 -1;33368 -1;3\
    3509 -1;33653 -1;33822 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06346 R004.1464;16570 R004.1465;17342 R004.1466;18666 R004.1467;19641 R004.1468;18728 R004.146\
    9;19748 R004.1470;22990 R004.1471;23354 R004.1472;22221 R004.1473;24350 R004.1474;25903 R004.1\
    475;26880 R004.1476;26305 R004.1477;27098 R004.1478;30576 R004.1479;31086 R004.1480;25178 R004\
    .1481;25364 R004.1533;28347 R004.1483;29005 R004.1534;28568 R004.1485;29249 R004.1486;31464 R0\
    04.1487;31838 R004.1488;32201 R004.1489;32699 R004.1490;33152 R004.1491;33296 R004.1492;33368 \
    R004.1493;33509 R004.1494;33653 R004.1495;33822 R004.1496"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06340 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2936935) 33554432, degreeTerms% "06340 1;0\
    6345 -1;16934 -1;17342 -1;19454 -1;19641 -1;19530 -1;19748 -1;23263 -1;23354 -1;24228 -1;2\
    4350 -1;26627 -1;26880 -1;27001 -1;27098 -1;31002 -1;31086 -1;24888 -1;25364 -1;27815 -1;2\
    9005 -1;29117 -1;29249 -1;31754 -1;31838 -1;32633 -1;32699 -1;33218 -1;33296 -1;33431 -1;3\
    3509 -1;33731 -1;33822 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06345 R004.1464;16934 R004.1497;17342 R004.1466;19454 R004.1498;19641 R004.1468;19530 R004.149\
    9;19748 R004.1470;23263 R004.1500;23354 R004.1472;24228 R004.1501;24350 R004.1474;26627 R004.1\
    502;26880 R004.1476;27001 R004.1530;27098 R004.1478;31002 R004.1504;31086 R004.1480;24888 R004\
    .1505;25364 R004.1533;27815 R004.1506;29005 R004.1534;29117 R004.1507;29249 R004.1486;31754 R0\
    04.1508;31838 R004.1488;32633 R004.1509;32699 R004.1490;33218 R004.1510;33296 R004.1492;33431 \
    R004.1511;33509 R004.1494;33731 R004.1512;33822 R004.1496"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06340 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-346549) 33554432, degreeTerms% "06340 1;06\
    344 -1;18033 -1;18666 -1;19454 -1;19641 -1;22734 -1;22990 -1;23263 -1;23354 -1;24772 -1;25\
    903 -1;26627 -1;26880 -1;30504 -1;30576 -1;31002 -1;31086 -1;27470 -1;28347 -1;27815 -1;29\
    005 -1;31392 -1;31464 -1;31754 -1;31838 -1;33110 -1;33152 -1;33218 -1;33296 -1;33575 -1;33\
    653 -1;33731 -1;33822 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06344 R004.1464;18033 R004.1513;18666 R004.1467;19454 R004.1498;19641 R004.1468;22734 R004.151\
    4;22990 R004.1471;23263 R004.1500;23354 R004.1472;24772 R004.1515;25903 R004.1475;26627 R004.1\
    502;26880 R004.1476;30504 R004.1516;30576 R004.1479;31002 R004.1504;31086 R004.1480;27470 R004\
    .1517;28347 R004.1483;27815 R004.1506;29005 R004.1534;31392 R004.1518;31464 R004.1487;31754 R0\
    04.1508;31838 R004.1488;33110 R004.1519;33152 R004.1491;33218 R004.1510;33296 R004.1492;33575 \
    R004.1520;33653 R004.1495;33731 R004.1512;33822 R004.1496"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06340 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-4716311) 67108864, degreeTerms% "06340 1;0\
    6343 -1;18455 -1;18728 -1;19530 -1;19748 -1;22734 -1;22990 -1;23263 -1;23354 -1;26089 -1;2\
    6305 -1;27001 -1;27098 -1;30504 -1;30576 -1;31002 -1;31086 -1;28458 -1;28568 -1;29117 -1;2\
    9249 -1;31392 -1;31464 -1;31754 -1;31838 -1;33330 -1;33368 -1;33431 -1;33509 -1;33575 -1;3\
    3653 -1;33731 -1;33822 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06343 R004.1464;18455 R004.1521;18728 R004.1469;19530 R004.1499;19748 R004.1470;22734 R004.151\
    4;22990 R004.1471;23263 R004.1500;23354 R004.1472;26089 R004.1522;26305 R004.1477;27001 R004.1\
    530;27098 R004.1478;30504 R004.1516;30576 R004.1479;31002 R004.1504;31086 R004.1480;28458 R004\
    .1523;28568 R004.1485;29117 R004.1507;29249 R004.1486;31392 R004.1518;31464 R004.1487;31754 R0\
    04.1508;31838 R004.1488;33330 R004.1524;33368 R004.1493;33431 R004.1511;33509 R004.1494;33575 \
    R004.1520;33653 R004.1495;33731 R004.1512;33822 R004.1496"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06340 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-9093239) 67108864, degreeTerms% "06340 1;0\
    6342 -1;21819 -1;22221 -1;24228 -1;24350 -1;24772 -1;25903 -1;26627 -1;26880 -1;26089 -1;2\
    6305 -1;27001 -1;27098 -1;30504 -1;30576 -1;31002 -1;31086 -1;32152 -1;32201 -1;32633 -1;3\
    2699 -1;33110 -1;33152 -1;33218 -1;33296 -1;33330 -1;33368 -1;33431 -1;33509 -1;33575 -1;3\
    3653 -1;33731 -1;33822 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06342 R004.1464;21819 R004.1525;22221 R004.1473;24228 R004.1501;24350 R004.1474;24772 R004.151\
    5;25903 R004.1475;26627 R004.1502;26880 R004.1476;26089 R004.1522;26305 R004.1477;27001 R004.1\
    530;27098 R004.1478;30504 R004.1516;30576 R004.1479;31002 R004.1504;31086 R004.1480;32152 R004\
    .1526;32201 R004.1489;32633 R004.1509;32699 R004.1490;33110 R004.1519;33152 R004.1491;33218 R0\
    04.1510;33296 R004.1492;33330 R004.1524;33368 R004.1493;33431 R004.1511;33509 R004.1494;33575 \
    R004.1520;33653 R004.1495;33731 R004.1512;33822 R004.1496"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06340 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-4349861) 67108864, degreeTerms% "06340 1;0\
    6341 -1;24676 -1;25178 -1;24888 -1;25364 -1;27470 -1;28347 -1;27815 -1;29005 -1;28458 -1;2\
    8568 -1;29117 -1;29249 -1;31392 -1;31464 -1;31754 -1;31838 -1;32152 -1;32201 -1;32633 -1;3\
    2699 -1;33110 -1;33152 -1;33218 -1;33296 -1;33330 -1;33368 -1;33431 -1;33509 -1;33575 -1;3\
    3653 -1;33731 -1;33822 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06341 R004.1464;24676 R004.1527;25178 R004.1481;24888 R004.1505;25364 R004.1533;27470 R004.151\
    7;28347 R004.1483;27815 R004.1506;29005 R004.1534;28458 R004.1523;28568 R004.1485;29117 R004.1\
    507;29249 R004.1486;31392 R004.1518;31464 R004.1487;31754 R004.1508;31838 R004.1488;32152 R004\
    .1526;32201 R004.1489;32633 R004.1509;32699 R004.1490;33110 R004.1519;33152 R004.1491;33218 R0\
    04.1510;33296 R004.1492;33330 R004.1524;33368 R004.1493;33431 R004.1511;33509 R004.1494;33575 \
    R004.1520;33653 R004.1495;33731 R004.1512;33822 R004.1496"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07216
end
end

/- ENReplay.Batches.Degree.B0113 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows07232


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02571 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-947637) 16777216, degreeTerms% "02571 1;02574 -\
    1;06353 -1;07728 -1;09642 -1;10429 -1;10386 -1;11133 -1;13477 -1;13851 -1;12525 -1;12840 -1;12\
    851 -1;13638 -1;14663 -1;14738 -1;14760 -1;15053 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02574 P000.0000;06353 P000.0032;07728 P000.0027;09642 P000.0030;10429 P000.0028;12525 P000.000\
    5;12840 P000.0006;12851 R004.1542;13638 P000.0008;10386 P000.0021;11133 P000.0022;13477 P000.0\
    023;13851 P000.0024;14663 P003.1155;14738 P000.0014;14760 P000.0015;15053 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02571 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1811063) 33554432, degreeTerms% "02571 1;02583 \
    -1;05501 -1;07728 -1;07634 -1;10429 -1;09866 -1;11133 -1;13045 -1;13851 -1;09621 -1;12840 -1;1\
    0441 -1;13638 -1;13480 -1;14738 -1;13854 -1;15053 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02583 P000.0000;05501 P000.0025;07634 P000.0026;07728 P000.0027;10429 P000.0028;09621 P003.115\
    4;10441 P000.0004;12840 P000.0006;13638 P000.0008;09866 P000.0018;13045 P000.0020;11133 P000.0\
    022;13851 P000.0024;13480 P000.0045;13854 P000.0012;14738 P000.0014;15053 P000.0016"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02571 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-3122925) 67108864, degreeTerms% "02571 1;02578 \
    -1;05521 -1;09642 -1;07634 -1;10429 -1;09892 -1;13477 -1;13045 -1;13851 -1;07731 -1;12851 -1;1\
    0441 -1;13638 -1;11136 -1;14760 -1;13854 -1;15053 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02578 P000.0000;05521 P000.0029;07634 P000.0026;09642 P000.0030;10429 P000.0028;07731 R004.154\
    3;10441 P000.0004;12851 R004.1542;13638 P000.0008;09892 P000.0019;13045 P000.0020;13477 P000.0\
    023;13851 P000.0024;11136 P000.0011;13854 P000.0012;14760 P000.0015;15053 P000.0016"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02571 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-2107663) 67108864, degreeTerms% "02571 1;02572 \
    -1;08305 -1;10386 -1;09866 -1;11133 -1;09892 -1;13477 -1;13045 -1;13851 -1;10294 -1;14663 -1;1\
    3480 -1;14738 -1;11136 -1;14760 -1;13854 -1;15053 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02572 P000.0000;08305 P000.0017;09866 P000.0018;09892 P000.0019;13045 P000.0020;10386 P000.002\
    1;11133 P000.0022;13477 P000.0023;13851 P000.0024;10294 P000.0009;13480 P000.0045;11136 P000.0\
    011;13854 P000.0012;14663 P003.1155;14738 P000.0014;14760 P000.0015;15053 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02571 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-4166429) 67108864, degreeTerms% "02571 1;02573 \
    -1;06230 -1;12525 -1;09621 -1;12840 -1;07731 -1;12851 -1;10441 -1;13638 -1;10294 -1;14663 -1;1\
    3480 -1;14738 -1;11136 -1;14760 -1;13854 -1;15053 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02573 P000.0000;06230 P000.0001;09621 P003.1154;07731 R004.1543;10441 P000.0004;12525 P000.000\
    5;12840 P000.0006;12851 R004.1542;13638 P000.0008;10294 P000.0009;13480 P000.0045;11136 P000.0\
    011;13854 P000.0012;14663 P003.1155;14738 P000.0014;14760 P000.0015;15053 P000.0016"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06347 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (81371) 16777216, degreeTerms% "06347 1;0635\
    3 -1;16571 -1;17343 -1;18667 -1;19642 -1;18731 -1;19753 -1;22991 -1;23355 -1;22213 -1;2434\
    9 -1;25902 -1;26879 -1;26308 -1;27104 -1;30577 -1;31087 -1;25179 -1;25365 -1;28348 -1;2900\
    6 -1;28574 -1;29255 -1;31465 -1;31839 -1;32202 -1;32700 -1;33153 -1;33297 -1;33369 -1;3351\
    0 -1;33654 -1;33823 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06353 R004.1464;16571 R004.1465;17343 R004.1466;18667 R004.1467;19642 R004.1468;18731 R004.146\
    9;19753 R004.1470;22991 R004.1471;23355 R004.1472;22213 R004.1473;24349 R004.1474;25902 R004.1\
    475;26879 R004.1476;26308 R004.1477;27104 R004.1478;30577 R004.1479;31087 R004.1480;25179 R004\
    .1481;25365 R004.1533;28348 R004.1483;29006 R004.1534;28574 R004.1485;29255 R004.1486;31465 R0\
    04.1487;31839 R004.1488;32202 R004.1489;32700 R004.1490;33153 R004.1491;33297 R004.1492;33369 \
    R004.1540;33510 R004.1494;33654 R004.1495;33823 R004.1496"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06347 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-628955) 33554432, degreeTerms% "06347 1;06352 -\
    1;16935 -1;17343 -1;19455 -1;19642 -1;19537 -1;19753 -1;23264 -1;23355 -1;24226 -1;24349 -1;26\
    626 -1;26879 -1;27006 -1;27104 -1;31003 -1;31087 -1;24889 -1;25365 -1;27816 -1;29006 -1;29123 \
    -1;29255 -1;31755 -1;31839 -1;32634 -1;32700 -1;33219 -1;33297 -1;33432 -1;33510 -1;33732 -1;3\
    3823 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06352 R004.1464;16935 R004.1497;17343 R004.1466;19455 R004.1498;19642 R004.1468;19537 R004.149\
    9;19753 R004.1470;23264 R004.1500;23355 R004.1472;24226 R004.1501;24349 R004.1474;26626 R004.1\
    502;26879 R004.1476;27006 R004.1530;27104 R004.1478;31003 R004.1504;31087 R004.1480;24889 R004\
    .1505;25365 R004.1533;27816 R004.1506;29006 R004.1534;29123 R004.1507;29255 R004.1486;31755 R0\
    04.1508;31839 R004.1488;32634 R004.1509;32700 R004.1490;33219 R004.1510;33297 R004.1492;33432 \
    R004.1511;33510 R004.1494;33732 R004.1512;33823 R004.1496"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06347 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-337995) 8388608, degreeTerms% "06347 1;0635\
    1 -1;18032 -1;18667 -1;19455 -1;19642 -1;22735 -1;22991 -1;23264 -1;23355 -1;24769 -1;2590\
    2 -1;26626 -1;26879 -1;30505 -1;30577 -1;31003 -1;31087 -1;27469 -1;28348 -1;27816 -1;2900\
    6 -1;31393 -1;31465 -1;31755 -1;31839 -1;33111 -1;33153 -1;33219 -1;33297 -1;33576 -1;3365\
    4 -1;33732 -1;33823 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06351 R004.1464;18032 R004.1513;18667 R004.1467;19455 R004.1498;19642 R004.1468;22735 R004.151\
    4;22991 R004.1471;23264 R004.1500;23355 R004.1472;24769 R004.1515;25902 R004.1475;26626 R004.1\
    502;26879 R004.1476;30505 R004.1516;30577 R004.1479;31003 R004.1504;31087 R004.1480;27469 R004\
    .1517;28348 R004.1483;27816 R004.1506;29006 R004.1534;31393 R004.1518;31465 R004.1487;31755 R0\
    04.1508;31839 R004.1488;33111 R004.1519;33153 R004.1491;33219 R004.1510;33297 R004.1492;33576 \
    R004.1520;33654 R004.1495;33732 R004.1512;33823 R004.1496"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06347 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-116531) 33554432, degreeTerms% "06347 1;06350 -\
    1;18465 -1;18731 -1;19537 -1;19753 -1;22735 -1;22991 -1;23264 -1;23355 -1;26101 -1;26308 -1;27\
    006 -1;27104 -1;30505 -1;30577 -1;31003 -1;31087 -1;28464 -1;28574 -1;29123 -1;29255 -1;31393 \
    -1;31465 -1;31755 -1;31839 -1;33331 -1;33369 -1;33432 -1;33510 -1;33576 -1;33654 -1;33732 -1;3\
    3823 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06350 R004.1464;18465 R004.1521;18731 R004.1469;19537 R004.1499;19753 R004.1470;22735 R004.151\
    4;22991 R004.1471;23264 R004.1500;23355 R004.1472;26101 R004.1522;26308 R004.1477;27006 R004.1\
    530;27104 R004.1478;30505 R004.1516;30577 R004.1479;31003 R004.1504;31087 R004.1480;28464 R004\
    .1523;28574 R004.1485;29123 R004.1507;29255 R004.1486;31393 R004.1518;31465 R004.1487;31755 R0\
    04.1508;31839 R004.1488;33331 R004.1541;33369 R004.1540;33432 R004.1511;33510 R004.1494;33576 \
    R004.1520;33654 R004.1495;33732 R004.1512;33823 R004.1496"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06347 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-92143) 1048576, degreeTerms% "06347 1;0634\
    9 -1;21810 -1;22213 -1;24226 -1;24349 -1;24769 -1;25902 -1;26626 -1;26879 -1;26101 -1;2630\
    8 -1;27006 -1;27104 -1;30505 -1;30577 -1;31003 -1;31087 -1;32133 -1;32202 -1;32634 -1;3270\
    0 -1;33111 -1;33153 -1;33219 -1;33297 -1;33331 -1;33369 -1;33432 -1;33510 -1;33576 -1;3365\
    4 -1;33732 -1;33823 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06349 R004.1464;21810 R004.1537;22213 R004.1473;24226 R004.1501;24349 R004.1474;24769 R004.151\
    5;25902 R004.1475;26626 R004.1502;26879 R004.1476;26101 R004.1522;26308 R004.1477;27006 R004.1\
    530;27104 R004.1478;30505 R004.1516;30577 R004.1479;31003 R004.1504;31087 R004.1480;32133 R004\
    .1535;32202 R004.1489;32634 R004.1509;32700 R004.1490;33111 R004.1519;33153 R004.1491;33219 R0\
    04.1510;33297 R004.1492;33331 R004.1541;33369 R004.1540;33432 R004.1511;33510 R004.1494;33576 \
    R004.1520;33654 R004.1495;33732 R004.1512;33823 R004.1496"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06347 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-183863) 67108864, degreeTerms% "06347 1;06\
    348 -1;24677 -1;25179 -1;24889 -1;25365 -1;27469 -1;28348 -1;27816 -1;29006 -1;28464 -1;28\
    574 -1;29123 -1;29255 -1;31393 -1;31465 -1;31755 -1;31839 -1;32133 -1;32202 -1;32634 -1;32\
    700 -1;33111 -1;33153 -1;33219 -1;33297 -1;33331 -1;33369 -1;33432 -1;33510 -1;33576 -1;33\
    654 -1;33732 -1;33823 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06348 R004.1464;24677 R004.1527;25179 R004.1481;24889 R004.1505;25365 R004.1533;27469 R004.151\
    7;28348 R004.1483;27816 R004.1506;29006 R004.1534;28464 R004.1523;28574 R004.1485;29123 R004.1\
    507;29255 R004.1486;31393 R004.1518;31465 R004.1487;31755 R004.1508;31839 R004.1488;32133 R004\
    .1535;32202 R004.1489;32634 R004.1509;32700 R004.1490;33111 R004.1519;33153 R004.1491;33219 R0\
    04.1510;33297 R004.1492;33331 R004.1541;33369 R004.1540;33432 R004.1511;33510 R004.1494;33576 \
    R004.1520;33654 R004.1495;33732 R004.1512;33823 R004.1496"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02589 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1733509) 67108864, degreeTerms% "02589 1;0\
    2591 -1;06360 -1;07747 -1;09635 -1;10457 -1;10391 -1;11161 -1;13510 -1;13886 -1;12531 -1;1\
    2858 -1;12845 -1;13644 -1;14655 -1;14777 -1;14728 -1;15059 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02591 P000.0000;06360 P000.0001;09635 P003.1154;07747 P000.0003;10457 P000.0004;12531 P000.000\
    5;12845 R004.1538;12858 P000.0007;13644 P000.0008;10391 P000.0009;13510 P000.0045;11161 P000.0\
    011;13886 P000.0012;14655 P000.0033;14728 P000.0014;14777 P000.0015;15059 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02589 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1338617) 67108864, degreeTerms% "02589 1;0\
    2598 -1;05529 -1;07747 -1;07640 -1;10457 -1;09880 -1;11161 -1;13035 -1;13886 -1;09648 -1;1\
    2858 -1;10434 -1;13644 -1;13466 -1;14777 -1;13840 -1;15059 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02598 P000.0000;05529 P000.0029;07640 P000.0026;09648 P000.0030;10434 P000.0028;07747 P000.000\
    3;10457 P000.0004;12858 P000.0007;13644 P000.0008;09880 P000.0019;13035 P000.0020;13466 P000.0\
    023;13840 P000.0024;11161 P000.0011;13886 P000.0012;14777 P000.0015;15059 P000.0016"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02589 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1007975) 67108864, degreeTerms% "02589 1;0\
    2603 -1;05507 -1;09635 -1;07640 -1;10457 -1;09808 -1;13510 -1;13035 -1;13886 -1;07718 -1;1\
    2845 -1;10434 -1;13644 -1;11083 -1;14728 -1;13840 -1;15059 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02603 P000.0000;05507 P000.0025;07640 P000.0026;07718 R004.1539;10434 P000.0028;09635 P003.115\
    4;10457 P000.0004;12845 R004.1538;13644 P000.0008;09808 P000.0018;13035 P000.0020;11083 P000.0\
    022;13840 P000.0024;13510 P000.0045;13886 P000.0012;14728 P000.0014;15059 P000.0016"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02589 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-2431593) 67108864, degreeTerms% "02589 1;0\
    2590 -1;08248 -1;10391 -1;09880 -1;11161 -1;09808 -1;13510 -1;13035 -1;13886 -1;10360 -1;1\
    4655 -1;13466 -1;14777 -1;11083 -1;14728 -1;13840 -1;15059 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02590 P000.0000;08248 P000.0017;09808 P000.0018;09880 P000.0019;13035 P000.0020;10360 P000.002\
    1;11083 P000.0022;13466 P000.0023;13840 P000.0024;10391 P000.0009;13510 P000.0045;11161 P000.0\
    011;13886 P000.0012;14655 P000.0033;14728 P000.0014;14777 P000.0015;15059 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02589 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-301075) 8388608, degreeTerms% "02589 1;02594 -\
    1;06342 -1;12531 -1;09648 -1;12858 -1;07718 -1;12845 -1;10434 -1;13644 -1;10360 -1;14655 -1;13\
    466 -1;14777 -1;11083 -1;14728 -1;13840 -1;15059 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02594 P000.0000;06342 P000.0032;07718 R004.1539;09648 P000.0030;10434 P000.0028;12531 P000.000\
    5;12845 R004.1538;12858 P000.0007;13644 P000.0008;10360 P000.0021;11083 P000.0022;13466 P000.0\
    023;13840 P000.0024;14655 P000.0033;14728 P000.0014;14777 P000.0015;15059 P000.0016"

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

end EN.Certificate.ReplayDegreeRows.Rows07232
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07248


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06354 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1761563) 16777216, degreeTerms% "06354 1;06\
    360 -1;16572 -1;17344 -1;18664 -1;19644 -1;18732 -1;19754 -1;22992 -1;23357 -1;22222 -1;24\
    351 -1;25901 -1;26882 -1;26313 -1;27107 -1;30578 -1;31088 -1;25181 -1;25370 -1;28351 -1;29\
    012 -1;28577 -1;29258 -1;31466 -1;31840 -1;32203 -1;32701 -1;33154 -1;33298 -1;33370 -1;33\
    511 -1;33655 -1;33824 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06360 R004.1464;16572 R004.1465;17344 R004.1466;18664 R004.1467;19644 R004.1468;18732 R004.146\
    9;19754 R004.1470;22992 R004.1471;23357 R004.1472;22222 R004.1473;24351 R004.1474;25901 R004.1\
    475;26882 R004.1476;26313 R004.1477;27107 R004.1478;30578 R004.1479;31088 R004.1480;25181 R004\
    .1481;25370 R004.1533;28351 R004.1483;29012 R004.1534;28577 R004.1485;29258 R004.1486;31466 R0\
    04.1487;31840 R004.1488;32203 R004.1489;32701 R004.1490;33154 R004.1491;33298 R004.1492;33370 \
    R004.1540;33511 R004.1494;33655 R004.1495;33824 R004.1496"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06354 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1613885) 33554432, degreeTerms% "06354 1;06\
    359 -1;16940 -1;17344 -1;19456 -1;19644 -1;19538 -1;19754 -1;23265 -1;23357 -1;24229 -1;24\
    351 -1;26629 -1;26882 -1;27009 -1;27107 -1;31007 -1;31088 -1;24893 -1;25370 -1;27821 -1;29\
    012 -1;29126 -1;29258 -1;31759 -1;31840 -1;32635 -1;32701 -1;33220 -1;33298 -1;33433 -1;33\
    511 -1;33733 -1;33824 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06359 R004.1464;16940 R004.1497;17344 R004.1466;19456 R004.1498;19644 R004.1468;19538 R004.149\
    9;19754 R004.1470;23265 R004.1500;23357 R004.1472;24229 R004.1501;24351 R004.1474;26629 R004.1\
    502;26882 R004.1476;27009 R004.1503;27107 R004.1478;31007 R004.1504;31088 R004.1480;24893 R004\
    .1505;25370 R004.1533;27821 R004.1506;29012 R004.1534;29126 R004.1507;29258 R004.1486;31759 R0\
    04.1508;31840 R004.1488;32635 R004.1509;32701 R004.1490;33220 R004.1510;33298 R004.1492;33433 \
    R004.1511;33511 R004.1494;33733 R004.1512;33824 R004.1496"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06354 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-3417827) 67108864, degreeTerms% "06354 1;06\
    358 -1;18028 -1;18664 -1;19456 -1;19644 -1;22736 -1;22992 -1;23265 -1;23357 -1;24766 -1;25\
    901 -1;26629 -1;26882 -1;30509 -1;30578 -1;31007 -1;31088 -1;27468 -1;28351 -1;27821 -1;29\
    012 -1;31397 -1;31466 -1;31759 -1;31840 -1;33112 -1;33154 -1;33220 -1;33298 -1;33577 -1;33\
    655 -1;33733 -1;33824 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06358 R004.1464;18028 R004.1513;18664 R004.1467;19456 R004.1498;19644 R004.1468;22736 R004.151\
    4;22992 R004.1471;23265 R004.1500;23357 R004.1472;24766 R004.1515;25901 R004.1475;26629 R004.1\
    502;26882 R004.1476;30509 R004.1516;30578 R004.1479;31007 R004.1504;31088 R004.1480;27468 R004\
    .1517;28351 R004.1483;27821 R004.1506;29012 R004.1534;31397 R004.1518;31466 R004.1487;31759 R0\
    04.1508;31840 R004.1488;33112 R004.1519;33154 R004.1491;33220 R004.1510;33298 R004.1492;33577 \
    R004.1520;33655 R004.1495;33733 R004.1512;33824 R004.1496"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06354 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-111441) 4194304, degreeTerms% "06354 1;0635\
    7 -1;18459 -1;18732 -1;19538 -1;19754 -1;22736 -1;22992 -1;23265 -1;23357 -1;26098 -1;2631\
    3 -1;27009 -1;27107 -1;30509 -1;30578 -1;31007 -1;31088 -1;28467 -1;28577 -1;29126 -1;2925\
    8 -1;31397 -1;31466 -1;31759 -1;31840 -1;33332 -1;33370 -1;33433 -1;33511 -1;33577 -1;3365\
    5 -1;33733 -1;33824 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06357 R004.1464;18459 R004.1521;18732 R004.1469;19538 R004.1499;19754 R004.1470;22736 R004.151\
    4;22992 R004.1471;23265 R004.1500;23357 R004.1472;26098 R004.1522;26313 R004.1477;27009 R004.1\
    503;27107 R004.1478;30509 R004.1516;30578 R004.1479;31007 R004.1504;31088 R004.1480;28467 R004\
    .1523;28577 R004.1485;29126 R004.1507;29258 R004.1486;31397 R004.1518;31466 R004.1487;31759 R0\
    04.1508;31840 R004.1488;33332 R004.1541;33370 R004.1540;33433 R004.1511;33511 R004.1494;33577 \
    R004.1520;33655 R004.1495;33733 R004.1512;33824 R004.1496"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06354 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-817965) 33554432, degreeTerms% "06354 1;06356 -\
    1;21819 -1;22222 -1;24229 -1;24351 -1;24766 -1;25901 -1;26629 -1;26882 -1;26098 -1;26313 -1;27\
    009 -1;27107 -1;30509 -1;30578 -1;31007 -1;31088 -1;32152 -1;32203 -1;32635 -1;32701 -1;33112 \
    -1;33154 -1;33220 -1;33298 -1;33332 -1;33370 -1;33433 -1;33511 -1;33577 -1;33655 -1;33733 -1;3\
    3824 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06356 R004.1464;21819 R004.1537;22222 R004.1473;24229 R004.1501;24351 R004.1474;24766 R004.151\
    5;25901 R004.1475;26629 R004.1502;26882 R004.1476;26098 R004.1522;26313 R004.1477;27009 R004.1\
    503;27107 R004.1478;30509 R004.1516;30578 R004.1479;31007 R004.1504;31088 R004.1480;32152 R004\
    .1535;32203 R004.1489;32635 R004.1509;32701 R004.1490;33112 R004.1519;33154 R004.1491;33220 R0\
    04.1510;33298 R004.1492;33332 R004.1541;33370 R004.1540;33433 R004.1511;33511 R004.1494;33577 \
    R004.1520;33655 R004.1495;33733 R004.1512;33824 R004.1496"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06354 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-404123) 67108864, degreeTerms% "06354 1;06355 -\
    1;24682 -1;25181 -1;24893 -1;25370 -1;27468 -1;28351 -1;27821 -1;29012 -1;28467 -1;28577 -1;29\
    126 -1;29258 -1;31397 -1;31466 -1;31759 -1;31840 -1;32152 -1;32203 -1;32635 -1;32701 -1;33112 \
    -1;33154 -1;33220 -1;33298 -1;33332 -1;33370 -1;33433 -1;33511 -1;33577 -1;33655 -1;33733 -1;3\
    3824 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06355 R004.1464;24682 R004.1527;25181 R004.1481;24893 R004.1505;25370 R004.1533;27468 R004.151\
    7;28351 R004.1483;27821 R004.1506;29012 R004.1534;28467 R004.1523;28577 R004.1485;29126 R004.1\
    507;29258 R004.1486;31397 R004.1518;31466 R004.1487;31759 R004.1508;31840 R004.1488;32152 R004\
    .1535;32203 R004.1489;32635 R004.1509;32701 R004.1490;33112 R004.1519;33154 R004.1491;33220 R0\
    04.1510;33298 R004.1492;33332 R004.1541;33370 R004.1540;33433 R004.1511;33511 R004.1494;33577 \
    R004.1520;33655 R004.1495;33733 R004.1512;33824 R004.1496"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02723 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2646671) 67108864, degreeTerms% "02723 1;02726 \
    -1;06367 -1;07753 -1;09736 -1;10583 -1;10358 -1;11080 -1;13524 -1;13899 -1;12570 -1;12932 -1;1\
    2987 -1;13772 -1;14653 -1;14784 -1;14871 -1;15105 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02726 P000.0000;06367 P000.0032;07753 P000.0027;09736 P000.0030;10583 P000.0028;12570 P000.000\
    5;12932 P000.0006;12987 R004.1542;13772 P000.0008;10358 P000.0021;11080 P000.0022;13524 P000.0\
    023;13899 P000.0024;14653 P000.0044;14784 P000.0014;14871 P000.0031;15105 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02723 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (262513) 67108864, degreeTerms% "02723 1;0273\
    5 -1;05585 -1;07753 -1;07682 -1;10583 -1;09803 -1;11080 -1;13060 -1;13899 -1;09669 -1;1293\
    2 -1;10686 -1;13772 -1;13600 -1;14784 -1;14039 -1;15105 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02735 P000.0000;05585 P000.0025;07682 P000.0026;07753 P000.0027;10583 P000.0028;09669 P000.000\
    2;10686 P000.0004;12932 P000.0006;13772 P000.0008;09803 P000.0018;13060 P000.0020;11080 P000.0\
    022;13899 P000.0024;13600 P000.0010;14039 P000.0012;14784 P000.0014;15105 P000.0016"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02723 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (1463949) 67108864, degreeTerms% "02723 1;02730 -\
    1;05668 -1;09736 -1;07682 -1;10583 -1;09983 -1;13524 -1;13060 -1;13899 -1;07862 -1;12987 -1;10\
    686 -1;13772 -1;11244 -1;14871 -1;14039 -1;15105 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02730 P000.0000;05668 P000.0029;07682 P000.0026;09736 P000.0030;10583 P000.0028;07862 R004.154\
    3;10686 P000.0004;12987 R004.1542;13772 P000.0008;09983 P000.0019;13060 P000.0020;13524 P000.0\
    023;13899 P000.0024;11244 P000.0011;14039 P000.0012;14871 P000.0031;15105 P000.0016"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02723 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-87347) 16777216, degreeTerms% "02723 1;0272\
    4 -1;08231 -1;10358 -1;09803 -1;11080 -1;09983 -1;13524 -1;13060 -1;13899 -1;10375 -1;1465\
    3 -1;13600 -1;14784 -1;11244 -1;14871 -1;14039 -1;15105 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02724 P000.0000;08231 P000.0017;09803 P000.0018;09983 P000.0019;13060 P000.0020;10358 P000.002\
    1;11080 P000.0022;13524 P000.0023;13899 P000.0024;10375 P000.0034;13600 P000.0010;11244 P000.0\
    011;14039 P000.0012;14653 P000.0044;14784 P000.0014;14871 P000.0031;15105 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02723 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-916925) 33554432, degreeTerms% "02723 1;02725 \
    -1;06398 -1;12570 -1;09669 -1;12932 -1;07862 -1;12987 -1;10686 -1;13772 -1;10375 -1;14653 -1;1\
    3600 -1;14784 -1;11244 -1;14871 -1;14039 -1;15105 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02725 P000.0000;06398 P000.0001;09669 P000.0002;07862 R004.1543;10686 P000.0004;12570 P000.000\
    5;12932 P000.0006;12987 R004.1542;13772 P000.0008;10375 P000.0034;13600 P000.0010;11244 P000.0\
    011;14039 P000.0012;14653 P000.0044;14784 P000.0014;14871 P000.0031;15105 P000.0016"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06361 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-473503) 67108864, degreeTerms% "06361 1;06\
    367 -1;16573 -1;17345 -1;18675 -1;19650 -1;18727 -1;19747 -1;22995 -1;23359 -1;22223 -1;24\
    358 -1;25917 -1;26895 -1;26303 -1;27097 -1;30579 -1;31089 -1;25182 -1;25380 -1;28352 -1;29\
    023 -1;28567 -1;29248 -1;31467 -1;31841 -1;32204 -1;32702 -1;33155 -1;33299 -1;33367 -1;33\
    512 -1;33656 -1;33825 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06367 R004.1464;16573 R004.1465;17345 R004.1466;18675 R004.1467;19650 R004.1468;18727 R004.146\
    9;19747 R004.1470;22995 R004.1471;23359 R004.1472;22223 R004.1473;24358 R004.1474;25917 R004.1\
    475;26895 R004.1476;26303 R004.1477;27097 R004.1478;30579 R004.1479;31089 R004.1480;25182 R004\
    .1481;25380 R004.1533;28352 R004.1483;29023 R004.1534;28567 R004.1485;29248 R004.1486;31467 R0\
    04.1487;31841 R004.1488;32204 R004.1489;32702 R004.1490;33155 R004.1491;33299 R004.1492;33367 \
    R004.1493;33512 R004.1494;33656 R004.1495;33825 R004.1496"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06361 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (641631) 33554432, degreeTerms% "06361 1;06366 -\
    1;16941 -1;17345 -1;19457 -1;19650 -1;19529 -1;19747 -1;23267 -1;23359 -1;24231 -1;24358 -1;26\
    642 -1;26895 -1;26998 -1;27097 -1;31008 -1;31089 -1;24903 -1;25380 -1;27832 -1;29023 -1;29116 \
    -1;29248 -1;31760 -1;31841 -1;32636 -1;32702 -1;33221 -1;33299 -1;33434 -1;33512 -1;33734 -1;3\
    3825 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06366 R004.1464;16941 R004.1497;17345 R004.1466;19457 R004.1498;19650 R004.1468;19529 R004.149\
    9;19747 R004.1470;23267 R004.1500;23359 R004.1472;24231 R004.1536;24358 R004.1474;26642 R004.1\
    502;26895 R004.1476;26998 R004.1530;27097 R004.1478;31008 R004.1504;31089 R004.1480;24903 R004\
    .1505;25380 R004.1533;27832 R004.1506;29023 R004.1534;29116 R004.1507;29248 R004.1486;31760 R0\
    04.1508;31841 R004.1488;32636 R004.1509;32702 R004.1490;33221 R004.1510;33299 R004.1492;33434 \
    R004.1511;33512 R004.1494;33734 R004.1512;33825 R004.1496"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06361 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (37499) 4194304, degreeTerms% "06361 1;0636\
    5 -1;18054 -1;18675 -1;19457 -1;19650 -1;22739 -1;22995 -1;23267 -1;23359 -1;24800 -1;2591\
    7 -1;26642 -1;26895 -1;30510 -1;30579 -1;31008 -1;31089 -1;27500 -1;28352 -1;27832 -1;2902\
    3 -1;31398 -1;31467 -1;31760 -1;31841 -1;33113 -1;33155 -1;33221 -1;33299 -1;33578 -1;3365\
    6 -1;33734 -1;33825 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06365 R004.1464;18054 R004.1513;18675 R004.1467;19457 R004.1498;19650 R004.1468;22739 R004.151\
    4;22995 R004.1471;23267 R004.1500;23359 R004.1472;24800 R004.1515;25917 R004.1475;26642 R004.1\
    502;26895 R004.1476;30510 R004.1516;30579 R004.1479;31008 R004.1504;31089 R004.1480;27500 R004\
    .1517;28352 R004.1483;27832 R004.1506;29023 R004.1534;31398 R004.1518;31467 R004.1487;31760 R0\
    04.1508;31841 R004.1488;33113 R004.1519;33155 R004.1491;33221 R004.1510;33299 R004.1492;33578 \
    R004.1520;33656 R004.1495;33734 R004.1512;33825 R004.1496"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06361 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1006271) 33554432, degreeTerms% "06361 1;0\
    6364 -1;18452 -1;18727 -1;19529 -1;19747 -1;22739 -1;22995 -1;23267 -1;23359 -1;26085 -1;2\
    6303 -1;26998 -1;27097 -1;30510 -1;30579 -1;31008 -1;31089 -1;28457 -1;28567 -1;29116 -1;2\
    9248 -1;31398 -1;31467 -1;31760 -1;31841 -1;33329 -1;33367 -1;33434 -1;33512 -1;33578 -1;3\
    3656 -1;33734 -1;33825 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06364 R004.1464;18452 R004.1521;18727 R004.1469;19529 R004.1499;19747 R004.1470;22739 R004.151\
    4;22995 R004.1471;23267 R004.1500;23359 R004.1472;26085 R004.1522;26303 R004.1477;26998 R004.1\
    530;27097 R004.1478;30510 R004.1516;30579 R004.1479;31008 R004.1504;31089 R004.1480;28457 R004\
    .1523;28567 R004.1485;29116 R004.1507;29248 R004.1486;31398 R004.1518;31467 R004.1487;31760 R0\
    04.1508;31841 R004.1488;33329 R004.1524;33367 R004.1493;33434 R004.1511;33512 R004.1494;33578 \
    R004.1520;33656 R004.1495;33734 R004.1512;33825 R004.1496"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06361 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-75741) 8388608, degreeTerms% "06361 1;0636\
    3 -1;21820 -1;22223 -1;24231 -1;24358 -1;24800 -1;25917 -1;26642 -1;26895 -1;26085 -1;2630\
    3 -1;26998 -1;27097 -1;30510 -1;30579 -1;31008 -1;31089 -1;32153 -1;32204 -1;32636 -1;3270\
    2 -1;33113 -1;33155 -1;33221 -1;33299 -1;33329 -1;33367 -1;33434 -1;33512 -1;33578 -1;3365\
    6 -1;33734 -1;33825 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06363 R004.1464;21820 R004.1525;22223 R004.1473;24231 R004.1536;24358 R004.1474;24800 R004.151\
    5;25917 R004.1475;26642 R004.1502;26895 R004.1476;26085 R004.1522;26303 R004.1477;26998 R004.1\
    530;27097 R004.1478;30510 R004.1516;30579 R004.1479;31008 R004.1504;31089 R004.1480;32153 R004\
    .1526;32204 R004.1489;32636 R004.1509;32702 R004.1490;33113 R004.1519;33155 R004.1491;33221 R0\
    04.1510;33299 R004.1492;33329 R004.1524;33367 R004.1493;33434 R004.1511;33512 R004.1494;33578 \
    R004.1520;33656 R004.1495;33734 R004.1512;33825 R004.1496"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07248
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07264


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06361 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-5229011) 67108864, degreeTerms% "06361 1;06\
    362 -1;24683 -1;25182 -1;24903 -1;25380 -1;27500 -1;28352 -1;27832 -1;29023 -1;28457 -1;28\
    567 -1;29116 -1;29248 -1;31398 -1;31467 -1;31760 -1;31841 -1;32153 -1;32204 -1;32636 -1;32\
    702 -1;33113 -1;33155 -1;33221 -1;33299 -1;33329 -1;33367 -1;33434 -1;33512 -1;33578 -1;33\
    656 -1;33734 -1;33825 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06362 R004.1464;24683 R004.1527;25182 R004.1481;24903 R004.1505;25380 R004.1533;27500 R004.151\
    7;28352 R004.1483;27832 R004.1506;29023 R004.1534;28457 R004.1523;28567 R004.1485;29116 R004.1\
    507;29248 R004.1486;31398 R004.1518;31467 R004.1487;31760 R004.1508;31841 R004.1488;32153 R004\
    .1526;32204 R004.1489;32636 R004.1509;32702 R004.1490;33113 R004.1519;33155 R004.1491;33221 R0\
    04.1510;33299 R004.1492;33329 R004.1524;33367 R004.1493;33434 R004.1511;33512 R004.1494;33578 \
    R004.1520;33656 R004.1495;33734 R004.1512;33825 R004.1496"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02647 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1177359) 67108864, degreeTerms% "02647 1;02650 \
    -1;06374 -1;07760 -1;09717 -1;10541 -1;10372 -1;11093 -1;13531 -1;13905 -1;12553 -1;12891 -1;1\
    2968 -1;13732 -1;14664 -1;14791 -1;14864 -1;15079 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02650 P000.0000;06374 P000.0032;07760 P000.0027;09717 P000.0030;10541 P000.0028;12553 P000.000\
    5;12891 P000.0006;12968 R004.1542;13732 P000.0008;10372 P000.0021;11093 P000.0022;13531 P000.0\
    023;13905 P000.0024;14664 P000.0033;14791 P000.0014;14864 P000.0031;15079 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02647 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1823155) 67108864, degreeTerms% "02647 1;02659 \
    -1;05550 -1;07760 -1;07658 -1;10541 -1;09817 -1;11093 -1;13073 -1;13905 -1;09627 -1;12891 -1;1\
    0637 -1;13732 -1;13499 -1;14791 -1;13993 -1;15079 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02659 P000.0000;05550 P000.0025;07658 P000.0026;07760 P000.0027;10541 P000.0028;09627 P000.000\
    2;10637 P000.0004;12891 P000.0006;13732 P000.0008;09817 P000.0018;13073 P000.0020;11093 P000.0\
    022;13905 P000.0024;13499 P000.0010;13993 P000.0012;14791 P000.0014;15079 P000.0016"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02647 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1135189) 33554432, degreeTerms% "02647 1;02654 \
    -1;05654 -1;09717 -1;07658 -1;10541 -1;09997 -1;13531 -1;13073 -1;13905 -1;07836 -1;12968 -1;1\
    0637 -1;13732 -1;11217 -1;14864 -1;13993 -1;15079 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02654 P000.0000;05654 P000.0029;07658 P000.0026;09717 P000.0030;10541 P000.0028;07836 R004.154\
    3;10637 P000.0004;12968 R004.1542;13732 P000.0008;09997 P000.0019;13073 P000.0020;13531 P000.0\
    023;13905 P000.0024;11217 P000.0011;13993 P000.0012;14864 P000.0031;15079 P000.0016"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02647 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (102633) 67108864, degreeTerms% "02647 1;0264\
    8 -1;08257 -1;10372 -1;09817 -1;11093 -1;09997 -1;13531 -1;13073 -1;13905 -1;10295 -1;1466\
    4 -1;13499 -1;14791 -1;11217 -1;14864 -1;13993 -1;15079 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02648 P000.0000;08257 P000.0017;09817 P000.0018;09997 P000.0019;13073 P000.0020;10372 P000.002\
    1;11093 P000.0022;13531 P000.0023;13905 P000.0024;10295 P000.0034;13499 P000.0010;11217 P000.0\
    011;13993 P000.0012;14664 P000.0033;14791 P000.0014;14864 P000.0031;15079 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02647 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-40501) 8388608, degreeTerms% "02647 1;02649 -1;\
    06251 -1;12553 -1;09627 -1;12891 -1;07836 -1;12968 -1;10637 -1;13732 -1;10295 -1;14664 -1;1349\
    9 -1;14791 -1;11217 -1;14864 -1;13993 -1;15079 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02649 P000.0000;06251 P000.0001;09627 P000.0002;07836 R004.1543;10637 P000.0004;12553 P000.000\
    5;12891 P000.0006;12968 R004.1542;13732 P000.0008;10295 P000.0034;13499 P000.0010;11217 P000.0\
    011;13993 P000.0012;14664 P000.0033;14791 P000.0014;14864 P000.0031;15079 P000.0016"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06368 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2577035) 67108864, degreeTerms% "06368 1;06\
    374 -1;16574 -1;17346 -1;18676 -1;19651 -1;18729 -1;19749 -1;22996 -1;23360 -1;22214 -1;24\
    355 -1;25915 -1;26891 -1;26304 -1;27099 -1;30580 -1;31090 -1;25183 -1;25381 -1;28353 -1;29\
    024 -1;28569 -1;29250 -1;31468 -1;31842 -1;32205 -1;32703 -1;33156 -1;33300 -1;33369 -1;33\
    513 -1;33657 -1;33826 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06374 R004.1464;16574 R004.1465;17346 R004.1466;18676 R004.1467;19651 R004.1468;18729 R004.146\
    9;19749 R004.1470;22996 R004.1471;23360 R004.1472;22214 R004.1473;24355 R004.1474;25915 R004.1\
    475;26891 R004.1476;26304 R004.1477;27099 R004.1478;30580 R004.1479;31090 R004.1480;25183 R004\
    .1481;25381 R004.1533;28353 R004.1483;29024 R004.1534;28569 R004.1485;29250 R004.1486;31468 R0\
    04.1487;31842 R004.1488;32205 R004.1489;32703 R004.1490;33156 R004.1491;33300 R004.1492;33369 \
    R004.1493;33513 R004.1494;33657 R004.1495;33826 R004.1496"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06368 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (5105727) 67108864, degreeTerms% "06368 1;06373 -\
    1;16942 -1;17346 -1;19459 -1;19651 -1;19532 -1;19749 -1;23269 -1;23360 -1;24227 -1;24355 -1;26\
    638 -1;26891 -1;27000 -1;27099 -1;31009 -1;31090 -1;24904 -1;25381 -1;27833 -1;29024 -1;29118 \
    -1;29250 -1;31761 -1;31842 -1;32637 -1;32703 -1;33222 -1;33300 -1;33435 -1;33513 -1;33735 -1;3\
    3826 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06373 R004.1464;16942 R004.1497;17346 R004.1466;19459 R004.1498;19651 R004.1468;19532 R004.149\
    9;19749 R004.1470;23269 R004.1500;23360 R004.1472;24227 R004.1536;24355 R004.1474;26638 R004.1\
    502;26891 R004.1476;27000 R004.1530;27099 R004.1478;31009 R004.1504;31090 R004.1480;24904 R004\
    .1505;25381 R004.1533;27833 R004.1506;29024 R004.1534;29118 R004.1507;29250 R004.1486;31761 R0\
    04.1508;31842 R004.1488;32637 R004.1509;32703 R004.1490;33222 R004.1510;33300 R004.1492;33435 \
    R004.1511;33513 R004.1494;33735 R004.1512;33826 R004.1496"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06368 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-121543) 2097152, degreeTerms% "06368 1;0637\
    2 -1;18053 -1;18676 -1;19459 -1;19651 -1;22740 -1;22996 -1;23269 -1;23360 -1;24794 -1;2591\
    5 -1;26638 -1;26891 -1;30511 -1;30580 -1;31009 -1;31090 -1;27496 -1;28353 -1;27833 -1;2902\
    4 -1;31399 -1;31468 -1;31761 -1;31842 -1;33114 -1;33156 -1;33222 -1;33300 -1;33579 -1;3365\
    7 -1;33735 -1;33826 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06372 R004.1464;18053 R004.1513;18676 R004.1467;19459 R004.1498;19651 R004.1468;22740 R004.151\
    4;22996 R004.1471;23269 R004.1500;23360 R004.1472;24794 R004.1515;25915 R004.1475;26638 R004.1\
    502;26891 R004.1476;30511 R004.1516;30580 R004.1479;31009 R004.1504;31090 R004.1480;27496 R004\
    .1517;28353 R004.1483;27833 R004.1506;29024 R004.1534;31399 R004.1518;31468 R004.1487;31761 R0\
    04.1508;31842 R004.1488;33114 R004.1519;33156 R004.1491;33222 R004.1510;33300 R004.1492;33579 \
    R004.1520;33657 R004.1495;33735 R004.1512;33826 R004.1496"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06368 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (1813) 262144, degreeTerms% "06368 1;06371 -1;184\
    56 -1;18729 -1;19532 -1;19749 -1;22740 -1;22996 -1;23269 -1;23360 -1;26088 -1;26304 -1;27000 -\
    1;27099 -1;30511 -1;30580 -1;31009 -1;31090 -1;28459 -1;28569 -1;29118 -1;29250 -1;31399 -1;31\
    468 -1;31761 -1;31842 -1;33331 -1;33369 -1;33435 -1;33513 -1;33579 -1;33657 -1;33735 -1;33826 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06371 R004.1464;18456 R004.1521;18729 R004.1469;19532 R004.1499;19749 R004.1470;22740 R004.151\
    4;22996 R004.1471;23269 R004.1500;23360 R004.1472;26088 R004.1522;26304 R004.1477;27000 R004.1\
    530;27099 R004.1478;30511 R004.1516;30580 R004.1479;31009 R004.1504;31090 R004.1480;28459 R004\
    .1523;28569 R004.1485;29118 R004.1507;29250 R004.1486;31399 R004.1518;31468 R004.1487;31761 R0\
    04.1508;31842 R004.1488;33331 R004.1524;33369 R004.1493;33435 R004.1511;33513 R004.1494;33579 \
    R004.1520;33657 R004.1495;33735 R004.1512;33826 R004.1496"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06368 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-4091795) 67108864, degreeTerms% "06368 1;0\
    6370 -1;21812 -1;22214 -1;24227 -1;24355 -1;24794 -1;25915 -1;26638 -1;26891 -1;26088 -1;2\
    6304 -1;27000 -1;27099 -1;30511 -1;30580 -1;31009 -1;31090 -1;32136 -1;32205 -1;32637 -1;3\
    2703 -1;33114 -1;33156 -1;33222 -1;33300 -1;33331 -1;33369 -1;33435 -1;33513 -1;33579 -1;3\
    3657 -1;33735 -1;33826 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06370 R004.1464;21812 R004.1537;22214 R004.1473;24227 R004.1536;24355 R004.1474;24794 R004.151\
    5;25915 R004.1475;26638 R004.1502;26891 R004.1476;26088 R004.1522;26304 R004.1477;27000 R004.1\
    530;27099 R004.1478;30511 R004.1516;30580 R004.1479;31009 R004.1504;31090 R004.1480;32136 R004\
    .1535;32205 R004.1489;32637 R004.1509;32703 R004.1490;33114 R004.1519;33156 R004.1491;33222 R0\
    04.1510;33300 R004.1492;33331 R004.1524;33369 R004.1493;33435 R004.1511;33513 R004.1494;33579 \
    R004.1520;33657 R004.1495;33735 R004.1512;33826 R004.1496"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06368 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-990717) 8388608, degreeTerms% "06368 1;06369 -\
    1;24684 -1;25183 -1;24904 -1;25381 -1;27496 -1;28353 -1;27833 -1;29024 -1;28459 -1;28569 -1;29\
    118 -1;29250 -1;31399 -1;31468 -1;31761 -1;31842 -1;32136 -1;32205 -1;32637 -1;32703 -1;33114 \
    -1;33156 -1;33222 -1;33300 -1;33331 -1;33369 -1;33435 -1;33513 -1;33579 -1;33657 -1;33735 -1;3\
    3826 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06369 R004.1464;24684 R004.1527;25183 R004.1481;24904 R004.1505;25381 R004.1533;27496 R004.151\
    7;28353 R004.1483;27833 R004.1506;29024 R004.1534;28459 R004.1523;28569 R004.1485;29118 R004.1\
    507;29250 R004.1486;31399 R004.1518;31468 R004.1487;31761 R004.1508;31842 R004.1488;32136 R004\
    .1535;32205 R004.1489;32637 R004.1509;32703 R004.1490;33114 R004.1519;33156 R004.1491;33222 R0\
    04.1510;33300 R004.1492;33331 R004.1524;33369 R004.1493;33435 R004.1511;33513 R004.1494;33579 \
    R004.1520;33657 R004.1495;33735 R004.1512;33826 R004.1496"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02741 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-919231) 33554432, degreeTerms% "02741 1;02743 \
    -1;06381 -1;07779 -1;09704 -1;10604 -1;10365 -1;11113 -1;13557 -1;13931 -1;12576 -1;12944 -1;1\
    2943 -1;13778 -1;14657 -1;14823 -1;14820 -1;15111 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02743 P000.0000;06381 P000.0001;09704 P000.0002;07779 P000.0003;10604 P000.0004;12576 P000.000\
    5;12943 R004.1538;12944 P000.0007;13778 P000.0008;10365 P000.0034;13557 P000.0045;11113 P000.0\
    011;13931 P000.0012;14657 P000.0044;14820 P000.0014;14823 P000.0015;15111 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02741 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-729781) 67108864, degreeTerms% "02741 1;02747 \
    -1;05606 -1;07779 -1;07694 -1;10604 -1;09831 -1;11113 -1;13090 -1;13931 -1;09702 -1;12944 -1;1\
    0602 -1;13778 -1;13553 -1;14823 -1;13927 -1;15111 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02747 P000.0000;05606 P000.0029;07694 P000.0026;09702 P000.0036;10602 P000.0028;07779 P000.000\
    3;10604 P000.0004;12944 P000.0007;13778 P000.0008;09831 P000.0019;13090 P000.0020;13553 P000.0\
    023;13927 P000.0024;11113 P000.0011;13931 P000.0012;14823 P000.0015;15111 P000.0016"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02741 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-35545) 8388608, degreeTerms% "02741 1;0274\
    8 -1;05605 -1;09704 -1;07694 -1;10604 -1;09829 -1;13557 -1;13090 -1;13931 -1;07776 -1;1294\
    3 -1;10602 -1;13778 -1;11109 -1;14820 -1;13927 -1;15111 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02748 P000.0035;05605 P000.0025;07694 P000.0026;07776 R004.1539;10602 P000.0028;09704 P000.000\
    2;10604 P000.0004;12943 R004.1538;13778 P000.0008;09829 P000.0018;13090 P000.0020;11109 P000.0\
    022;13927 P000.0024;13557 P000.0045;13931 P000.0012;14820 P000.0014;15111 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02741 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (165497) 33554432, degreeTerms% "02741 1;02742 -\
    1;08236 -1;10365 -1;09831 -1;11113 -1;09829 -1;13557 -1;13090 -1;13931 -1;10361 -1;14657 -1;13\
    553 -1;14823 -1;11109 -1;14820 -1;13927 -1;15111 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02742 P000.0000;08236 P000.0017;09829 P000.0018;09831 P000.0019;13090 P000.0020;10361 P000.004\
    0;11109 P000.0022;13553 P000.0023;13927 P000.0024;10365 P000.0034;13557 P000.0045;11113 P000.0\
    011;13931 P000.0012;14657 P000.0044;14820 P000.0014;14823 P000.0015;15111 P000.0016"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07264
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07280


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02741 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (214943) 67108864, degreeTerms% "02741 1;0274\
    4 -1;06377 -1;12576 -1;09702 -1;12944 -1;07776 -1;12943 -1;10602 -1;13778 -1;10361 -1;1465\
    7 -1;13553 -1;14823 -1;11109 -1;14820 -1;13927 -1;15111 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02744 P000.0000;06377 P000.0032;07776 R004.1539;09702 P000.0036;10602 P000.0028;12576 P000.000\
    5;12943 R004.1538;12944 P000.0007;13778 P000.0008;10361 P000.0040;11109 P000.0022;13553 P000.0\
    023;13927 P000.0024;14657 P000.0044;14820 P000.0014;14823 P000.0015;15111 P000.0016"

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
  DegreeReuse.fromVerified 4 ⟨762, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06375 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-506303) 33554432, degreeTerms% "06375 1;06381 -\
    1;16575 -1;17347 -1;18670 -1;19653 -1;18728 -1;19750 -1;22997 -1;23362 -1;22224 -1;24359 -1;25\
    912 -1;26897 -1;26305 -1;27102 -1;30581 -1;31091 -1;25185 -1;25384 -1;28356 -1;29028 -1;28572 \
    -1;29253 -1;31469 -1;31843 -1;32206 -1;32704 -1;33157 -1;33301 -1;33370 -1;33514 -1;33658 -1;3\
    3827 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06381 R004.1464;16575 R004.1465;17347 R004.1466;18670 R004.1467;19653 R004.1468;18728 R004.152\
    8;19750 R004.1470;22997 R004.1471;23362 R004.1472;22224 R004.1473;24359 R004.1474;25912 R004.1\
    475;26897 R004.1476;26305 R004.1529;27102 R004.1478;30581 R004.1479;31091 R004.1480;25185 R004\
    .1481;25384 R004.1533;28356 R004.1483;29028 R004.1534;28572 R004.1485;29253 R004.1486;31469 R0\
    04.1487;31843 R004.1488;32206 R004.1489;32704 R004.1490;33157 R004.1491;33301 R004.1492;33370 \
    R004.1493;33514 R004.1494;33658 R004.1495;33827 R004.1496"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06375 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (6717) 8388608, degreeTerms% "06375 1;06380 -1;16\
    947 -1;17347 -1;19460 -1;19653 -1;19533 -1;19750 -1;23270 -1;23362 -1;24234 -1;24359 -1;26644 \
    -1;26897 -1;27003 -1;27102 -1;31012 -1;31091 -1;24908 -1;25384 -1;27838 -1;29028 -1;29121 -1;2\
    9253 -1;31764 -1;31843 -1;32638 -1;32704 -1;33223 -1;33301 -1;33436 -1;33514 -1;33736 -1;3382\
    7 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06380 R004.1464;16947 R004.1497;17347 R004.1466;19460 R004.1498;19653 R004.1468;19533 R004.149\
    9;19750 R004.1470;23270 R004.1500;23362 R004.1472;24234 R004.1536;24359 R004.1474;26644 R004.1\
    502;26897 R004.1476;27003 R004.1530;27102 R004.1478;31012 R004.1504;31091 R004.1480;24908 R004\
    .1505;25384 R004.1533;27838 R004.1506;29028 R004.1534;29121 R004.1507;29253 R004.1486;31764 R0\
    04.1508;31843 R004.1488;32638 R004.1509;32704 R004.1490;33223 R004.1510;33301 R004.1492;33436 \
    R004.1511;33514 R004.1494;33736 R004.1512;33827 R004.1496"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06375 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-331249) 8388608, degreeTerms% "06375 1;0637\
    9 -1;18039 -1;18670 -1;19460 -1;19653 -1;22741 -1;22997 -1;23270 -1;23362 -1;24779 -1;2591\
    2 -1;26644 -1;26897 -1;30514 -1;30581 -1;31012 -1;31091 -1;27491 -1;28356 -1;27838 -1;2902\
    8 -1;31402 -1;31469 -1;31764 -1;31843 -1;33115 -1;33157 -1;33223 -1;33301 -1;33580 -1;3365\
    8 -1;33736 -1;33827 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06379 R004.1464;18039 R004.1513;18670 R004.1467;19460 R004.1498;19653 R004.1468;22741 R004.151\
    4;22997 R004.1471;23270 R004.1500;23362 R004.1472;24779 R004.1515;25912 R004.1475;26644 R004.1\
    502;26897 R004.1476;30514 R004.1516;30581 R004.1479;31012 R004.1504;31091 R004.1480;27491 R004\
    .1517;28356 R004.1483;27838 R004.1506;29028 R004.1534;31402 R004.1518;31469 R004.1487;31764 R0\
    04.1508;31843 R004.1488;33115 R004.1519;33157 R004.1491;33223 R004.1510;33301 R004.1492;33580 \
    R004.1520;33658 R004.1495;33736 R004.1512;33827 R004.1496"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06375 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (2405221) 67108864, degreeTerms% "06375 1;06378 -\
    1;18453 -1;18728 -1;19533 -1;19750 -1;22741 -1;22997 -1;23270 -1;23362 -1;26087 -1;26305 -1;27\
    003 -1;27102 -1;30514 -1;30581 -1;31012 -1;31091 -1;28462 -1;28572 -1;29121 -1;29253 -1;31402 \
    -1;31469 -1;31764 -1;31843 -1;33332 -1;33370 -1;33436 -1;33514 -1;33580 -1;33658 -1;33736 -1;3\
    3827 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06378 R004.1464;18453 R004.1521;18728 R004.1528;19533 R004.1499;19750 R004.1470;22741 R004.151\
    4;22997 R004.1471;23270 R004.1500;23362 R004.1472;26087 R004.1522;26305 R004.1529;27003 R004.1\
    530;27102 R004.1478;30514 R004.1516;30581 R004.1479;31012 R004.1504;31091 R004.1480;28462 R004\
    .1523;28572 R004.1485;29121 R004.1507;29253 R004.1486;31402 R004.1518;31469 R004.1487;31764 R0\
    04.1508;31843 R004.1488;33332 R004.1524;33370 R004.1493;33436 R004.1511;33514 R004.1494;33580 \
    R004.1520;33658 R004.1495;33736 R004.1512;33827 R004.1496"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06375 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-513911) 33554432, degreeTerms% "06375 1;06377 -\
    1;21821 -1;22224 -1;24234 -1;24359 -1;24779 -1;25912 -1;26644 -1;26897 -1;26087 -1;26305 -1;27\
    003 -1;27102 -1;30514 -1;30581 -1;31012 -1;31091 -1;32154 -1;32206 -1;32638 -1;32704 -1;33115 \
    -1;33157 -1;33223 -1;33301 -1;33332 -1;33370 -1;33436 -1;33514 -1;33580 -1;33658 -1;33736 -1;3\
    3827 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06377 R004.1464;21821 R004.1525;22224 R004.1473;24234 R004.1536;24359 R004.1474;24779 R004.151\
    5;25912 R004.1475;26644 R004.1502;26897 R004.1476;26087 R004.1522;26305 R004.1529;27003 R004.1\
    530;27102 R004.1478;30514 R004.1516;30581 R004.1479;31012 R004.1504;31091 R004.1480;32154 R004\
    .1535;32206 R004.1489;32638 R004.1509;32704 R004.1490;33115 R004.1519;33157 R004.1491;33223 R0\
    04.1510;33301 R004.1492;33332 R004.1524;33370 R004.1493;33436 R004.1511;33514 R004.1494;33580 \
    R004.1520;33658 R004.1495;33736 R004.1512;33827 R004.1496"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06375 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (450267) 16777216, degreeTerms% "06375 1;0637\
    6 -1;24689 -1;25185 -1;24908 -1;25384 -1;27491 -1;28356 -1;27838 -1;29028 -1;28462 -1;2857\
    2 -1;29121 -1;29253 -1;31402 -1;31469 -1;31764 -1;31843 -1;32154 -1;32206 -1;32638 -1;3270\
    4 -1;33115 -1;33157 -1;33223 -1;33301 -1;33332 -1;33370 -1;33436 -1;33514 -1;33580 -1;3365\
    8 -1;33736 -1;33827 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06376 R004.1464;24689 R004.1527;25185 R004.1481;24908 R004.1505;25384 R004.1533;27491 R004.151\
    7;28356 R004.1483;27838 R004.1506;29028 R004.1534;28462 R004.1523;28572 R004.1485;29121 R004.1\
    507;29253 R004.1486;31402 R004.1518;31469 R004.1487;31764 R004.1508;31843 R004.1488;32154 R004\
    .1535;32206 R004.1489;32638 R004.1509;32704 R004.1490;33115 R004.1519;33157 R004.1491;33223 R0\
    04.1510;33301 R004.1492;33332 R004.1524;33370 R004.1493;33436 R004.1511;33514 R004.1494;33580 \
    R004.1520;33658 R004.1495;33736 R004.1512;33827 R004.1496"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02626 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-255213) 16777216, degreeTerms% "02626 1;02629 -\
    1;06388 -1;07786 -1;09710 -1;10534 -1;10405 -1;11174 -1;13571 -1;13937 -1;12548 -1;12878 -1;12\
    962 -1;13725 -1;14680 -1;14830 -1;14859 -1;15072 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02629 P000.0000;06388 P000.0032;07786 P000.0027;09710 P000.0030;10534 P000.0028;12548 P000.000\
    5;12878 P000.0006;12962 R004.1542;13725 P000.0008;10405 P000.0021;11174 P000.0022;13571 P000.0\
    023;13937 P000.0024;14680 R004.1544;14830 P000.0014;14859 P000.0015;15072 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02626 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-3317787) 67108864, degreeTerms% "02626 1;02638 \
    -1;05543 -1;07786 -1;07651 -1;10534 -1;09908 -1;11174 -1;13109 -1;13937 -1;09615 -1;12878 -1;1\
    0623 -1;13725 -1;13459 -1;14830 -1;13966 -1;15072 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02638 P000.0000;05543 P000.0025;07651 P000.0026;07786 P000.0027;10534 P000.0028;09615 P000.000\
    2;10623 P000.0004;12878 P000.0006;13725 P000.0008;09908 P000.0018;13109 P000.0020;11174 P000.0\
    022;13937 P000.0024;13459 P000.0010;13966 P000.0012;14830 P000.0014;15072 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02626 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-4148965) 67108864, degreeTerms% "02626 1;02633 \
    -1;05647 -1;09710 -1;07651 -1;10534 -1;10032 -1;13571 -1;13109 -1;13937 -1;07823 -1;12962 -1;1\
    0623 -1;13725 -1;11197 -1;14859 -1;13966 -1;15072 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02633 P000.0000;05647 P000.0029;07651 P000.0026;09710 P000.0030;10534 P000.0028;07823 R004.154\
    3;10623 P000.0004;12962 R004.1542;13725 P000.0008;10032 P000.0019;13109 P000.0020;13571 P000.0\
    023;13937 P000.0024;11197 P000.0011;13966 P000.0012;14859 P000.0015;15072 P000.0016"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02626 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-172365) 4194304, degreeTerms% "02626 1;02627 -\
    1;08317 -1;10405 -1;09908 -1;11174 -1;10032 -1;13571 -1;13109 -1;13937 -1;10277 -1;14680 -1;13\
    459 -1;14830 -1;11197 -1;14859 -1;13966 -1;15072 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02627 P000.0000;08317 P000.0017;09908 P000.0018;10032 P000.0019;13109 P000.0020;10405 P000.002\
    1;11174 P000.0022;13571 P000.0023;13937 P000.0024;10277 P000.0009;13459 P000.0010;11197 P000.0\
    011;13966 P000.0012;14680 R004.1544;14830 P000.0014;14859 P000.0015;15072 P000.0016"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02626 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (4817) 1048576, degreeTerms% "02626 1;02628 -1;0\
    6209 -1;12548 -1;09615 -1;12878 -1;07823 -1;12962 -1;10623 -1;13725 -1;10277 -1;14680 -1;1345\
    9 -1;14830 -1;11197 -1;14859 -1;13966 -1;15072 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02628 P000.0000;06209 P000.0001;09615 P000.0002;07823 R004.1543;10623 P000.0004;12548 P000.000\
    5;12878 P000.0006;12962 R004.1542;13725 P000.0008;10277 P000.0009;13459 P000.0010;11197 P000.0\
    011;13966 P000.0012;14680 R004.1544;14830 P000.0014;14859 P000.0015;15072 P000.0016"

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
  DegreeReuse.fromVerified 4 ⟨762, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06382 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-4425373) 67108864, degreeTerms% "06382 1;0\
    6388 -1;16576 -1;17348 -1;18677 -1;19654 -1;18734 -1;19756 -1;23000 -1;23363 -1;22211 -1;2\
    4353 -1;25914 -1;26890 -1;26307 -1;27108 -1;30582 -1;31092 -1;25186 -1;25386 -1;28357 -1;2\
    9030 -1;28578 -1;29259 -1;31470 -1;31844 -1;32207 -1;32705 -1;33158 -1;33302 -1;33371 -1;3\
    3515 -1;33659 -1;33828 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06388 R004.1464;16576 R004.1465;17348 R004.1466;18677 R004.1467;19654 R004.1468;18734 R004.146\
    9;19756 R004.1470;23000 R004.1471;23363 R004.1472;22211 R004.1473;24353 R004.1474;25914 R004.1\
    475;26890 R004.1476;26307 R004.1477;27108 R004.1478;30582 R004.1479;31092 R004.1480;25186 R004\
    .1481;25386 R004.1533;28357 R004.1483;29030 R004.1534;28578 R004.1485;29259 R004.1486;31470 R0\
    04.1487;31844 R004.1488;32207 R004.1489;32705 R004.1490;33158 R004.1491;33302 R004.1492;33371 \
    R004.1493;33515 R004.1494;33659 R004.1495;33828 R004.1496"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06382 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1470273) 67108864, degreeTerms% "06382 1;0\
    6387 -1;16948 -1;17348 -1;19462 -1;19654 -1;19544 -1;19756 -1;23273 -1;23363 -1;24225 -1;2\
    4353 -1;26637 -1;26890 -1;27005 -1;27108 -1;31013 -1;31092 -1;24910 -1;25386 -1;27840 -1;2\
    9030 -1;29127 -1;29259 -1;31765 -1;31844 -1;32639 -1;32705 -1;33224 -1;33302 -1;33437 -1;3\
    3515 -1;33737 -1;33828 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06387 R004.1464;16948 R004.1497;17348 R004.1466;19462 R004.1498;19654 R004.1468;19544 R004.149\
    9;19756 R004.1470;23273 R004.1500;23363 R004.1472;24225 R004.1536;24353 R004.1474;26637 R004.1\
    502;26890 R004.1476;27005 R004.1530;27108 R004.1478;31013 R004.1504;31092 R004.1480;24910 R004\
    .1505;25386 R004.1533;27840 R004.1506;29030 R004.1534;29127 R004.1507;29259 R004.1486;31765 R0\
    04.1508;31844 R004.1488;32639 R004.1509;32705 R004.1490;33224 R004.1510;33302 R004.1492;33437 \
    R004.1511;33515 R004.1494;33737 R004.1512;33828 R004.1496"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06382 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-3751539) 67108864, degreeTerms% "06382 1;0\
    6386 -1;18052 -1;18677 -1;19462 -1;19654 -1;22744 -1;23000 -1;23273 -1;23363 -1;24791 -1;2\
    5914 -1;26637 -1;26890 -1;30515 -1;30582 -1;31013 -1;31092 -1;27495 -1;28357 -1;27840 -1;2\
    9030 -1;31403 -1;31470 -1;31765 -1;31844 -1;33116 -1;33158 -1;33224 -1;33302 -1;33581 -1;3\
    3659 -1;33737 -1;33828 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06386 R004.1464;18052 R004.1513;18677 R004.1467;19462 R004.1498;19654 R004.1468;22744 R004.151\
    4;23000 R004.1471;23273 R004.1500;23363 R004.1472;24791 R004.1515;25914 R004.1475;26637 R004.1\
    502;26890 R004.1476;30515 R004.1516;30582 R004.1479;31013 R004.1504;31092 R004.1480;27495 R004\
    .1517;28357 R004.1483;27840 R004.1506;29030 R004.1534;31403 R004.1518;31470 R004.1487;31765 R0\
    04.1508;31844 R004.1488;33116 R004.1519;33158 R004.1491;33224 R004.1510;33302 R004.1492;33581 \
    R004.1520;33659 R004.1495;33737 R004.1512;33828 R004.1496"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06382 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1781673) 33554432, degreeTerms% "06382 1;0\
    6385 -1;18466 -1;18734 -1;19544 -1;19756 -1;22744 -1;23000 -1;23273 -1;23363 -1;26100 -1;2\
    6307 -1;27005 -1;27108 -1;30515 -1;30582 -1;31013 -1;31092 -1;28468 -1;28578 -1;29127 -1;2\
    9259 -1;31403 -1;31470 -1;31765 -1;31844 -1;33333 -1;33371 -1;33437 -1;33515 -1;33581 -1;3\
    3659 -1;33737 -1;33828 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06385 R004.1464;18466 R004.1521;18734 R004.1469;19544 R004.1499;19756 R004.1470;22744 R004.151\
    4;23000 R004.1471;23273 R004.1500;23363 R004.1472;26100 R004.1522;26307 R004.1477;27005 R004.1\
    530;27108 R004.1478;30515 R004.1516;30582 R004.1479;31013 R004.1504;31092 R004.1480;28468 R004\
    .1523;28578 R004.1485;29127 R004.1507;29259 R004.1486;31403 R004.1518;31470 R004.1487;31765 R0\
    04.1508;31844 R004.1488;33333 R004.1524;33371 R004.1493;33437 R004.1511;33515 R004.1494;33581 \
    R004.1520;33659 R004.1495;33737 R004.1512;33828 R004.1496"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07280
end
end
end

/- ENReplay.Batches.Degree.B0114 -/
section
/- ENReplay.Batches.Degree.B0114 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows07296


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06382 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-7152435) 67108864, degreeTerms% "06382 1;06\
    384 -1;21806 -1;22211 -1;24225 -1;24353 -1;24791 -1;25914 -1;26637 -1;26890 -1;26100 -1;26\
    307 -1;27005 -1;27108 -1;30515 -1;30582 -1;31013 -1;31092 -1;32128 -1;32207 -1;32639 -1;32\
    705 -1;33116 -1;33158 -1;33224 -1;33302 -1;33333 -1;33371 -1;33437 -1;33515 -1;33581 -1;33\
    659 -1;33737 -1;33828 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06384 R004.1464;21806 R004.1537;22211 R004.1473;24225 R004.1536;24353 R004.1474;24791 R004.151\
    5;25914 R004.1475;26637 R004.1502;26890 R004.1476;26100 R004.1522;26307 R004.1477;27005 R004.1\
    530;27108 R004.1478;30515 R004.1516;30582 R004.1479;31013 R004.1504;31092 R004.1480;32128 R004\
    .1535;32207 R004.1489;32639 R004.1509;32705 R004.1490;33116 R004.1519;33158 R004.1491;33224 R0\
    04.1510;33302 R004.1492;33333 R004.1524;33371 R004.1493;33437 R004.1511;33515 R004.1494;33581 \
    R004.1520;33659 R004.1495;33737 R004.1512;33828 R004.1496"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06382 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2334919) 33554432, degreeTerms% "06382 1;06\
    383 -1;24690 -1;25186 -1;24910 -1;25386 -1;27495 -1;28357 -1;27840 -1;29030 -1;28468 -1;28\
    578 -1;29127 -1;29259 -1;31403 -1;31470 -1;31765 -1;31844 -1;32128 -1;32207 -1;32639 -1;32\
    705 -1;33116 -1;33158 -1;33224 -1;33302 -1;33333 -1;33371 -1;33437 -1;33515 -1;33581 -1;33\
    659 -1;33737 -1;33828 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06383 R004.1464;24690 R004.1527;25186 R004.1481;24910 R004.1505;25386 R004.1533;27495 R004.151\
    7;28357 R004.1483;27840 R004.1506;29030 R004.1534;28468 R004.1523;28578 R004.1485;29127 R004.1\
    507;29259 R004.1486;31403 R004.1518;31470 R004.1487;31765 R004.1508;31844 R004.1488;32128 R004\
    .1535;32207 R004.1489;32639 R004.1509;32705 R004.1490;33116 R004.1519;33158 R004.1491;33224 R0\
    04.1510;33302 R004.1492;33333 R004.1524;33371 R004.1493;33437 R004.1511;33515 R004.1494;33581 \
    R004.1520;33659 R004.1495;33737 R004.1512;33828 R004.1496"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02681 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2207469) 16777216, degreeTerms% "02681 1;02684 \
    -1;06395 -1;07820 -1;09697 -1;10562 -1;10398 -1;11194 -1;13590 -1;13963 -1;12563 -1;12905 -1;1\
    2937 -1;13744 -1;14671 -1;14855 -1;14806 -1;15091 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02684 P000.0000;06395 P000.0032;07820 P000.0027;09697 P000.0036;10562 P000.0028;12563 P000.000\
    5;12905 P000.0006;12937 R004.1542;13744 P000.0008;10398 P000.0040;11194 P000.0022;13590 P000.0\
    023;13963 P000.0024;14671 R004.1545;14855 P000.0014;14806 P000.0015;15091 P000.0016"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02681 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-197663) 8388608, degreeTerms% "02681 1;0269\
    3 -1;05571 -1;07820 -1;07669 -1;10562 -1;09922 -1;11194 -1;13076 -1;13963 -1;09662 -1;1290\
    5 -1;10588 -1;13744 -1;13485 -1;14855 -1;13908 -1;15091 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02693 P000.0000;05571 P000.0025;07669 P000.0026;07820 P000.0027;10562 P000.0028;09662 P000.000\
    2;10588 P000.0004;12905 P000.0006;13744 P000.0008;09922 P000.0018;13076 P000.0039;11194 P000.0\
    022;13963 P000.0024;13485 P000.0010;13908 P000.0012;14855 P000.0014;15091 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02681 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-30239) 33554432, degreeTerms% "02681 1;0268\
    8 -1;05598 -1;09697 -1;07669 -1;10562 -1;09843 -1;13590 -1;13076 -1;13963 -1;07763 -1;1293\
    7 -1;10588 -1;13744 -1;11096 -1;14806 -1;13908 -1;15091 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02688 P000.0000;05598 P000.0029;07669 P000.0026;09697 P000.0036;10562 P000.0028;07763 R004.154\
    3;10588 P000.0004;12937 R004.1542;13744 P000.0008;09843 P000.0019;13076 P000.0039;13590 P000.0\
    023;13963 P000.0024;11096 P000.0011;13908 P000.0012;14806 P000.0015;15091 P000.0016"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02681 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (1681481) 67108864, degreeTerms% "02681 1;02682 -\
    1;08262 -1;10398 -1;09922 -1;11194 -1;09843 -1;13590 -1;13076 -1;13963 -1;10289 -1;14671 -1;13\
    485 -1;14855 -1;11096 -1;14806 -1;13908 -1;15091 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02682 P000.0000;08262 P000.0042;09922 P000.0018;09843 P000.0019;13076 P000.0039;10398 P000.004\
    0;11194 P000.0022;13590 P000.0023;13963 P000.0024;10289 P000.0009;13485 P000.0010;11096 P000.0\
    011;13908 P000.0012;14671 R004.1545;14855 P000.0014;14806 P000.0015;15091 P000.0016"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02681 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (1085515) 67108864, degreeTerms% "02681 1;02683 -\
    1;06237 -1;12563 -1;09662 -1;12905 -1;07763 -1;12937 -1;10588 -1;13744 -1;10289 -1;14671 -1;13\
    485 -1;14855 -1;11096 -1;14806 -1;13908 -1;15091 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02683 P000.0000;06237 P000.0001;09662 P000.0002;07763 R004.1543;10588 P000.0004;12563 P000.000\
    5;12905 P000.0006;12937 R004.1542;13744 P000.0008;10289 P000.0009;13485 P000.0010;11096 P000.0\
    011;13908 P000.0012;14671 R004.1545;14855 P000.0014;14806 P000.0015;15091 P000.0016"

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
  DegreeReuse.fromVerified 4 ⟨762, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06389 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-3559733) 67108864, degreeTerms% "06389 1;06\
    395 -1;16577 -1;17350 -1;18671 -1;19656 -1;18733 -1;19757 -1;23001 -1;23365 -1;22215 -1;24\
    356 -1;25911 -1;26893 -1;26310 -1;27111 -1;30583 -1;31093 -1;25188 -1;25388 -1;28360 -1;29\
    033 -1;28581 -1;29262 -1;31471 -1;31845 -1;32208 -1;32706 -1;33159 -1;33303 -1;33372 -1;33\
    516 -1;33660 -1;33829 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06395 R004.1464;16577 R004.1465;17350 R004.1466;18671 R004.1467;19656 R004.1468;18733 R004.152\
    8;19757 R004.1470;23001 R004.1471;23365 R004.1472;22215 R004.1473;24356 R004.1474;25911 R004.1\
    475;26893 R004.1476;26310 R004.1477;27111 R004.1478;30583 R004.1479;31093 R004.1480;25188 R004\
    .1481;25388 R004.1533;28360 R004.1483;29033 R004.1534;28581 R004.1485;29262 R004.1486;31471 R0\
    04.1487;31845 R004.1488;32208 R004.1489;32706 R004.1490;33159 R004.1491;33303 R004.1492;33372 \
    R004.1493;33516 R004.1494;33660 R004.1495;33829 R004.1496"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06389 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-47331) 524288, degreeTerms% "06389 1;06394 \
    -1;16953 -1;17350 -1;19463 -1;19656 -1;19545 -1;19757 -1;23274 -1;23365 -1;24230 -1;24356 \
    -1;26640 -1;26893 -1;27008 -1;27111 -1;31015 -1;31093 -1;24914 -1;25388 -1;27845 -1;29033 \
    -1;29130 -1;29262 -1;31767 -1;31845 -1;32640 -1;32706 -1;33225 -1;33303 -1;33438 -1;33516 \
    -1;33738 -1;33829 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06394 R004.1464;16953 R004.1497;17350 R004.1466;19463 R004.1498;19656 R004.1468;19545 R004.149\
    9;19757 R004.1470;23274 R004.1500;23365 R004.1472;24230 R004.1536;24356 R004.1474;26640 R004.1\
    502;26893 R004.1476;27008 R004.1530;27111 R004.1478;31015 R004.1504;31093 R004.1480;24914 R004\
    .1505;25388 R004.1533;27845 R004.1506;29033 R004.1534;29130 R004.1507;29262 R004.1486;31767 R0\
    04.1508;31845 R004.1488;32640 R004.1509;32706 R004.1490;33225 R004.1510;33303 R004.1492;33438 \
    R004.1511;33516 R004.1494;33738 R004.1512;33829 R004.1496"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06389 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-6396087) 67108864, degreeTerms% "06389 1;06\
    393 -1;18038 -1;18671 -1;19463 -1;19656 -1;22745 -1;23001 -1;23274 -1;23365 -1;24776 -1;25\
    911 -1;26640 -1;26893 -1;30517 -1;30583 -1;31015 -1;31093 -1;27490 -1;28360 -1;27845 -1;29\
    033 -1;31405 -1;31471 -1;31767 -1;31845 -1;33117 -1;33159 -1;33225 -1;33303 -1;33582 -1;33\
    660 -1;33738 -1;33829 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06393 R004.1464;18038 R004.1513;18671 R004.1467;19463 R004.1498;19656 R004.1468;22745 R004.151\
    4;23001 R004.1471;23274 R004.1500;23365 R004.1472;24776 R004.1515;25911 R004.1475;26640 R004.1\
    502;26893 R004.1476;30517 R004.1516;30583 R004.1479;31015 R004.1504;31093 R004.1480;27490 R004\
    .1517;28360 R004.1483;27845 R004.1506;29033 R004.1534;31405 R004.1518;31471 R004.1487;31767 R0\
    04.1508;31845 R004.1488;33117 R004.1519;33159 R004.1491;33225 R004.1510;33303 R004.1492;33582 \
    R004.1520;33660 R004.1495;33738 R004.1512;33829 R004.1496"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06389 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1000127) 67108864, degreeTerms% "06389 1;0\
    6392 -1;18460 -1;18733 -1;19545 -1;19757 -1;22745 -1;23001 -1;23274 -1;23365 -1;26097 -1;2\
    6310 -1;27008 -1;27111 -1;30517 -1;30583 -1;31015 -1;31093 -1;28471 -1;28581 -1;29130 -1;2\
    9262 -1;31405 -1;31471 -1;31767 -1;31845 -1;33334 -1;33372 -1;33438 -1;33516 -1;33582 -1;3\
    3660 -1;33738 -1;33829 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06392 R004.1464;18460 R004.1521;18733 R004.1528;19545 R004.1499;19757 R004.1470;22745 R004.151\
    4;23001 R004.1471;23274 R004.1500;23365 R004.1472;26097 R004.1522;26310 R004.1477;27008 R004.1\
    530;27111 R004.1478;30517 R004.1516;30583 R004.1479;31015 R004.1504;31093 R004.1480;28471 R004\
    .1523;28581 R004.1485;29130 R004.1507;29262 R004.1486;31405 R004.1518;31471 R004.1487;31767 R0\
    04.1508;31845 R004.1488;33334 R004.1524;33372 R004.1493;33438 R004.1511;33516 R004.1494;33582 \
    R004.1520;33660 R004.1495;33738 R004.1512;33829 R004.1496"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06389 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2269337) 67108864, degreeTerms% "06389 1;0\
    6391 -1;21811 -1;22215 -1;24230 -1;24356 -1;24776 -1;25911 -1;26640 -1;26893 -1;26097 -1;2\
    6310 -1;27008 -1;27111 -1;30517 -1;30583 -1;31015 -1;31093 -1;32134 -1;32208 -1;32640 -1;3\
    2706 -1;33117 -1;33159 -1;33225 -1;33303 -1;33334 -1;33372 -1;33438 -1;33516 -1;33582 -1;3\
    3660 -1;33738 -1;33829 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06391 R004.1464;21811 R004.1537;22215 R004.1473;24230 R004.1536;24356 R004.1474;24776 R004.151\
    5;25911 R004.1475;26640 R004.1502;26893 R004.1476;26097 R004.1522;26310 R004.1477;27008 R004.1\
    530;27111 R004.1478;30517 R004.1516;30583 R004.1479;31015 R004.1504;31093 R004.1480;32134 R004\
    .1535;32208 R004.1489;32640 R004.1509;32706 R004.1490;33117 R004.1519;33159 R004.1491;33225 R0\
    04.1510;33303 R004.1492;33334 R004.1524;33372 R004.1493;33438 R004.1511;33516 R004.1494;33582 \
    R004.1520;33660 R004.1495;33738 R004.1512;33829 R004.1496"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06389 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-10919103) 33554432, degreeTerms% "06389 1;\
    06390 -1;24695 -1;25188 -1;24914 -1;25388 -1;27490 -1;28360 -1;27845 -1;29033 -1;28471 -1;\
    28581 -1;29130 -1;29262 -1;31405 -1;31471 -1;31767 -1;31845 -1;32134 -1;32208 -1;32640 -1;\
    32706 -1;33117 -1;33159 -1;33225 -1;33303 -1;33334 -1;33372 -1;33438 -1;33516 -1;33582 -1;\
    33660 -1;33738 -1;33829 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06390 R004.1464;24695 R004.1527;25188 R004.1481;24914 R004.1505;25388 R004.1533;27490 R004.151\
    7;28360 R004.1483;27845 R004.1506;29033 R004.1534;28471 R004.1523;28581 R004.1485;29130 R004.1\
    507;29262 R004.1486;31405 R004.1518;31471 R004.1487;31767 R004.1508;31845 R004.1488;32134 R004\
    .1535;32208 R004.1489;32640 R004.1509;32706 R004.1490;33117 R004.1519;33159 R004.1491;33225 R0\
    04.1510;33303 R004.1492;33334 R004.1524;33372 R004.1493;33438 R004.1511;33516 R004.1494;33582 \
    R004.1520;33660 R004.1495;33738 R004.1512;33829 R004.1496"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02720 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-261743) 8388608, degreeTerms% "02720 1;02722 -\
    1;06402 -1;07865 -1;09671 -1;10688 -1;10379 -1;11248 -1;13605 -1;14043 -1;12569 -1;12988 -1;12\
    931 -1;13771 -1;14650 -1;14872 -1;14781 -1;15104 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02722 P000.0000;06402 P000.0001;09671 P000.0002;07865 P000.0003;10688 P000.0004;12569 P000.000\
    5;12931 R004.1538;12988 P000.0007;13771 P000.0008;10379 P000.0034;13605 P000.0010;11248 P000.0\
    011;14043 P000.0012;14650 P000.0033;14781 P000.0014;14872 P000.0031;15104 P000.0016"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02720 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-193593) 33554432, degreeTerms% "02720 1;02729 \
    -1;05669 -1;07865 -1;07681 -1;10688 -1;09985 -1;11248 -1;13056 -1;14043 -1;09735 -1;12988 -1;1\
    0581 -1;13771 -1;13520 -1;14872 -1;13896 -1;15104 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02729 P000.0000;05669 P000.0029;07681 P000.0026;09735 P000.0030;10581 P000.0028;07865 P000.000\
    3;10688 P000.0004;12988 P000.0007;13771 P000.0008;09985 P000.0019;13056 P000.0020;13520 P000.0\
    023;13896 P000.0024;11248 P000.0011;14043 P000.0012;14872 P000.0031;15104 P000.0016"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02720 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-349891) 16777216, degreeTerms% "02720 1;02734 \
    -1;05584 -1;09671 -1;07681 -1;10688 -1;09801 -1;13605 -1;13056 -1;14043 -1;07750 -1;12931 -1;1\
    0581 -1;13771 -1;11077 -1;14781 -1;13896 -1;15104 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02734 P000.0000;05584 P000.0025;07681 P000.0026;07750 R004.1539;10581 P000.0028;09671 P000.000\
    2;10688 P000.0004;12931 R004.1538;13771 P000.0008;09801 P000.0018;13056 P000.0020;11077 P000.0\
    022;13896 P000.0024;13605 P000.0010;14043 P000.0012;14781 P000.0014;15104 P000.0016"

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

end EN.Certificate.ReplayDegreeRows.Rows07296
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07312


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02720 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-516815) 67108864, degreeTerms% "02720 1;02721 -\
    1;08229 -1;10379 -1;09985 -1;11248 -1;09801 -1;13605 -1;13056 -1;14043 -1;10355 -1;14650 -1;13\
    520 -1;14872 -1;11077 -1;14781 -1;13896 -1;15104 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02721 P000.0000;08229 P000.0017;09801 P000.0018;09985 P000.0019;13056 P000.0020;10355 P000.002\
    1;11077 P000.0022;13520 P000.0023;13896 P000.0024;10379 P000.0034;13605 P000.0010;11248 P000.0\
    011;14043 P000.0012;14650 P000.0033;14781 P000.0014;14872 P000.0031;15104 P000.0016"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02720 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2642385) 67108864, degreeTerms% "02720 1;02725 \
    -1;06363 -1;12569 -1;09735 -1;12988 -1;07750 -1;12931 -1;10581 -1;13771 -1;10355 -1;14650 -1;1\
    3520 -1;14872 -1;11077 -1;14781 -1;13896 -1;15104 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02725 P000.0000;06363 P000.0032;07750 R004.1539;09735 P000.0030;10581 P000.0028;12569 P000.000\
    5;12931 R004.1538;12988 P000.0007;13771 P000.0008;10355 P000.0021;11077 P000.0022;13520 P000.0\
    023;13896 P000.0024;14650 P000.0033;14781 P000.0014;14872 P000.0031;15104 P000.0016"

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
  DegreeReuse.fromVerified 4 ⟨762, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06396 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-153955) 8388608, degreeTerms% "06396 1;0640\
    2 -1;16578 -1;17351 -1;18668 -1;19659 -1;18730 -1;19758 -1;23004 -1;23368 -1;22225 -1;2436\
    1 -1;25910 -1;26902 -1;26312 -1;27117 -1;30584 -1;31094 -1;25191 -1;25390 -1;28366 -1;2903\
    7 -1;28587 -1;29268 -1;31472 -1;31846 -1;32209 -1;32707 -1;33160 -1;33304 -1;33373 -1;3351\
    7 -1;33661 -1;33830 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06402 R004.1464;16578 R004.1465;17351 R004.1466;18668 R004.1467;19659 R004.1468;18730 R004.152\
    8;19758 R004.1470;23004 R004.1471;23368 R004.1472;22225 R004.1473;24361 R004.1474;25910 R004.1\
    475;26902 R004.1476;26312 R004.1529;27117 R004.1478;30584 R004.1479;31094 R004.1480;25191 R004\
    .1481;25390 R004.1533;28366 R004.1483;29037 R004.1534;28587 R004.1485;29268 R004.1486;31472 R0\
    04.1487;31846 R004.1488;32209 R004.1489;32707 R004.1490;33160 R004.1491;33304 R004.1492;33373 \
    R004.1493;33517 R004.1494;33661 R004.1495;33830 R004.1496"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06396 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1016661) 67108864, degreeTerms% "06396 1;06\
    401 -1;16968 -1;17351 -1;19464 -1;19659 -1;19547 -1;19758 -1;23276 -1;23368 -1;24235 -1;24\
    361 -1;26649 -1;26902 -1;27012 -1;27117 -1;31016 -1;31094 -1;24928 -1;25390 -1;27865 -1;29\
    037 -1;29136 -1;29268 -1;31768 -1;31846 -1;32641 -1;32707 -1;33226 -1;33304 -1;33439 -1;33\
    517 -1;33739 -1;33830 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06401 R004.1464;16968 R004.1497;17351 R004.1466;19464 R004.1498;19659 R004.1468;19547 R004.149\
    9;19758 R004.1470;23276 R004.1500;23368 R004.1472;24235 R004.1501;24361 R004.1474;26649 R004.1\
    502;26902 R004.1476;27012 R004.1530;27117 R004.1478;31016 R004.1504;31094 R004.1480;24928 R004\
    .1505;25390 R004.1533;27865 R004.1506;29037 R004.1534;29136 R004.1507;29268 R004.1486;31768 R0\
    04.1508;31846 R004.1488;32641 R004.1509;32707 R004.1490;33226 R004.1510;33304 R004.1492;33439 \
    R004.1511;33517 R004.1494;33739 R004.1512;33830 R004.1496"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06396 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (726693) 67108864, degreeTerms% "06396 1;0640\
    0 -1;18034 -1;18668 -1;19464 -1;19659 -1;22748 -1;23004 -1;23276 -1;23368 -1;24773 -1;2591\
    0 -1;26649 -1;26902 -1;30518 -1;30584 -1;31016 -1;31094 -1;27489 -1;28366 -1;27865 -1;2903\
    7 -1;31406 -1;31472 -1;31768 -1;31846 -1;33118 -1;33160 -1;33226 -1;33304 -1;33583 -1;3366\
    1 -1;33739 -1;33830 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06400 R004.1464;18034 R004.1513;18668 R004.1467;19464 R004.1498;19659 R004.1468;22748 R004.151\
    4;23004 R004.1471;23276 R004.1500;23368 R004.1472;24773 R004.1515;25910 R004.1475;26649 R004.1\
    502;26902 R004.1476;30518 R004.1516;30584 R004.1479;31016 R004.1504;31094 R004.1480;27489 R004\
    .1517;28366 R004.1483;27865 R004.1506;29037 R004.1534;31406 R004.1518;31472 R004.1487;31768 R0\
    04.1508;31846 R004.1488;33118 R004.1519;33160 R004.1491;33226 R004.1510;33304 R004.1492;33583 \
    R004.1520;33661 R004.1495;33739 R004.1512;33830 R004.1496"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06396 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-456227) 33554432, degreeTerms% "06396 1;06399 -\
    1;18457 -1;18730 -1;19547 -1;19758 -1;22748 -1;23004 -1;23276 -1;23368 -1;26096 -1;26312 -1;27\
    012 -1;27117 -1;30518 -1;30584 -1;31016 -1;31094 -1;28477 -1;28587 -1;29136 -1;29268 -1;31406 \
    -1;31472 -1;31768 -1;31846 -1;33335 -1;33373 -1;33439 -1;33517 -1;33583 -1;33661 -1;33739 -1;3\
    3830 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06399 R004.1464;18457 R004.1521;18730 R004.1528;19547 R004.1499;19758 R004.1470;22748 R004.151\
    4;23004 R004.1471;23276 R004.1500;23368 R004.1472;26096 R004.1522;26312 R004.1529;27012 R004.1\
    530;27117 R004.1478;30518 R004.1516;30584 R004.1479;31016 R004.1504;31094 R004.1480;28477 R004\
    .1523;28587 R004.1485;29136 R004.1507;29268 R004.1486;31406 R004.1518;31472 R004.1487;31768 R0\
    04.1508;31846 R004.1488;33335 R004.1524;33373 R004.1493;33439 R004.1511;33517 R004.1494;33583 \
    R004.1520;33661 R004.1495;33739 R004.1512;33830 R004.1496"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06396 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2903397) 67108864, degreeTerms% "06396 1;06\
    398 -1;21820 -1;22225 -1;24235 -1;24361 -1;24773 -1;25910 -1;26649 -1;26902 -1;26096 -1;26\
    312 -1;27012 -1;27117 -1;30518 -1;30584 -1;31016 -1;31094 -1;32153 -1;32209 -1;32641 -1;32\
    707 -1;33118 -1;33160 -1;33226 -1;33304 -1;33335 -1;33373 -1;33439 -1;33517 -1;33583 -1;33\
    661 -1;33739 -1;33830 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06398 R004.1464;21820 R004.1537;22225 R004.1473;24235 R004.1501;24361 R004.1474;24773 R004.151\
    5;25910 R004.1475;26649 R004.1502;26902 R004.1476;26096 R004.1522;26312 R004.1529;27012 R004.1\
    530;27117 R004.1478;30518 R004.1516;30584 R004.1479;31016 R004.1504;31094 R004.1480;32153 R004\
    .1535;32209 R004.1489;32641 R004.1509;32707 R004.1490;33118 R004.1519;33160 R004.1491;33226 R0\
    04.1510;33304 R004.1492;33335 R004.1524;33373 R004.1493;33439 R004.1511;33517 R004.1494;33583 \
    R004.1520;33661 R004.1495;33739 R004.1512;33830 R004.1496"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06396 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (193245) 16777216, degreeTerms% "06396 1;0639\
    7 -1;24710 -1;25191 -1;24928 -1;25390 -1;27489 -1;28366 -1;27865 -1;29037 -1;28477 -1;2858\
    7 -1;29136 -1;29268 -1;31406 -1;31472 -1;31768 -1;31846 -1;32153 -1;32209 -1;32641 -1;3270\
    7 -1;33118 -1;33160 -1;33226 -1;33304 -1;33335 -1;33373 -1;33439 -1;33517 -1;33583 -1;3366\
    1 -1;33739 -1;33830 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06397 R004.1464;24710 R004.1527;25191 R004.1481;24928 R004.1505;25390 R004.1533;27489 R004.151\
    7;28366 R004.1483;27865 R004.1506;29037 R004.1534;28477 R004.1523;28587 R004.1485;29136 R004.1\
    507;29268 R004.1486;31406 R004.1518;31472 R004.1487;31768 R004.1508;31846 R004.1488;32153 R004\
    .1535;32209 R004.1489;32641 R004.1509;32707 R004.1490;33118 R004.1519;33160 R004.1491;33226 R0\
    04.1510;33304 R004.1492;33335 R004.1524;33373 R004.1493;33439 R004.1511;33517 R004.1494;33583 \
    R004.1520;33661 R004.1495;33739 R004.1512;33830 R004.1496"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02795 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-305637) 67108864, degreeTerms% "02795 1;02799 -\
    1;06409 -1;07871 -1;10220 -1;10731 -1;10417 -1;11260 -1;13627 -1;14055 -1;12649 -1;13192 -1;13\
    665 -1;14106 -1;14687 -1;14885 -1;15130 -1;15292 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02799 P000.0048;06409 P000.0065;07871 P000.0050;10220 P000.0066;10731 P000.0052;10417 P000.006\
    7;11260 P000.0054;13627 P000.0068;14055 P000.0056;12649 P000.0069;13192 P000.0058;13665 P000.0\
    070;14106 P000.0060;14687 P000.0071;14885 P000.0062;15130 P000.0072;15292 P000.0064"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02795 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-115389) 16777216, degreeTerms% "02795 1;02804 -\
    1;05691 -1;07871 -1;07914 -1;10731 -1;10056 -1;11260 -1;13143 -1;14055 -1;10114 -1;13192 -1;11\
    343 -1;14106 -1;14603 -1;14885 -1;14958 -1;15292 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02804 P000.0048;05691 P000.0049;07871 P000.0050;07914 P000.0051;10731 P000.0052;10056 P000.005\
    3;11260 P000.0054;13143 P000.0055;14055 P000.0056;10114 P000.0057;13192 P000.0058;11343 P000.0\
    059;14106 P000.0060;14603 P000.0061;14885 P000.0062;14958 P000.0063;15292 P000.0064"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02795 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-269489) 67108864, degreeTerms% "02795 1;02798 \
    -1;06589 -1;10220 -1;07914 -1;10731 -1;12591 -1;13627 -1;13143 -1;14055 -1;10659 -1;13665 -1;1\
    1343 -1;14106 -1;14782 -1;15130 -1;14958 -1;15292 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02798 P000.0048;06589 P000.0073;07914 P000.0051;10220 P000.0066;10731 P000.0052;12591 P000.007\
    4;13143 P000.0055;13627 P000.0068;14055 P000.0056;10659 P000.0075;11343 P000.0059;13665 P000.0\
    070;14106 P000.0060;14782 P000.0076;14958 P000.0063;15130 P000.0072;15292 P000.0064"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02795 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-534621) 67108864, degreeTerms% "02795 1;02797 \
    -1;08807 -1;10417 -1;10056 -1;11260 -1;12591 -1;13627 -1;13143 -1;14055 -1;13602 -1;14687 -1;1\
    4603 -1;14885 -1;14782 -1;15130 -1;14958 -1;15292 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02797 P000.0048;08807 P000.0077;10056 P000.0053;10417 P000.0067;11260 P000.0054;12591 P000.007\
    4;13143 P000.0055;13627 P000.0068;14055 P000.0056;13602 P000.0078;14603 P000.0061;14687 P000.0\
    071;14885 P000.0062;14782 P000.0076;14958 P000.0063;15130 P000.0072;15292 P000.0064"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02795 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-254103) 67108864, degreeTerms% "02795 1;02796 \
    -1;08841 -1;12649 -1;10114 -1;13192 -1;10659 -1;13665 -1;11343 -1;14106 -1;13602 -1;14687 -1;1\
    4603 -1;14885 -1;14782 -1;15130 -1;14958 -1;15292 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02796 P000.0048;08841 P000.0079;10114 P000.0057;12649 P000.0069;13192 P000.0058;10659 P000.007\
    5;11343 P000.0059;13665 P000.0070;14106 P000.0060;13602 P000.0078;14603 P000.0061;14687 P000.0\
    071;14885 P000.0062;14782 P000.0076;14958 P000.0063;15130 P000.0072;15292 P000.0064"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06403 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (135779) 67108864, degreeTerms% "06403 1;06409 -\
    1;16579 -1;17352 -1;18678 -1;19660 -1;18736 -1;19760 -1;23010 -1;23370 -1;22281 -1;24364 -1;25\
    920 -1;26905 -1;26316 -1;27118 -1;30585 -1;31095 -1;25192 -1;25392 -1;28367 -1;29039 -1;28588 \
    -1;29269 -1;31473 -1;31847 -1;32276 -1;32786 -1;33239 -1;33886 -1;33452 -1;33983 -1;34159 -1;3\
    4355 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06409 R004.1546;16579 R004.1547;17352 R004.1548;18678 R004.1549;19660 R004.1550;18736 R004.155\
    1;19760 R004.1552;23010 R004.1553;23370 R004.1554;22281 R004.1555;24364 R004.1556;25920 R004.1\
    557;26905 R004.1558;26316 R004.1559;27118 R004.1560;30585 R004.1561;31095 R004.1562;25192 R004\
    .1563;25392 R004.1564;28367 R004.1565;29039 R004.1566;28588 R004.1567;29269 R004.1568;31473 R0\
    04.1569;31847 R004.1570;32276 R004.1571;32786 R004.1572;33239 R004.1573;33886 R004.1574;33452 \
    R004.1575;33983 R004.1576;34159 R004.1577;34355 R004.1578"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06403 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (45849) 67108864, degreeTerms% "06403 1;0640\
    8 -1;16969 -1;17352 -1;19466 -1;19660 -1;19550 -1;19760 -1;23280 -1;23370 -1;24237 -1;2436\
    4 -1;26652 -1;26905 -1;27014 -1;27118 -1;31017 -1;31095 -1;24931 -1;25392 -1;27868 -1;2903\
    9 -1;29137 -1;29269 -1;31769 -1;31847 -1;32708 -1;32786 -1;33831 -1;33886 -1;33932 -1;3398\
    3 -1;34250 -1;34355 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06408 R004.1546;16969 R004.1579;17352 R004.1548;19466 R004.1580;19660 R004.1550;19550 R004.158\
    1;19760 R004.1552;23280 R004.1582;23370 R004.1554;24237 R004.1583;24364 R004.1556;26652 R004.1\
    584;26905 R004.1558;27014 R004.1585;27118 R004.1560;31017 R004.1586;31095 R004.1562;24931 R004\
    .1587;25392 R004.1564;27868 R004.1588;29039 R004.1566;29137 R004.1589;29269 R004.1568;31769 R0\
    04.1590;31847 R004.1570;32708 R004.1591;32786 R004.1572;33831 R004.1592;33886 R004.1574;33932 \
    R004.1593;33983 R004.1576;34250 R004.1594;34355 R004.1578"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06403 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-32539) 8388608, degreeTerms% "06403 1;0640\
    7 -1;18411 -1;18678 -1;19466 -1;19660 -1;22754 -1;23010 -1;23280 -1;23370 -1;25793 -1;2592\
    0 -1;26652 -1;26905 -1;30519 -1;30585 -1;31017 -1;31095 -1;27726 -1;28367 -1;27868 -1;2903\
    9 -1;31407 -1;31473 -1;31769 -1;31847 -1;33161 -1;33239 -1;33831 -1;33886 -1;34068 -1;3415\
    9 -1;34250 -1;34355 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06407 R004.1546;18411 R004.1595;18678 R004.1549;19466 R004.1580;19660 R004.1550;22754 R004.159\
    6;23010 R004.1553;23280 R004.1582;23370 R004.1554;25793 R004.1597;25920 R004.1557;26652 R004.1\
    584;26905 R004.1558;30519 R004.1598;30585 R004.1561;31017 R004.1586;31095 R004.1562;27726 R004\
    .1599;28367 R004.1565;27868 R004.1588;29039 R004.1566;31407 R005.1600;31473 R004.1569;31769 R0\
    04.1590;31847 R004.1570;33161 R005.1601;33239 R004.1573;33831 R004.1592;33886 R004.1574;34068 \
    R005.1602;34159 R004.1577;34250 R004.1594;34355 R004.1578"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07312
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07328


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06403 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-267413) 33554432, degreeTerms% "06403 1;06406 -\
    1;18512 -1;18736 -1;19550 -1;19760 -1;22754 -1;23010 -1;23280 -1;23370 -1;26161 -1;26316 -1;27\
    014 -1;27118 -1;30519 -1;30585 -1;31017 -1;31095 -1;28478 -1;28588 -1;29137 -1;29269 -1;31407 \
    -1;31473 -1;31769 -1;31847 -1;33374 -1;33452 -1;33932 -1;33983 -1;34068 -1;34159 -1;34250 -1;3\
    4355 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06406 R004.1546;18512 R005.1603;18736 R004.1551;19550 R004.1581;19760 R004.1552;22754 R004.159\
    6;23010 R004.1553;23280 R004.1582;23370 R004.1554;26161 R005.1604;26316 R004.1559;27014 R004.1\
    585;27118 R004.1560;30519 R004.1598;30585 R004.1561;31017 R004.1586;31095 R004.1562;28478 R005\
    .1605;28588 R004.1567;29137 R004.1589;29269 R004.1568;31407 R005.1600;31473 R004.1569;31769 R0\
    04.1590;31847 R004.1570;33374 R005.1606;33452 R004.1575;33932 R004.1593;33983 R004.1576;34068 \
    R005.1602;34159 R004.1577;34250 R004.1594;34355 R004.1578"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06403 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-163499) 67108864, degreeTerms% "06403 1;06405 -\
    1;21867 -1;22281 -1;24237 -1;24364 -1;25793 -1;25920 -1;26652 -1;26905 -1;26161 -1;26316 -1;27\
    014 -1;27118 -1;30519 -1;30585 -1;31017 -1;31095 -1;32210 -1;32276 -1;32708 -1;32786 -1;33161 \
    -1;33239 -1;33831 -1;33886 -1;33374 -1;33452 -1;33932 -1;33983 -1;34068 -1;34159 -1;34250 -1;3\
    4355 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06405 R004.1546;21867 R005.1607;22281 R004.1555;24237 R004.1583;24364 R004.1556;25793 R004.159\
    7;25920 R004.1557;26652 R004.1584;26905 R004.1558;26161 R005.1604;26316 R004.1559;27014 R004.1\
    585;27118 R004.1560;30519 R004.1598;30585 R004.1561;31017 R004.1586;31095 R004.1562;32210 R005\
    .1608;32276 R004.1571;32708 R004.1591;32786 R004.1572;33161 R005.1601;33239 R004.1573;33831 R0\
    04.1592;33886 R004.1574;33374 R005.1606;33452 R004.1575;33932 R004.1593;33983 R004.1576;34068 \
    R005.1602;34159 R004.1577;34250 R004.1594;34355 R004.1578"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06403 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-824725) 67108864, degreeTerms% "06403 1;06404 -\
    1;24711 -1;25192 -1;24931 -1;25392 -1;27726 -1;28367 -1;27868 -1;29039 -1;28478 -1;28588 -1;29\
    137 -1;29269 -1;31407 -1;31473 -1;31769 -1;31847 -1;32210 -1;32276 -1;32708 -1;32786 -1;33161 \
    -1;33239 -1;33831 -1;33886 -1;33374 -1;33452 -1;33932 -1;33983 -1;34068 -1;34159 -1;34250 -1;3\
    4355 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06404 R004.1546;24711 R005.1609;25192 R004.1563;24931 R004.1587;25392 R004.1564;27726 R004.159\
    9;28367 R004.1565;27868 R004.1588;29039 R004.1566;28478 R005.1605;28588 R004.1567;29137 R004.1\
    589;29269 R004.1568;31407 R005.1600;31473 R004.1569;31769 R004.1590;31847 R004.1570;32210 R005\
    .1608;32276 R004.1571;32708 R004.1591;32786 R004.1572;33161 R005.1601;33239 R004.1573;33831 R0\
    04.1592;33886 R004.1574;33374 R005.1606;33452 R004.1575;33932 R004.1593;33983 R004.1576;34068 \
    R005.1602;34159 R004.1577;34250 R004.1594;34355 R004.1578"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02871 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-452905) 16777216, degreeTerms% "02871 1;02875 -\
    1;06416 -1;07896 -1;10225 -1;10764 -1;10424 -1;11286 -1;13634 -1;14081 -1;12656 -1;13211 -1;13\
    685 -1;14133 -1;14708 -1;14925 -1;15180 -1;15342 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02875 P000.0048;06416 P000.0065;07896 P000.0050;10225 P000.0087;10764 P000.0052;10424 P000.006\
    7;11286 P000.0054;13634 P000.0088;14081 P000.0056;12656 P000.0089;13211 P000.0058;13685 P000.0\
    070;14133 P000.0060;14708 P000.0090;14925 P000.0062;15180 P000.0072;15342 P000.0064"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02871 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-67727) 67108864, degreeTerms% "02871 1;0288\
    0 -1;05724 -1;07896 -1;07933 -1;10764 -1;10089 -1;11286 -1;13168 -1;14081 -1;10127 -1;1321\
    1 -1;11363 -1;14133 -1;14620 -1;14925 -1;14998 -1;15342 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02880 P000.0048;05724 P000.0049;07896 P000.0050;07933 P000.0051;10764 P000.0052;10089 P000.005\
    3;11286 P000.0054;13168 P000.0055;14081 P000.0056;10127 P000.0057;13211 P000.0058;11363 P000.0\
    059;14133 P000.0060;14620 P000.0081;14925 P000.0062;14998 P000.0063;15342 P000.0064"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02871 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-874535) 67108864, degreeTerms% "02871 1;02874 -\
    1;06484 -1;10225 -1;07933 -1;10764 -1;12619 -1;13634 -1;13168 -1;14081 -1;10505 -1;13685 -1;11\
    363 -1;14133 -1;14796 -1;15180 -1;14998 -1;15342 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02874 P000.0048;06484 P000.0073;07933 P000.0051;10225 P000.0087;10764 P000.0052;12619 P000.007\
    4;13168 P000.0055;13634 P000.0088;14081 P000.0056;10505 P000.0075;11363 P000.0059;13685 P000.0\
    070;14133 P000.0060;14796 P000.0076;14998 P000.0063;15180 P000.0072;15342 P000.0064"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02871 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-488415) 67108864, degreeTerms% "02871 1;02873 -\
    1;08828 -1;10424 -1;10089 -1;11286 -1;12619 -1;13634 -1;13168 -1;14081 -1;13614 -1;14708 -1;14\
    620 -1;14925 -1;14796 -1;15180 -1;14998 -1;15342 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02873 P000.0048;08828 P000.0077;10089 P000.0053;10424 P000.0067;11286 P000.0054;12619 P000.007\
    4;13168 P000.0055;13634 P000.0088;14081 P000.0056;13614 P000.0078;14620 P000.0081;14708 P000.0\
    090;14925 P000.0062;14796 P000.0076;14998 P000.0063;15180 P000.0072;15342 P000.0064"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02871 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-44053) 8388608, degreeTerms% "02871 1;02872 -1;\
    08855 -1;12656 -1;10127 -1;13211 -1;10505 -1;13685 -1;11363 -1;14133 -1;13614 -1;14708 -1;1462\
    0 -1;14925 -1;14796 -1;15180 -1;14998 -1;15342 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02872 P000.0048;08855 P000.0079;10127 P000.0057;12656 P000.0089;13211 P000.0058;10505 P000.007\
    5;11363 P000.0059;13685 P000.0070;14133 P000.0060;13614 P000.0078;14620 P000.0081;14708 P000.0\
    090;14925 P000.0062;14796 P000.0076;14998 P000.0063;15180 P000.0072;15342 P000.0064"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06410 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-610935) 16777216, degreeTerms% "06410 1;06416 -\
    1;16580 -1;17353 -1;18679 -1;19661 -1;18737 -1;19761 -1;23011 -1;23371 -1;22282 -1;24365 -1;25\
    921 -1;26906 -1;26319 -1;27120 -1;30587 -1;31097 -1;25194 -1;25394 -1;28369 -1;29041 -1;28590 \
    -1;29271 -1;31475 -1;31849 -1;32277 -1;32787 -1;33240 -1;33887 -1;33453 -1;33984 -1;34160 -1;3\
    4356 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06416 R004.1546;16580 R004.1547;17353 R004.1548;18679 R004.1549;19661 R004.1550;18737 R004.155\
    1;19761 R004.1552;23011 R004.1553;23371 R004.1554;22282 R004.1555;24365 R004.1556;25921 R004.1\
    557;26906 R004.1558;26319 R004.1559;27120 R004.1560;30587 R004.1561;31097 R004.1562;25194 R004\
    .1563;25394 R004.1564;28369 R004.1565;29041 R004.1566;28590 R004.1567;29271 R004.1568;31475 R0\
    04.1569;31849 R004.1570;32277 R004.1571;32787 R004.1572;33240 R004.1573;33887 R004.1574;33453 \
    R004.1575;33984 R004.1576;34160 R004.1577;34356 R004.1578"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06410 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1069153) 67108864, degreeTerms% "06410 1;06\
    415 -1;16974 -1;17353 -1;19467 -1;19661 -1;19551 -1;19761 -1;23281 -1;23371 -1;24238 -1;24\
    365 -1;26653 -1;26906 -1;27015 -1;27120 -1;31018 -1;31097 -1;24936 -1;25394 -1;27873 -1;29\
    041 -1;29138 -1;29271 -1;31770 -1;31849 -1;32709 -1;32787 -1;33832 -1;33887 -1;33933 -1;33\
    984 -1;34251 -1;34356 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06415 R004.1546;16974 R004.1579;17353 R004.1548;19467 R004.1580;19661 R004.1550;19551 R004.158\
    1;19761 R004.1552;23281 R004.1582;23371 R004.1554;24238 R004.1583;24365 R004.1556;26653 R004.1\
    584;26906 R004.1558;27015 R005.1610;27120 R004.1560;31018 R004.1586;31097 R004.1562;24936 R004\
    .1587;25394 R004.1564;27873 R004.1588;29041 R004.1566;29138 R004.1589;29271 R004.1568;31770 R0\
    04.1590;31849 R004.1570;32709 R004.1591;32787 R004.1572;33832 R004.1592;33887 R004.1574;33933 \
    R004.1593;33984 R004.1576;34251 R004.1594;34356 R004.1578"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06410 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1834005) 67108864, degreeTerms% "06410 1;0\
    6414 -1;18407 -1;18679 -1;19467 -1;19661 -1;22755 -1;23011 -1;23281 -1;23371 -1;25784 -1;2\
    5921 -1;26653 -1;26906 -1;30520 -1;30587 -1;31018 -1;31097 -1;27730 -1;28369 -1;27873 -1;2\
    9041 -1;31408 -1;31475 -1;31770 -1;31849 -1;33162 -1;33240 -1;33832 -1;33887 -1;34069 -1;3\
    4160 -1;34251 -1;34356 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06414 R004.1546;18407 R004.1595;18679 R004.1549;19467 R004.1580;19661 R004.1550;22755 R004.159\
    6;23011 R004.1553;23281 R004.1582;23371 R004.1554;25784 R004.1597;25921 R004.1557;26653 R004.1\
    584;26906 R004.1558;30520 R004.1598;30587 R004.1561;31018 R004.1586;31097 R004.1562;27730 R004\
    .1599;28369 R004.1565;27873 R004.1588;29041 R004.1566;31408 R005.1600;31475 R004.1569;31770 R0\
    04.1590;31849 R004.1570;33162 R005.1601;33240 R004.1573;33832 R004.1592;33887 R004.1574;34069 \
    R005.1602;34160 R004.1577;34251 R004.1594;34356 R004.1578"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06410 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-251041) 16777216, degreeTerms% "06410 1;06\
    413 -1;18513 -1;18737 -1;19551 -1;19761 -1;22755 -1;23011 -1;23281 -1;23371 -1;26163 -1;26\
    319 -1;27015 -1;27120 -1;30520 -1;30587 -1;31018 -1;31097 -1;28479 -1;28590 -1;29138 -1;29\
    271 -1;31408 -1;31475 -1;31770 -1;31849 -1;33375 -1;33453 -1;33933 -1;33984 -1;34069 -1;34\
    160 -1;34251 -1;34356 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06413 R004.1546;18513 R005.1603;18737 R004.1551;19551 R004.1581;19761 R004.1552;22755 R004.159\
    6;23011 R004.1553;23281 R004.1582;23371 R004.1554;26163 R005.1604;26319 R004.1559;27015 R005.1\
    610;27120 R004.1560;30520 R004.1598;30587 R004.1561;31018 R004.1586;31097 R004.1562;28479 R005\
    .1605;28590 R004.1567;29138 R004.1589;29271 R004.1568;31408 R005.1600;31475 R004.1569;31770 R0\
    04.1590;31849 R004.1570;33375 R005.1606;33453 R004.1575;33933 R004.1593;33984 R004.1576;34069 \
    R005.1602;34160 R004.1577;34251 R004.1594;34356 R004.1578"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06410 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-375359) 33554432, degreeTerms% "06410 1;06\
    412 -1;21868 -1;22282 -1;24238 -1;24365 -1;25784 -1;25921 -1;26653 -1;26906 -1;26163 -1;26\
    319 -1;27015 -1;27120 -1;30520 -1;30587 -1;31018 -1;31097 -1;32211 -1;32277 -1;32709 -1;32\
    787 -1;33162 -1;33240 -1;33832 -1;33887 -1;33375 -1;33453 -1;33933 -1;33984 -1;34069 -1;34\
    160 -1;34251 -1;34356 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06412 R004.1546;21868 R005.1607;22282 R004.1555;24238 R004.1583;24365 R004.1556;25784 R004.159\
    7;25921 R004.1557;26653 R004.1584;26906 R004.1558;26163 R005.1604;26319 R004.1559;27015 R005.1\
    610;27120 R004.1560;30520 R004.1598;30587 R004.1561;31018 R004.1586;31097 R004.1562;32211 R005\
    .1608;32277 R004.1571;32709 R004.1591;32787 R004.1572;33162 R005.1601;33240 R004.1573;33832 R0\
    04.1592;33887 R004.1574;33375 R005.1606;33453 R004.1575;33933 R004.1593;33984 R004.1576;34069 \
    R005.1602;34160 R004.1577;34251 R004.1594;34356 R004.1578"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06410 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-137699) 16777216, degreeTerms% "06410 1;06\
    411 -1;24716 -1;25194 -1;24936 -1;25394 -1;27730 -1;28369 -1;27873 -1;29041 -1;28479 -1;28\
    590 -1;29138 -1;29271 -1;31408 -1;31475 -1;31770 -1;31849 -1;32211 -1;32277 -1;32709 -1;32\
    787 -1;33162 -1;33240 -1;33832 -1;33887 -1;33375 -1;33453 -1;33933 -1;33984 -1;34069 -1;34\
    160 -1;34251 -1;34356 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06411 R004.1546;24716 R005.1609;25194 R004.1563;24936 R004.1587;25394 R004.1564;27730 R004.159\
    9;28369 R004.1565;27873 R004.1588;29041 R004.1566;28479 R005.1605;28590 R004.1567;29138 R004.1\
    589;29271 R004.1568;31408 R005.1600;31475 R004.1569;31770 R004.1590;31849 R004.1570;32211 R005\
    .1608;32277 R004.1571;32709 R004.1591;32787 R004.1572;33162 R005.1601;33240 R004.1573;33832 R0\
    04.1592;33887 R004.1574;33375 R005.1606;33453 R004.1575;33933 R004.1593;33984 R004.1576;34069 \
    R005.1602;34160 R004.1577;34251 R004.1594;34356 R004.1578"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02892 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-231025) 33554432, degreeTerms% "02892 1;02896 \
    -1;06423 -1;07903 -1;10239 -1;10778 -1;10438 -1;11292 -1;13648 -1;14087 -1;12599 -1;13224 -1;1\
    3712 -1;14161 -1;14701 -1;14932 -1;15187 -1;15349 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02896 P000.0048;06423 P000.0065;07903 P000.0050;10239 P000.0087;10778 P000.0052;10438 P000.006\
    7;11292 P000.0054;13648 P000.0088;14087 P000.0056;12599 P000.0089;13224 P000.0058;13712 P000.0\
    070;14161 P000.0060;14701 P000.0090;14932 P000.0062;15187 P000.0072;15349 P000.0064"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02892 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-520507) 67108864, degreeTerms% "02892 1;02901 \
    -1;05731 -1;07903 -1;07946 -1;10778 -1;10096 -1;11292 -1;13174 -1;14087 -1;10127 -1;13224 -1;1\
    1384 -1;14161 -1;14620 -1;14932 -1;15012 -1;15349 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02901 P000.0048;05731 P000.0049;07903 P000.0050;07946 P000.0051;10778 P000.0052;10096 P000.005\
    3;11292 P000.0054;13174 P000.0055;14087 P000.0056;10127 P000.0083;13224 P000.0058;11384 P000.0\
    059;14161 P000.0060;14620 P000.0061;14932 P000.0062;15012 P000.0063;15349 P000.0064"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07328
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07344


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02892 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-121549) 33554432, degreeTerms% "02892 1;02895 -\
    1;06610 -1;10239 -1;07946 -1;10778 -1;12626 -1;13648 -1;13174 -1;14087 -1;10673 -1;13712 -1;11\
    384 -1;14161 -1;14821 -1;15187 -1;15012 -1;15349 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02895 P000.0048;06610 P000.0073;07946 P000.0051;10239 P000.0087;10778 P000.0052;12626 P000.007\
    4;13174 P000.0055;13648 P000.0088;14087 P000.0056;10673 P000.0075;11384 P000.0059;13712 P000.0\
    070;14161 P000.0060;14821 P000.0076;15012 P000.0063;15187 P000.0072;15349 P000.0064"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02892 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-15737) 4194304, degreeTerms% "02892 1;02894 -1;\
    08835 -1;10438 -1;10096 -1;11292 -1;12626 -1;13648 -1;13174 -1;14087 -1;13554 -1;14701 -1;1462\
    0 -1;14932 -1;14821 -1;15187 -1;15012 -1;15349 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02894 P000.0048;08835 P000.0077;10096 P000.0053;10438 P000.0067;11292 P000.0054;12626 P000.007\
    4;13174 P000.0055;13648 P000.0088;14087 P000.0056;13554 P000.0086;14620 P000.0061;14701 P000.0\
    090;14932 P000.0062;14821 P000.0076;15012 P000.0063;15187 P000.0072;15349 P000.0064"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02892 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (49173) 67108864, degreeTerms% "02892 1;02893 -1;\
    08736 -1;12599 -1;10127 -1;13224 -1;10673 -1;13712 -1;11384 -1;14161 -1;13554 -1;14701 -1;1462\
    0 -1;14932 -1;14821 -1;15187 -1;15012 -1;15349 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02893 P000.0048;08736 P000.0079;10127 P000.0083;12599 P000.0089;13224 P000.0058;10673 P000.007\
    5;11384 P000.0059;13712 P000.0070;14161 P000.0060;13554 P000.0086;14620 P000.0061;14701 P000.0\
    090;14932 P000.0062;14821 P000.0076;15012 P000.0063;15187 P000.0072;15349 P000.0064"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06417 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-120657) 16777216, degreeTerms% "06417 1;06423 -\
    1;16581 -1;17354 -1;18681 -1;19663 -1;18739 -1;19762 -1;23013 -1;23372 -1;22272 -1;24366 -1;25\
    923 -1;26908 -1;26318 -1;27121 -1;30588 -1;31098 -1;25195 -1;25396 -1;28371 -1;29043 -1;28592 \
    -1;29273 -1;31477 -1;31851 -1;32278 -1;32788 -1;33241 -1;33888 -1;33454 -1;33985 -1;34161 -1;3\
    4357 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06423 R004.1546;16581 R004.1547;17354 R004.1548;18681 R004.1549;19663 R004.1550;18739 R004.155\
    1;19762 R004.1552;23013 R004.1553;23372 R004.1554;22272 R004.1555;24366 R004.1556;25923 R004.1\
    557;26908 R004.1558;26318 R004.1559;27121 R004.1560;30588 R004.1561;31098 R004.1562;25195 R004\
    .1563;25396 R004.1564;28371 R004.1565;29043 R004.1566;28592 R004.1567;29273 R004.1568;31477 R0\
    04.1569;31851 R004.1570;32278 R004.1571;32788 R004.1572;33241 R004.1573;33888 R004.1574;33454 \
    R004.1575;33985 R004.1576;34161 R004.1577;34357 R004.1578"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06417 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (440229) 67108864, degreeTerms% "06417 1;0642\
    2 -1;16975 -1;17354 -1;19468 -1;19663 -1;19552 -1;19762 -1;23282 -1;23372 -1;24238 -1;2436\
    6 -1;26654 -1;26908 -1;27015 -1;27121 -1;31019 -1;31098 -1;24938 -1;25396 -1;27875 -1;2904\
    3 -1;29140 -1;29273 -1;31772 -1;31851 -1;32710 -1;32788 -1;33833 -1;33888 -1;33934 -1;3398\
    5 -1;34252 -1;34357 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06422 R004.1546;16975 R004.1579;17354 R004.1548;19468 R004.1580;19663 R004.1550;19552 R004.158\
    1;19762 R004.1552;23282 R004.1582;23372 R004.1554;24238 R005.1611;24366 R004.1556;26654 R004.1\
    584;26908 R004.1558;27015 R004.1585;27121 R004.1560;31019 R004.1586;31098 R004.1562;24938 R004\
    .1587;25396 R004.1564;27875 R004.1588;29043 R004.1566;29140 R004.1589;29273 R004.1568;31772 R0\
    04.1590;31851 R004.1570;32710 R004.1591;32788 R004.1572;33833 R004.1592;33888 R004.1574;33934 \
    R004.1593;33985 R004.1576;34252 R004.1594;34357 R004.1578"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06417 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-9293) 1048576, degreeTerms% "06417 1;06421 \
    -1;18412 -1;18681 -1;19468 -1;19663 -1;22756 -1;23013 -1;23282 -1;23372 -1;25794 -1;25923 \
    -1;26654 -1;26908 -1;30521 -1;30588 -1;31019 -1;31098 -1;27732 -1;28371 -1;27875 -1;29043 \
    -1;31410 -1;31477 -1;31772 -1;31851 -1;33163 -1;33241 -1;33833 -1;33888 -1;34070 -1;34161 \
    -1;34252 -1;34357 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06421 R004.1546;18412 R004.1595;18681 R004.1549;19468 R004.1580;19663 R004.1550;22756 R004.159\
    6;23013 R004.1553;23282 R004.1582;23372 R004.1554;25794 R004.1597;25923 R004.1557;26654 R004.1\
    584;26908 R004.1558;30521 R004.1598;30588 R004.1561;31019 R004.1586;31098 R004.1562;27732 R004\
    .1599;28371 R004.1565;27875 R004.1588;29043 R004.1566;31410 R005.1600;31477 R004.1569;31772 R0\
    04.1590;31851 R004.1570;33163 R005.1601;33241 R004.1573;33833 R004.1592;33888 R004.1574;34070 \
    R005.1602;34161 R004.1577;34252 R004.1594;34357 R004.1578"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06417 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-52521) 33554432, degreeTerms% "06417 1;0642\
    0 -1;18514 -1;18739 -1;19552 -1;19762 -1;22756 -1;23013 -1;23282 -1;23372 -1;26162 -1;2631\
    8 -1;27015 -1;27121 -1;30521 -1;30588 -1;31019 -1;31098 -1;28481 -1;28592 -1;29140 -1;2927\
    3 -1;31410 -1;31477 -1;31772 -1;31851 -1;33376 -1;33454 -1;33934 -1;33985 -1;34070 -1;3416\
    1 -1;34252 -1;34357 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06420 R004.1546;18514 R005.1603;18739 R004.1551;19552 R004.1581;19762 R004.1552;22756 R004.159\
    6;23013 R004.1553;23282 R004.1582;23372 R004.1554;26162 R005.1604;26318 R004.1559;27015 R004.1\
    585;27121 R004.1560;30521 R004.1598;30588 R004.1561;31019 R004.1586;31098 R004.1562;28481 R005\
    .1605;28592 R004.1567;29140 R004.1589;29273 R004.1568;31410 R005.1600;31477 R004.1569;31772 R0\
    04.1590;31851 R004.1570;33376 R005.1606;33454 R004.1575;33934 R004.1593;33985 R004.1576;34070 \
    R005.1602;34161 R004.1577;34252 R004.1594;34357 R004.1578"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06417 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-59443) 67108864, degreeTerms% "06417 1;0641\
    9 -1;21859 -1;22272 -1;24238 -1;24366 -1;25794 -1;25923 -1;26654 -1;26908 -1;26162 -1;2631\
    8 -1;27015 -1;27121 -1;30521 -1;30588 -1;31019 -1;31098 -1;32212 -1;32278 -1;32710 -1;3278\
    8 -1;33163 -1;33241 -1;33833 -1;33888 -1;33376 -1;33454 -1;33934 -1;33985 -1;34070 -1;3416\
    1 -1;34252 -1;34357 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06419 R004.1546;21859 R005.1607;22272 R004.1555;24238 R005.1611;24366 R004.1556;25794 R004.159\
    7;25923 R004.1557;26654 R004.1584;26908 R004.1558;26162 R005.1604;26318 R004.1559;27015 R004.1\
    585;27121 R004.1560;30521 R004.1598;30588 R004.1561;31019 R004.1586;31098 R004.1562;32212 R005\
    .1608;32278 R004.1571;32710 R004.1591;32788 R004.1572;33163 R005.1601;33241 R004.1573;33833 R0\
    04.1592;33888 R004.1574;33376 R005.1606;33454 R004.1575;33934 R004.1593;33985 R004.1576;34070 \
    R005.1602;34161 R004.1577;34252 R004.1594;34357 R004.1578"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06417 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-2142057) 67108864, degreeTerms% "06417 1;06\
    418 -1;24717 -1;25195 -1;24938 -1;25396 -1;27732 -1;28371 -1;27875 -1;29043 -1;28481 -1;28\
    592 -1;29140 -1;29273 -1;31410 -1;31477 -1;31772 -1;31851 -1;32212 -1;32278 -1;32710 -1;32\
    788 -1;33163 -1;33241 -1;33833 -1;33888 -1;33376 -1;33454 -1;33934 -1;33985 -1;34070 -1;34\
    161 -1;34252 -1;34357 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06418 R004.1546;24717 R005.1609;25195 R004.1563;24938 R004.1587;25396 R004.1564;27732 R004.159\
    9;28371 R004.1565;27875 R004.1588;29043 R004.1566;28481 R005.1605;28592 R004.1567;29140 R004.1\
    589;29273 R004.1568;31410 R005.1600;31477 R004.1569;31772 R004.1590;31851 R004.1570;32212 R005\
    .1608;32278 R004.1571;32710 R004.1591;32788 R004.1572;33163 R005.1601;33241 R004.1573;33833 R0\
    04.1592;33888 R004.1574;33376 R005.1606;33454 R004.1575;33934 R004.1593;33985 R004.1576;34070 \
    R005.1602;34161 R004.1577;34252 R004.1594;34357 R004.1578"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06424 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (289611) 67108864, degreeTerms% "06424 1;0643\
    0 -1;16582 -1;17355 -1;18682 -1;19664 -1;18740 -1;19763 -1;23014 -1;23373 -1;22284 -1;2436\
    7 -1;25924 -1;26909 -1;26320 -1;27122 -1;30589 -1;31099 -1;25193 -1;25395 -1;28370 -1;2904\
    2 -1;28591 -1;29272 -1;31476 -1;31850 -1;32279 -1;32789 -1;33242 -1;33889 -1;33455 -1;3398\
    6 -1;34162 -1;34358 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06430 R004.1546;16582 R004.1547;17355 R004.1548;18682 R004.1549;19664 R004.1550;18740 R004.155\
    1;19763 R004.1552;23014 R004.1553;23373 R004.1554;22284 R004.1555;24367 R004.1556;25924 R004.1\
    557;26909 R004.1558;26320 R004.1559;27122 R004.1560;30589 R004.1561;31099 R004.1562;25193 R004\
    .1563;25395 R004.1564;28370 R004.1565;29042 R004.1566;28591 R004.1567;29272 R004.1568;31476 R0\
    04.1569;31850 R004.1570;32279 R004.1571;32789 R004.1572;33242 R004.1573;33889 R004.1574;33455 \
    R004.1575;33986 R004.1576;34162 R004.1577;34358 R004.1578"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06424 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (286515) 33554432, degreeTerms% "06424 1;06429 -\
    1;16976 -1;17355 -1;19469 -1;19664 -1;19553 -1;19763 -1;23283 -1;23373 -1;24239 -1;24367 -1;26\
    655 -1;26909 -1;27016 -1;27122 -1;31020 -1;31099 -1;24937 -1;25395 -1;27874 -1;29042 -1;29139 \
    -1;29272 -1;31771 -1;31850 -1;32711 -1;32789 -1;33834 -1;33889 -1;33935 -1;33986 -1;34253 -1;3\
    4358 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06429 R004.1546;16976 R004.1579;17355 R004.1548;19469 R004.1580;19664 R004.1550;19553 R004.158\
    1;19763 R004.1552;23283 R004.1582;23373 R004.1554;24239 R004.1583;24367 R004.1556;26655 R004.1\
    584;26909 R004.1558;27016 R004.1585;27122 R004.1560;31020 R004.1586;31099 R004.1562;24937 R004\
    .1587;25395 R004.1564;27874 R004.1588;29042 R004.1566;29139 R004.1589;29272 R004.1568;31771 R0\
    04.1590;31850 R004.1570;32711 R004.1591;32789 R004.1572;33834 R004.1592;33889 R004.1574;33935 \
    R004.1593;33986 R004.1576;34253 R004.1594;34358 R004.1578"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06424 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-59499) 8388608, degreeTerms% "06424 1;0642\
    8 -1;18413 -1;18682 -1;19469 -1;19664 -1;22757 -1;23014 -1;23283 -1;23373 -1;25795 -1;2592\
    4 -1;26655 -1;26909 -1;30522 -1;30589 -1;31020 -1;31099 -1;27731 -1;28370 -1;27874 -1;2904\
    2 -1;31409 -1;31476 -1;31771 -1;31850 -1;33164 -1;33242 -1;33834 -1;33889 -1;34071 -1;3416\
    2 -1;34253 -1;34358 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06428 R004.1546;18413 R004.1595;18682 R004.1549;19469 R004.1580;19664 R004.1550;22757 R004.159\
    6;23014 R004.1553;23283 R004.1582;23373 R004.1554;25795 R004.1597;25924 R004.1557;26655 R004.1\
    584;26909 R004.1558;30522 R004.1598;30589 R004.1561;31020 R004.1586;31099 R004.1562;27731 R004\
    .1599;28370 R004.1565;27874 R004.1588;29042 R004.1566;31409 R005.1600;31476 R004.1569;31771 R0\
    04.1590;31850 R004.1570;33164 R005.1601;33242 R004.1573;33834 R004.1592;33889 R004.1574;34071 \
    R005.1602;34162 R004.1577;34253 R004.1594;34358 R004.1578"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06424 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-27635) 16777216, degreeTerms% "06424 1;06427 -\
    1;18515 -1;18740 -1;19553 -1;19763 -1;22757 -1;23014 -1;23283 -1;23373 -1;26164 -1;26320 -1;27\
    016 -1;27122 -1;30522 -1;30589 -1;31020 -1;31099 -1;28480 -1;28591 -1;29139 -1;29272 -1;31409 \
    -1;31476 -1;31771 -1;31850 -1;33377 -1;33455 -1;33935 -1;33986 -1;34071 -1;34162 -1;34253 -1;3\
    4358 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06427 R004.1546;18515 R005.1603;18740 R004.1551;19553 R004.1581;19763 R004.1552;22757 R004.159\
    6;23014 R004.1553;23283 R004.1582;23373 R004.1554;26164 R005.1604;26320 R004.1559;27016 R004.1\
    585;27122 R004.1560;30522 R004.1598;30589 R004.1561;31020 R004.1586;31099 R004.1562;28480 R005\
    .1605;28591 R004.1567;29139 R004.1589;29272 R004.1568;31409 R005.1600;31476 R004.1569;31771 R0\
    04.1590;31850 R004.1570;33377 R005.1606;33455 R004.1575;33935 R004.1593;33986 R004.1576;34071 \
    R005.1602;34162 R004.1577;34253 R004.1594;34358 R004.1578"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06424 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (1339) 67108864, degreeTerms% "06424 1;0642\
    6 -1;21869 -1;22284 -1;24239 -1;24367 -1;25795 -1;25924 -1;26655 -1;26909 -1;26164 -1;2632\
    0 -1;27016 -1;27122 -1;30522 -1;30589 -1;31020 -1;31099 -1;32213 -1;32279 -1;32711 -1;3278\
    9 -1;33164 -1;33242 -1;33834 -1;33889 -1;33377 -1;33455 -1;33935 -1;33986 -1;34071 -1;3416\
    2 -1;34253 -1;34358 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06426 R004.1546;21869 R005.1607;22284 R004.1555;24239 R004.1583;24367 R004.1556;25795 R004.159\
    7;25924 R004.1557;26655 R004.1584;26909 R004.1558;26164 R005.1604;26320 R004.1559;27016 R004.1\
    585;27122 R004.1560;30522 R004.1598;30589 R004.1561;31020 R004.1586;31099 R004.1562;32213 R005\
    .1608;32279 R004.1571;32711 R004.1591;32789 R004.1572;33164 R005.1601;33242 R004.1573;33834 R0\
    04.1592;33889 R004.1574;33377 R005.1606;33455 R004.1575;33935 R004.1593;33986 R004.1576;34071 \
    R005.1602;34162 R004.1577;34253 R004.1594;34358 R004.1578"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06424 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (13287) 16777216, degreeTerms% "06424 1;0642\
    5 -1;24715 -1;25193 -1;24937 -1;25395 -1;27731 -1;28370 -1;27874 -1;29042 -1;28480 -1;2859\
    1 -1;29139 -1;29272 -1;31409 -1;31476 -1;31771 -1;31850 -1;32213 -1;32279 -1;32711 -1;3278\
    9 -1;33164 -1;33242 -1;33834 -1;33889 -1;33377 -1;33455 -1;33935 -1;33986 -1;34071 -1;3416\
    2 -1;34253 -1;34358 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06425 R004.1546;24715 R005.1609;25193 R004.1563;24937 R004.1587;25395 R004.1564;27731 R004.159\
    9;28370 R004.1565;27874 R004.1588;29042 R004.1566;28480 R005.1605;28591 R004.1567;29139 R004.1\
    589;29272 R004.1568;31409 R005.1600;31476 R004.1569;31771 R004.1590;31850 R004.1570;32213 R005\
    .1608;32279 R004.1571;32711 R004.1591;32789 R004.1572;33164 R005.1601;33242 R004.1573;33834 R0\
    04.1592;33889 R004.1574;33377 R005.1606;33455 R004.1575;33935 R004.1593;33986 R004.1576;34071 \
    R005.1602;34162 R004.1577;34253 R004.1594;34358 R004.1578"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02810 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (31195) 33554432, degreeTerms% "02810 1;0281\
    3 -1;06437 -1;07877 -1;10224 -1;10736 -1;10452 -1;11273 -1;13633 -1;14062 -1;12597 -1;1314\
    8 -1;13632 -1;14061 -1;14700 -1;14904 -1;15135 -1;15297 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02813 P000.0048;06437 P000.0073;07877 P000.0051;10224 P000.0066;10736 P000.0052;12597 P000.007\
    4;13148 P000.0055;13632 P000.0068;14061 P000.0056;10452 P000.0075;11273 P000.0059;13633 P000.0\
    070;14062 P000.0060;14700 P000.0076;14904 P000.0082;15135 P000.0072;15297 P000.0064"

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

end EN.Certificate.ReplayDegreeRows.Rows07344
end
end

/- ENReplay.Batches.Degree.B0115 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows07360


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02810 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-128989) 8388608, degreeTerms% "02810 1;0281\
    7 -1;05696 -1;07877 -1;07876 -1;10736 -1;10068 -1;11273 -1;13149 -1;14062 -1;10066 -1;1314\
    8 -1;11271 -1;14061 -1;14612 -1;14904 -1;14901 -1;15297 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02817 P000.0048;05696 P000.0049;07876 P000.0050;07877 P000.0051;10736 P000.0052;10066 P000.005\
    3;11271 P000.0054;13148 P000.0055;14061 P000.0056;10068 P000.0057;13149 P000.0058;11273 P000.0\
    059;14062 P000.0060;14612 P000.0081;14901 P000.0062;14904 P000.0082;15297 P000.0064"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02810 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-100531) 33554432, degreeTerms% "02810 1;02814 -\
    1;06435 -1;10224 -1;07876 -1;10736 -1;12598 -1;13633 -1;13149 -1;14062 -1;10449 -1;13632 -1;11\
    271 -1;14061 -1;14697 -1;15135 -1;14901 -1;15297 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02814 P000.0080;06435 P000.0065;07876 P000.0050;10224 P000.0066;10736 P000.0052;10449 P000.006\
    7;11271 P000.0054;13632 P000.0068;14061 P000.0056;12598 P000.0069;13149 P000.0058;13633 P000.0\
    070;14062 P000.0060;14697 P000.0071;14901 P000.0062;15135 P000.0072;15297 P000.0064"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02810 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-24785) 4194304, degreeTerms% "02810 1;02811 -1;\
    08814 -1;10452 -1;10068 -1;11273 -1;12598 -1;13633 -1;13149 -1;14062 -1;13608 -1;14700 -1;1461\
    2 -1;14904 -1;14697 -1;15135 -1;14901 -1;15297 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02811 P000.0048;08814 P000.0079;10068 P000.0057;12598 P000.0069;13149 P000.0058;10452 P000.007\
    5;11273 P000.0059;13633 P000.0070;14062 P000.0060;13608 P000.0078;14612 P000.0081;14697 P000.0\
    071;14901 P000.0062;14700 P000.0076;14904 P000.0082;15135 P000.0072;15297 P000.0064"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02810 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-49525) 16777216, degreeTerms% "02810 1;0281\
    2 -1;08813 -1;12597 -1;10066 -1;13148 -1;10449 -1;13632 -1;11271 -1;14061 -1;13608 -1;1470\
    0 -1;14612 -1;14904 -1;14697 -1;15135 -1;14901 -1;15297 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02812 P000.0048;08813 P000.0077;10066 P000.0053;10449 P000.0067;11271 P000.0054;12597 P000.007\
    4;13148 P000.0055;13632 P000.0068;14061 P000.0056;13608 P000.0078;14612 P000.0081;14697 P000.0\
    071;14901 P000.0062;14700 P000.0076;14904 P000.0082;15135 P000.0072;15297 P000.0064"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06431 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-173663) 33554432, degreeTerms% "06431 1;06437 -\
    1;16583 -1;17356 -1;18683 -1;19665 -1;18742 -1;19765 -1;23015 -1;23374 -1;22287 -1;24368 -1;25\
    925 -1;26910 -1;26323 -1;27125 -1;30590 -1;31101 -1;25196 -1;25393 -1;28372 -1;29040 -1;28594 \
    -1;29276 -1;31478 -1;31853 -1;32282 -1;32793 -1;33246 -1;33894 -1;33460 -1;33992 -1;34163 -1;3\
    4359 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06437 R004.1546;16583 R004.1547;17356 R004.1548;18683 R004.1549;19665 R004.1550;18742 R004.155\
    1;19765 R004.1552;23015 R004.1553;23374 R004.1554;22287 R004.1555;24368 R004.1556;25925 R004.1\
    557;26910 R004.1558;26323 R004.1559;27125 R004.1560;30590 R004.1561;31101 R004.1562;25196 R004\
    .1563;25393 R005.1612;28372 R004.1565;29040 R005.1613;28594 R004.1567;29276 R004.1568;31478 R0\
    04.1569;31853 R004.1570;32282 R004.1571;32793 R004.1572;33246 R004.1573;33894 R004.1574;33460 \
    R004.1575;33992 R004.1576;34163 R004.1577;34359 R004.1578"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06431 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1327711) 67108864, degreeTerms% "06431 1;06\
    436 -1;16970 -1;17356 -1;19470 -1;19665 -1;19555 -1;19765 -1;23284 -1;23374 -1;24240 -1;24\
    368 -1;26656 -1;26910 -1;27018 -1;27125 -1;31022 -1;31101 -1;24932 -1;25393 -1;27869 -1;29\
    040 -1;29143 -1;29276 -1;31774 -1;31853 -1;32715 -1;32793 -1;33839 -1;33894 -1;33941 -1;33\
    992 -1;34254 -1;34359 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06436 R004.1546;16970 R004.1579;17356 R004.1548;19470 R004.1580;19665 R004.1550;19555 R004.158\
    1;19765 R004.1552;23284 R004.1582;23374 R004.1554;24240 R004.1583;24368 R004.1556;26656 R004.1\
    584;26910 R004.1558;27018 R005.1610;27125 R004.1560;31022 R004.1586;31101 R004.1562;24932 R004\
    .1587;25393 R005.1612;27869 R004.1588;29040 R005.1613;29143 R004.1589;29276 R004.1568;31774 R0\
    04.1590;31853 R004.1570;32715 R004.1591;32793 R004.1572;33839 R004.1592;33894 R004.1574;33941 \
    R004.1593;33992 R004.1576;34254 R004.1594;34359 R004.1578"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06431 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (23079) 33554432, degreeTerms% "06431 1;0643\
    5 -1;18414 -1;18683 -1;19470 -1;19665 -1;22758 -1;23015 -1;23284 -1;23374 -1;25796 -1;2592\
    5 -1;26656 -1;26910 -1;30523 -1;30590 -1;31022 -1;31101 -1;27727 -1;28372 -1;27869 -1;2904\
    0 -1;31411 -1;31478 -1;31774 -1;31853 -1;33168 -1;33246 -1;33839 -1;33894 -1;34072 -1;3416\
    3 -1;34254 -1;34359 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06435 R004.1546;18414 R004.1595;18683 R004.1549;19470 R004.1580;19665 R004.1550;22758 R004.159\
    6;23015 R004.1553;23284 R004.1582;23374 R004.1554;25796 R004.1597;25925 R004.1557;26656 R004.1\
    584;26910 R004.1558;30523 R004.1598;30590 R004.1561;31022 R004.1586;31101 R004.1562;27727 R004\
    .1599;28372 R004.1565;27869 R004.1588;29040 R005.1613;31411 R005.1600;31478 R004.1569;31774 R0\
    04.1590;31853 R004.1570;33168 R005.1601;33246 R004.1573;33839 R004.1592;33894 R004.1574;34072 \
    R005.1602;34163 R004.1577;34254 R004.1594;34359 R004.1578"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06431 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-56881) 33554432, degreeTerms% "06431 1;0643\
    4 -1;18519 -1;18742 -1;19555 -1;19765 -1;22758 -1;23015 -1;23284 -1;23374 -1;26169 -1;2632\
    3 -1;27018 -1;27125 -1;30523 -1;30590 -1;31022 -1;31101 -1;28483 -1;28594 -1;29143 -1;2927\
    6 -1;31411 -1;31478 -1;31774 -1;31853 -1;33382 -1;33460 -1;33941 -1;33992 -1;34072 -1;3416\
    3 -1;34254 -1;34359 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06434 R004.1546;18519 R005.1603;18742 R004.1551;19555 R004.1581;19765 R004.1552;22758 R004.159\
    6;23015 R004.1553;23284 R004.1582;23374 R004.1554;26169 R005.1604;26323 R004.1559;27018 R005.1\
    610;27125 R004.1560;30523 R004.1598;30590 R004.1561;31022 R004.1586;31101 R004.1562;28483 R005\
    .1605;28594 R004.1567;29143 R004.1589;29276 R004.1568;31411 R005.1600;31478 R004.1569;31774 R0\
    04.1590;31853 R004.1570;33382 R005.1606;33460 R004.1575;33941 R004.1593;33992 R004.1576;34072 \
    R005.1602;34163 R004.1577;34254 R004.1594;34359 R004.1578"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06431 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-560107) 67108864, degreeTerms% "06431 1;06433 -\
    1;21872 -1;22287 -1;24240 -1;24368 -1;25796 -1;25925 -1;26656 -1;26910 -1;26169 -1;26323 -1;27\
    018 -1;27125 -1;30523 -1;30590 -1;31022 -1;31101 -1;32216 -1;32282 -1;32715 -1;32793 -1;33168 \
    -1;33246 -1;33839 -1;33894 -1;33382 -1;33460 -1;33941 -1;33992 -1;34072 -1;34163 -1;34254 -1;3\
    4359 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06433 R004.1546;21872 R005.1607;22287 R004.1555;24240 R004.1583;24368 R004.1556;25796 R004.159\
    7;25925 R004.1557;26656 R004.1584;26910 R004.1558;26169 R005.1604;26323 R004.1559;27018 R005.1\
    610;27125 R004.1560;30523 R004.1598;30590 R004.1561;31022 R004.1586;31101 R004.1562;32216 R005\
    .1608;32282 R004.1571;32715 R004.1591;32793 R004.1572;33168 R005.1601;33246 R004.1573;33839 R0\
    04.1592;33894 R004.1574;33382 R005.1606;33460 R004.1575;33941 R004.1593;33992 R004.1576;34072 \
    R005.1602;34163 R004.1577;34254 R004.1594;34359 R004.1578"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06431 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-72235) 4194304, degreeTerms% "06431 1;0643\
    2 -1;24712 -1;25196 -1;24932 -1;25393 -1;27727 -1;28372 -1;27869 -1;29040 -1;28483 -1;2859\
    4 -1;29143 -1;29276 -1;31411 -1;31478 -1;31774 -1;31853 -1;32216 -1;32282 -1;32715 -1;3279\
    3 -1;33168 -1;33246 -1;33839 -1;33894 -1;33382 -1;33460 -1;33941 -1;33992 -1;34072 -1;3416\
    3 -1;34254 -1;34359 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06432 R004.1546;24712 R005.1609;25196 R004.1563;24932 R004.1587;25393 R005.1612;27727 R004.159\
    9;28372 R004.1565;27869 R004.1588;29040 R005.1613;28483 R005.1605;28594 R004.1567;29143 R004.1\
    589;29276 R004.1568;31411 R005.1600;31478 R004.1569;31774 R004.1590;31853 R004.1570;32216 R005\
    .1608;32282 R004.1571;32715 R004.1591;32793 R004.1572;33168 R005.1601;33246 R004.1573;33839 R0\
    04.1592;33894 R004.1574;33382 R005.1606;33460 R004.1575;33941 R004.1593;33992 R004.1576;34072 \
    R005.1602;34163 R004.1577;34254 R004.1594;34359 R004.1578"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02829 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-20773) 2097152, degreeTerms% "02829 1;0283\
    3 -1;06444 -1;07883 -1;10231 -1;10750 -1;10445 -1;11266 -1;13640 -1;14068 -1;12661 -1;1320\
    5 -1;13679 -1;14126 -1;14693 -1;14897 -1;15142 -1;15304 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02833 P000.0048;06444 P000.0065;07883 P000.0050;10231 P000.0066;10750 P000.0052;10445 P000.006\
    7;11266 P000.0054;13640 P000.0068;14068 P000.0056;12661 P000.0069;13205 P000.0058;13679 P000.0\
    070;14126 P000.0060;14693 P000.0071;14897 P000.0062;15142 P000.0072;15304 P000.0064"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02829 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-123283) 33554432, degreeTerms% "02829 1;02838 \
    -1;05703 -1;07883 -1;07927 -1;10750 -1;10061 -1;11266 -1;13156 -1;14068 -1;10120 -1;13205 -1;1\
    1356 -1;14126 -1;14608 -1;14897 -1;14970 -1;15304 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02838 P000.0048;05703 P000.0049;07883 P000.0050;07927 P000.0051;10750 P000.0052;10061 P000.009\
    1;11266 P000.0054;13156 P000.0055;14068 P000.0056;10120 P000.0083;13205 P000.0058;11356 P000.0\
    059;14126 P000.0060;14608 P000.0084;14897 P000.0062;14970 P000.0063;15304 P000.0064"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02829 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-36003) 33554432, degreeTerms% "02829 1;02832 -\
    1;06603 -1;10231 -1;07927 -1;10750 -1;12605 -1;13640 -1;13156 -1;14068 -1;10666 -1;13679 -1;11\
    356 -1;14126 -1;14789 -1;15142 -1;14970 -1;15304 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02832 P000.0048;06603 P000.0073;07927 P000.0051;10231 P000.0066;10750 P000.0052;12605 P000.007\
    4;13156 P000.0055;13640 P000.0068;14068 P000.0056;10666 P000.0075;11356 P000.0059;13679 P000.0\
    070;14126 P000.0060;14789 P000.0076;14970 P000.0063;15142 P000.0072;15304 P000.0064"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02829 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-876791) 67108864, degreeTerms% "02829 1;02831 \
    -1;08681 -1;10445 -1;10061 -1;11266 -1;12605 -1;13640 -1;13156 -1;14068 -1;13501 -1;14693 -1;1\
    4608 -1;14897 -1;14789 -1;15142 -1;14970 -1;15304 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02831 P000.0048;08681 P000.0077;10061 P000.0091;10445 P000.0067;11266 P000.0054;12605 P000.007\
    4;13156 P000.0055;13640 P000.0068;14068 P000.0056;13501 P000.0078;14608 P000.0084;14693 P000.0\
    071;14897 P000.0062;14789 P000.0076;14970 P000.0063;15142 P000.0072;15304 P000.0064"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02829 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-435503) 33554432, degreeTerms% "02829 1;02830 \
    -1;08848 -1;12661 -1;10120 -1;13205 -1;10666 -1;13679 -1;11356 -1;14126 -1;13501 -1;14693 -1;1\
    4608 -1;14897 -1;14789 -1;15142 -1;14970 -1;15304 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02830 P000.0048;08848 P000.0079;10120 P000.0083;12661 P000.0069;13205 P000.0058;10666 P000.007\
    5;11356 P000.0059;13679 P000.0070;14126 P000.0060;13501 P000.0078;14608 P000.0084;14693 P000.0\
    071;14897 P000.0062;14789 P000.0076;14970 P000.0063;15142 P000.0072;15304 P000.0064"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06438 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-40915) 33554432, degreeTerms% "06438 1;06444 -\
    1;16584 -1;17357 -1;18684 -1;19667 -1;18741 -1;19764 -1;23016 -1;23375 -1;22288 -1;24370 -1;25\
    927 -1;26913 -1;26321 -1;27124 -1;30591 -1;31102 -1;25197 -1;25395 -1;28373 -1;29042 -1;28593 \
    -1;29275 -1;31479 -1;31854 -1;32283 -1;32794 -1;33247 -1;33895 -1;33459 -1;33991 -1;34164 -1;3\
    4360 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06444 R004.1546;16584 R004.1547;17357 R004.1548;18684 R004.1549;19667 R004.1550;18741 R004.155\
    1;19764 R004.1552;23016 R004.1553;23375 R004.1554;22288 R004.1555;24370 R004.1556;25927 R004.1\
    557;26913 R004.1558;26321 R004.1559;27124 R004.1560;30591 R004.1561;31102 R004.1562;25197 R004\
    .1563;25395 R005.1612;28373 R004.1565;29042 R005.1613;28593 R004.1567;29275 R004.1568;31479 R0\
    04.1569;31854 R004.1570;32283 R004.1571;32794 R004.1572;33247 R004.1573;33895 R004.1574;33459 \
    R004.1575;33991 R004.1576;34164 R004.1577;34360 R004.1578"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07360
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07376


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06438 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-545201) 67108864, degreeTerms% "06438 1;06443 -\
    1;16971 -1;17357 -1;19471 -1;19667 -1;19554 -1;19764 -1;23285 -1;23375 -1;24241 -1;24370 -1;26\
    659 -1;26913 -1;27017 -1;27124 -1;31023 -1;31102 -1;24934 -1;25395 -1;27871 -1;29042 -1;29142 \
    -1;29275 -1;31775 -1;31854 -1;32716 -1;32794 -1;33840 -1;33895 -1;33940 -1;33991 -1;34255 -1;3\
    4360 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06443 R004.1546;16971 R004.1579;17357 R004.1548;19471 R004.1580;19667 R004.1550;19554 R004.158\
    1;19764 R004.1552;23285 R004.1582;23375 R004.1554;24241 R005.1611;24370 R004.1556;26659 R004.1\
    584;26913 R004.1558;27017 R004.1585;27124 R004.1560;31023 R004.1586;31102 R004.1562;24934 R004\
    .1587;25395 R005.1612;27871 R004.1588;29042 R005.1613;29142 R004.1589;29275 R004.1568;31775 R0\
    04.1590;31854 R004.1570;32716 R004.1591;32794 R004.1572;33840 R004.1592;33895 R004.1574;33940 \
    R004.1593;33991 R004.1576;34255 R004.1594;34360 R004.1578"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06438 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-382501) 67108864, degreeTerms% "06438 1;06442 -\
    1;18417 -1;18684 -1;19471 -1;19667 -1;22759 -1;23016 -1;23285 -1;23375 -1;25800 -1;25927 -1;26\
    659 -1;26913 -1;30524 -1;30591 -1;31023 -1;31102 -1;27728 -1;28373 -1;27871 -1;29042 -1;31412 \
    -1;31479 -1;31775 -1;31854 -1;33169 -1;33247 -1;33840 -1;33895 -1;34073 -1;34164 -1;34255 -1;3\
    4360 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06442 R004.1546;18417 R004.1595;18684 R004.1549;19471 R004.1580;19667 R004.1550;22759 R004.159\
    6;23016 R004.1553;23285 R004.1582;23375 R004.1554;25800 R004.1597;25927 R004.1557;26659 R004.1\
    584;26913 R004.1558;30524 R004.1598;30591 R004.1561;31023 R004.1586;31102 R004.1562;27728 R004\
    .1599;28373 R004.1565;27871 R004.1588;29042 R005.1613;31412 R005.1600;31479 R004.1569;31775 R0\
    04.1590;31854 R004.1570;33169 R005.1601;33247 R004.1573;33840 R004.1592;33895 R004.1574;34073 \
    R005.1602;34164 R004.1577;34255 R004.1594;34360 R004.1578"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06438 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-122945) 67108864, degreeTerms% "06438 1;06441 -\
    1;18516 -1;18741 -1;19554 -1;19764 -1;22759 -1;23016 -1;23285 -1;23375 -1;26165 -1;26321 -1;27\
    017 -1;27124 -1;30524 -1;30591 -1;31023 -1;31102 -1;28482 -1;28593 -1;29142 -1;29275 -1;31412 \
    -1;31479 -1;31775 -1;31854 -1;33381 -1;33459 -1;33940 -1;33991 -1;34073 -1;34164 -1;34255 -1;3\
    4360 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06441 R004.1546;18516 R005.1603;18741 R004.1551;19554 R004.1581;19764 R004.1552;22759 R004.159\
    6;23016 R004.1553;23285 R004.1582;23375 R004.1554;26165 R005.1604;26321 R004.1559;27017 R004.1\
    585;27124 R004.1560;30524 R004.1598;30591 R004.1561;31023 R004.1586;31102 R004.1562;28482 R005\
    .1605;28593 R004.1567;29142 R004.1589;29275 R004.1568;31412 R005.1600;31479 R004.1569;31775 R0\
    04.1590;31854 R004.1570;33381 R005.1606;33459 R004.1575;33940 R004.1593;33991 R004.1576;34073 \
    R005.1602;34164 R004.1577;34255 R004.1594;34360 R004.1578"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06438 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-161031) 67108864, degreeTerms% "06438 1;06440 -\
    1;21873 -1;22288 -1;24241 -1;24370 -1;25800 -1;25927 -1;26659 -1;26913 -1;26165 -1;26321 -1;27\
    017 -1;27124 -1;30524 -1;30591 -1;31023 -1;31102 -1;32217 -1;32283 -1;32716 -1;32794 -1;33169 \
    -1;33247 -1;33840 -1;33895 -1;33381 -1;33459 -1;33940 -1;33991 -1;34073 -1;34164 -1;34255 -1;3\
    4360 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06440 R004.1546;21873 R005.1607;22288 R004.1555;24241 R005.1611;24370 R004.1556;25800 R004.159\
    7;25927 R004.1557;26659 R004.1584;26913 R004.1558;26165 R005.1604;26321 R004.1559;27017 R004.1\
    585;27124 R004.1560;30524 R004.1598;30591 R004.1561;31023 R004.1586;31102 R004.1562;32217 R005\
    .1608;32283 R004.1571;32716 R004.1591;32794 R004.1572;33169 R005.1601;33247 R004.1573;33840 R0\
    04.1592;33895 R004.1574;33381 R005.1606;33459 R004.1575;33940 R004.1593;33991 R004.1576;34073 \
    R005.1602;34164 R004.1577;34255 R004.1594;34360 R004.1578"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06438 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-20413) 8388608, degreeTerms% "06438 1;0643\
    9 -1;24713 -1;25197 -1;24934 -1;25395 -1;27728 -1;28373 -1;27871 -1;29042 -1;28482 -1;2859\
    3 -1;29142 -1;29275 -1;31412 -1;31479 -1;31775 -1;31854 -1;32217 -1;32283 -1;32716 -1;3279\
    4 -1;33169 -1;33247 -1;33840 -1;33895 -1;33381 -1;33459 -1;33940 -1;33991 -1;34073 -1;3416\
    4 -1;34255 -1;34360 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06439 R004.1546;24713 R005.1609;25197 R004.1563;24934 R004.1587;25395 R005.1612;27728 R004.159\
    9;28373 R004.1565;27871 R004.1588;29042 R005.1613;28482 R005.1605;28593 R004.1567;29142 R004.1\
    589;29275 R004.1568;31412 R005.1600;31479 R004.1569;31775 R004.1590;31854 R004.1570;32217 R005\
    .1608;32283 R004.1571;32716 R004.1591;32794 R004.1572;33169 R005.1601;33247 R004.1573;33840 R0\
    04.1592;33895 R004.1574;33381 R005.1606;33459 R004.1575;33940 R004.1593;33991 R004.1576;34073 \
    R005.1602;34164 R004.1577;34255 R004.1594;34360 R004.1578"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02850 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-96947) 33554432, degreeTerms% "02850 1;0285\
    4 -1;06451 -1;07890 -1;10238 -1;10757 -1;10459 -1;11279 -1;13647 -1;14074 -1;12654 -1;1319\
    9 -1;13672 -1;14119 -1;14707 -1;14911 -1;15149 -1;15311 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02854 P000.0048;06451 P000.0065;07890 P000.0050;10238 P000.0066;10757 P000.0052;10459 P000.006\
    7;11279 P000.0054;13647 P000.0068;14074 P000.0056;12654 P000.0069;13199 P000.0058;13672 P000.0\
    070;14119 P000.0060;14707 P000.0071;14911 P000.0062;15149 P000.0072;15311 P000.0064"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02850 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (10597) 8388608, degreeTerms% "02850 1;02859 -1;0\
    5710 -1;07890 -1;07920 -1;10757 -1;10082 -1;11279 -1;13162 -1;14074 -1;10066 -1;13199 -1;1131\
    0 -1;14119 -1;14612 -1;14911 -1;14964 -1;15311 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02859 P000.0048;05710 P000.0049;07890 P000.0050;07920 P000.0051;10757 P000.0052;10082 P000.005\
    3;11279 P000.0054;13162 P000.0055;14074 P000.0056;10066 P000.0083;13199 P000.0058;11310 P000.0\
    059;14119 P000.0060;14612 P000.0085;14911 P000.0062;14964 P000.0082;15311 P000.0064"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02850 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-3177) 16777216, degreeTerms% "02850 1;02853 -1;\
    06596 -1;10238 -1;07920 -1;10757 -1;12612 -1;13647 -1;13162 -1;14074 -1;10631 -1;13672 -1;1131\
    0 -1;14119 -1;14729 -1;15149 -1;14964 -1;15311 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02853 P000.0048;06596 P000.0073;07920 P000.0051;10238 P000.0066;10757 P000.0052;12612 P000.007\
    4;13162 P000.0055;13647 P000.0068;14074 P000.0056;10631 P000.0075;11310 P000.0059;13672 P000.0\
    070;14119 P000.0060;14729 P000.0076;14964 P000.0082;15149 P000.0072;15311 P000.0064"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02850 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1044809) 67108864, degreeTerms% "02850 1;02852 \
    -1;08821 -1;10459 -1;10082 -1;11279 -1;12612 -1;13647 -1;13162 -1;14074 -1;13507 -1;14707 -1;1\
    4612 -1;14911 -1;14729 -1;15149 -1;14964 -1;15311 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02852 P000.0048;08821 P000.0077;10082 P000.0053;10459 P000.0067;11279 P000.0054;12612 P000.007\
    4;13162 P000.0055;13647 P000.0068;14074 P000.0056;13507 P000.0086;14612 P000.0085;14707 P000.0\
    071;14911 P000.0062;14729 P000.0076;14964 P000.0082;15149 P000.0072;15311 P000.0064"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02850 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-11213) 4194304, degreeTerms% "02850 1;02851 -1;\
    08687 -1;12654 -1;10066 -1;13199 -1;10631 -1;13672 -1;11310 -1;14119 -1;13507 -1;14707 -1;1461\
    2 -1;14911 -1;14729 -1;15149 -1;14964 -1;15311 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02851 P000.0048;08687 P000.0079;10066 P000.0083;12654 P000.0069;13199 P000.0058;10631 P000.007\
    5;11310 P000.0059;13672 P000.0070;14119 P000.0060;13507 P000.0086;14612 P000.0085;14707 P000.0\
    071;14911 P000.0062;14729 P000.0076;14964 P000.0082;15149 P000.0072;15311 P000.0064"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06445 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-346335) 33554432, degreeTerms% "06445 1;06\
    451 -1;16585 -1;17358 -1;18685 -1;19668 -1;18743 -1;19766 -1;23017 -1;23376 -1;22285 -1;24\
    369 -1;25926 -1;26912 -1;26322 -1;27126 -1;30592 -1;31103 -1;25198 -1;25396 -1;28374 -1;29\
    043 -1;28595 -1;29277 -1;31480 -1;31855 -1;32284 -1;32795 -1;33248 -1;33896 -1;33461 -1;33\
    993 -1;34165 -1;34361 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06451 R004.1546;16585 R004.1547;17358 R004.1548;18685 R004.1549;19668 R004.1550;18743 R004.155\
    1;19766 R004.1552;23017 R004.1553;23376 R004.1554;22285 R004.1555;24369 R004.1556;25926 R004.1\
    557;26912 R004.1558;26322 R004.1559;27126 R004.1560;30592 R004.1561;31103 R004.1562;25198 R004\
    .1563;25396 R005.1612;28374 R004.1565;29043 R005.1613;28595 R004.1567;29277 R004.1568;31480 R0\
    04.1569;31855 R004.1570;32284 R004.1571;32795 R004.1572;33248 R004.1573;33896 R004.1574;33461 \
    R004.1575;33993 R004.1576;34165 R004.1577;34361 R004.1578"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06445 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1537241) 67108864, degreeTerms% "06445 1;0\
    6450 -1;16972 -1;17358 -1;19472 -1;19668 -1;19557 -1;19766 -1;23286 -1;23376 -1;24240 -1;2\
    4369 -1;26658 -1;26912 -1;27018 -1;27126 -1;31024 -1;31103 -1;24935 -1;25396 -1;27872 -1;2\
    9043 -1;29144 -1;29277 -1;31776 -1;31855 -1;32717 -1;32795 -1;33841 -1;33896 -1;33942 -1;3\
    3993 -1;34256 -1;34361 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06450 R004.1546;16972 R004.1579;17358 R004.1548;19472 R004.1580;19668 R004.1550;19557 R004.158\
    1;19766 R004.1552;23286 R004.1582;23376 R004.1554;24240 R005.1611;24369 R004.1556;26658 R004.1\
    584;26912 R004.1558;27018 R004.1585;27126 R004.1560;31024 R004.1586;31103 R004.1562;24935 R004\
    .1587;25396 R005.1612;27872 R004.1588;29043 R005.1613;29144 R004.1589;29277 R004.1568;31776 R0\
    04.1590;31855 R004.1570;32717 R004.1591;32795 R004.1572;33841 R004.1592;33896 R004.1574;33942 \
    R004.1593;33993 R004.1576;34256 R004.1594;34361 R004.1578"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06445 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (142445) 67108864, degreeTerms% "06445 1;06449 -\
    1;18418 -1;18685 -1;19472 -1;19668 -1;22760 -1;23017 -1;23286 -1;23376 -1;25799 -1;25926 -1;26\
    658 -1;26912 -1;30525 -1;30592 -1;31024 -1;31103 -1;27729 -1;28374 -1;27872 -1;29043 -1;31413 \
    -1;31480 -1;31776 -1;31855 -1;33170 -1;33248 -1;33841 -1;33896 -1;34074 -1;34165 -1;34256 -1;3\
    4361 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06449 R004.1546;18418 R004.1595;18685 R004.1549;19472 R004.1580;19668 R004.1550;22760 R004.159\
    6;23017 R004.1553;23286 R004.1582;23376 R004.1554;25799 R004.1597;25926 R004.1557;26658 R004.1\
    584;26912 R004.1558;30525 R004.1598;30592 R004.1561;31024 R004.1586;31103 R004.1562;27729 R004\
    .1599;28374 R004.1565;27872 R004.1588;29043 R005.1613;31413 R005.1600;31480 R004.1569;31776 R0\
    04.1590;31855 R004.1570;33170 R005.1601;33248 R004.1573;33841 R004.1592;33896 R004.1574;34074 \
    R005.1602;34165 R004.1577;34256 R004.1594;34361 R004.1578"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06445 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-95399) 16777216, degreeTerms% "06445 1;06448 -\
    1;18520 -1;18743 -1;19557 -1;19766 -1;22760 -1;23017 -1;23286 -1;23376 -1;26168 -1;26322 -1;27\
    018 -1;27126 -1;30525 -1;30592 -1;31024 -1;31103 -1;28484 -1;28595 -1;29144 -1;29277 -1;31413 \
    -1;31480 -1;31776 -1;31855 -1;33383 -1;33461 -1;33942 -1;33993 -1;34074 -1;34165 -1;34256 -1;3\
    4361 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06448 R004.1546;18520 R005.1603;18743 R004.1551;19557 R004.1581;19766 R004.1552;22760 R004.159\
    6;23017 R004.1553;23286 R004.1582;23376 R004.1554;26168 R005.1604;26322 R004.1559;27018 R004.1\
    585;27126 R004.1560;30525 R004.1598;30592 R004.1561;31024 R004.1586;31103 R004.1562;28484 R005\
    .1605;28595 R004.1567;29144 R004.1589;29277 R004.1568;31413 R005.1600;31480 R004.1569;31776 R0\
    04.1590;31855 R004.1570;33383 R005.1606;33461 R004.1575;33942 R004.1593;33993 R004.1576;34074 \
    R005.1602;34165 R004.1577;34256 R004.1594;34361 R004.1578"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06445 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (208299) 67108864, degreeTerms% "06445 1;06447 -\
    1;21870 -1;22285 -1;24240 -1;24369 -1;25799 -1;25926 -1;26658 -1;26912 -1;26168 -1;26322 -1;27\
    018 -1;27126 -1;30525 -1;30592 -1;31024 -1;31103 -1;32218 -1;32284 -1;32717 -1;32795 -1;33170 \
    -1;33248 -1;33841 -1;33896 -1;33383 -1;33461 -1;33942 -1;33993 -1;34074 -1;34165 -1;34256 -1;3\
    4361 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06447 R004.1546;21870 R005.1607;22285 R004.1555;24240 R005.1611;24369 R004.1556;25799 R004.159\
    7;25926 R004.1557;26658 R004.1584;26912 R004.1558;26168 R005.1604;26322 R004.1559;27018 R004.1\
    585;27126 R004.1560;30525 R004.1598;30592 R004.1561;31024 R004.1586;31103 R004.1562;32218 R005\
    .1608;32284 R004.1571;32717 R004.1591;32795 R004.1572;33170 R005.1601;33248 R004.1573;33841 R0\
    04.1592;33896 R004.1574;33383 R005.1606;33461 R004.1575;33942 R004.1593;33993 R004.1576;34074 \
    R005.1602;34165 R004.1577;34256 R004.1594;34361 R004.1578"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06445 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-581657) 33554432, degreeTerms% "06445 1;06\
    446 -1;24714 -1;25198 -1;24935 -1;25396 -1;27729 -1;28374 -1;27872 -1;29043 -1;28484 -1;28\
    595 -1;29144 -1;29277 -1;31413 -1;31480 -1;31776 -1;31855 -1;32218 -1;32284 -1;32717 -1;32\
    795 -1;33170 -1;33248 -1;33841 -1;33896 -1;33383 -1;33461 -1;33942 -1;33993 -1;34074 -1;34\
    165 -1;34256 -1;34361 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06446 R004.1546;24714 R005.1609;25198 R004.1563;24935 R004.1587;25396 R005.1612;27729 R004.159\
    9;28374 R004.1565;27872 R004.1588;29043 R005.1613;28484 R005.1605;28595 R004.1567;29144 R004.1\
    589;29277 R004.1568;31413 R005.1600;31480 R004.1569;31776 R004.1590;31855 R004.1570;32218 R005\
    .1608;32284 R004.1571;32717 R004.1591;32795 R004.1572;33170 R005.1601;33248 R004.1573;33841 R0\
    04.1592;33896 R004.1574;33383 R005.1606;33461 R004.1575;33942 R004.1593;33993 R004.1576;34074 \
    R005.1602;34165 R004.1577;34256 R004.1594;34361 R004.1578"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07376
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07392


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02913 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-547701) 16777216, degreeTerms% "02913 1;02917 -\
    1;06458 -1;07909 -1;10246 -1;10792 -1;10466 -1;11299 -1;13655 -1;14100 -1;12668 -1;13217 -1;13\
    698 -1;14147 -1;14719 -1;14953 -1;15194 -1;15356 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02917 P000.0048;06458 P000.0065;07909 P000.0050;10246 P000.0087;10792 P000.0052;10466 P000.006\
    7;11299 P000.0054;13655 P000.0088;14100 P000.0056;12668 P000.0069;13217 P000.0058;13698 P000.0\
    070;14147 P000.0060;14719 P000.0090;14953 P000.0062;15194 P000.0072;15356 P000.0064"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02913 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-4020531) 67108864, degreeTerms% "02913 1;02922 \
    -1;05738 -1;07909 -1;07940 -1;10792 -1;10103 -1;11299 -1;13181 -1;14100 -1;10134 -1;13217 -1;1\
    1377 -1;14147 -1;14632 -1;14953 -1;15005 -1;15356 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02922 P000.0048;05738 P000.0049;07909 P000.0050;07940 P000.0051;10792 P000.0052;10103 P000.005\
    3;11299 P000.0054;13181 P000.0055;14100 P000.0056;10134 P000.0057;13217 P000.0058;11377 P000.0\
    059;14147 P000.0060;14632 P000.0061;14953 P000.0062;15005 P000.0063;15356 P000.0064"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02913 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-739679) 67108864, degreeTerms% "02913 1;02916 -\
    1;06526 -1;10246 -1;07940 -1;10792 -1;12630 -1;13655 -1;13181 -1;14100 -1;10596 -1;13698 -1;11\
    377 -1;14147 -1;14802 -1;15194 -1;15005 -1;15356 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02916 P000.0048;06526 P000.0073;07940 P000.0051;10246 P000.0087;10792 P000.0052;12630 P000.009\
    5;13181 P000.0055;13655 P000.0088;14100 P000.0056;10596 P000.0075;11377 P000.0059;13698 P000.0\
    070;14147 P000.0060;14802 P000.0096;15005 P000.0063;15194 P000.0072;15356 P000.0064"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02913 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-74879) 16777216, degreeTerms% "02913 1;0291\
    5 -1;08730 -1;10466 -1;10103 -1;11299 -1;12630 -1;13655 -1;13181 -1;14100 -1;13548 -1;1471\
    9 -1;14632 -1;14953 -1;14802 -1;15194 -1;15005 -1;15356 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02915 P000.0048;08730 P000.0077;10103 P000.0053;10466 P000.0067;11299 P000.0054;12630 P000.009\
    5;13181 P000.0055;13655 P000.0088;14100 P000.0056;13548 P000.0078;14632 P000.0061;14719 P000.0\
    090;14953 P000.0062;14802 P000.0096;15005 P000.0063;15194 P000.0072;15356 P000.0064"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02913 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-589081) 67108864, degreeTerms% "02913 1;02914 -\
    1;08862 -1;12668 -1;10134 -1;13217 -1;10596 -1;13698 -1;11377 -1;14147 -1;13548 -1;14719 -1;14\
    632 -1;14953 -1;14802 -1;15194 -1;15005 -1;15356 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02914 P000.0048;08862 P000.0079;10134 P000.0057;12668 P000.0069;13217 P000.0058;10596 P000.007\
    5;11377 P000.0059;13698 P000.0070;14147 P000.0060;13548 P000.0078;14632 P000.0061;14719 P000.0\
    090;14953 P000.0062;14802 P000.0096;15005 P000.0063;15194 P000.0072;15356 P000.0064"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06452 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-2709783) 67108864, degreeTerms% "06452 1;06\
    458 -1;16586 -1;17359 -1;18686 -1;19670 -1;18744 -1;19767 -1;23018 -1;23378 -1;22289 -1;24\
    371 -1;25929 -1;26915 -1;26325 -1;27129 -1;30596 -1;31107 -1;25200 -1;25397 -1;28377 -1;29\
    045 -1;28598 -1;29280 -1;31484 -1;31859 -1;32285 -1;32796 -1;33249 -1;33897 -1;33462 -1;33\
    994 -1;34166 -1;34362 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06458 R004.1546;16586 R004.1547;17359 R004.1548;18686 R004.1549;19670 R004.1550;18744 R004.155\
    1;19767 R004.1552;23018 R004.1553;23378 R004.1554;22289 R004.1555;24371 R004.1556;25929 R004.1\
    557;26915 R004.1558;26325 R004.1559;27129 R004.1560;30596 R004.1561;31107 R004.1562;25200 R004\
    .1563;25397 R005.1612;28377 R004.1565;29045 R005.1613;28598 R004.1567;29280 R004.1568;31484 R0\
    04.1569;31859 R004.1570;32285 R004.1571;32796 R004.1572;33249 R004.1573;33897 R004.1574;33462 \
    R004.1575;33994 R004.1576;34166 R004.1577;34362 R004.1578"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06452 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-150283) 33554432, degreeTerms% "06452 1;06457 -\
    1;16977 -1;17359 -1;19473 -1;19670 -1;19558 -1;19767 -1;23287 -1;23378 -1;24242 -1;24371 -1;26\
    661 -1;26915 -1;27020 -1;27129 -1;31028 -1;31107 -1;24939 -1;25397 -1;27877 -1;29045 -1;29147 \
    -1;29280 -1;31780 -1;31859 -1;32718 -1;32796 -1;33842 -1;33897 -1;33943 -1;33994 -1;34257 -1;3\
    4362 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06457 R004.1546;16977 R004.1579;17359 R004.1548;19473 R004.1580;19670 R004.1550;19558 R004.158\
    1;19767 R004.1552;23287 R004.1582;23378 R004.1554;24242 R004.1583;24371 R004.1556;26661 R004.1\
    584;26915 R004.1558;27020 R004.1585;27129 R004.1560;31028 R004.1586;31107 R004.1562;24939 R004\
    .1587;25397 R005.1612;27877 R004.1588;29045 R005.1613;29147 R004.1589;29280 R004.1568;31780 R0\
    04.1590;31859 R004.1570;32718 R004.1591;32796 R004.1572;33842 R004.1592;33897 R004.1574;33943 \
    R004.1593;33994 R004.1576;34257 R004.1594;34362 R004.1578"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06452 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-373761) 33554432, degreeTerms% "06452 1;06456 -\
    1;18415 -1;18686 -1;19473 -1;19670 -1;22761 -1;23018 -1;23287 -1;23378 -1;25798 -1;25929 -1;26\
    661 -1;26915 -1;30529 -1;30596 -1;31028 -1;31107 -1;27734 -1;28377 -1;27877 -1;29045 -1;31417 \
    -1;31484 -1;31780 -1;31859 -1;33171 -1;33249 -1;33842 -1;33897 -1;34075 -1;34166 -1;34257 -1;3\
    4362 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06456 R004.1546;18415 R004.1595;18686 R004.1549;19473 R004.1580;19670 R004.1550;22761 R004.159\
    6;23018 R004.1553;23287 R004.1582;23378 R004.1554;25798 R004.1597;25929 R004.1557;26661 R004.1\
    584;26915 R004.1558;30529 R004.1598;30596 R004.1561;31028 R004.1586;31107 R004.1562;27734 R004\
    .1599;28377 R004.1565;27877 R004.1588;29045 R005.1613;31417 R005.1600;31484 R004.1569;31780 R0\
    04.1590;31859 R004.1570;33171 R005.1601;33249 R004.1573;33842 R004.1592;33897 R004.1574;34075 \
    R005.1602;34166 R004.1577;34257 R004.1594;34362 R004.1578"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06452 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (66493) 67108864, degreeTerms% "06452 1;0645\
    5 -1;18517 -1;18744 -1;19558 -1;19767 -1;22761 -1;23018 -1;23287 -1;23378 -1;26167 -1;2632\
    5 -1;27020 -1;27129 -1;30529 -1;30596 -1;31028 -1;31107 -1;28487 -1;28598 -1;29147 -1;2928\
    0 -1;31417 -1;31484 -1;31780 -1;31859 -1;33384 -1;33462 -1;33943 -1;33994 -1;34075 -1;3416\
    6 -1;34257 -1;34362 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06455 R004.1546;18517 R005.1603;18744 R004.1551;19558 R004.1581;19767 R004.1552;22761 R004.159\
    6;23018 R004.1553;23287 R004.1582;23378 R004.1554;26167 R005.1604;26325 R004.1559;27020 R004.1\
    585;27129 R004.1560;30529 R004.1598;30596 R004.1561;31028 R004.1586;31107 R004.1562;28487 R005\
    .1605;28598 R004.1567;29147 R004.1589;29280 R004.1568;31417 R005.1600;31484 R004.1569;31780 R0\
    04.1590;31859 R004.1570;33384 R005.1606;33462 R004.1575;33943 R004.1593;33994 R004.1576;34075 \
    R005.1602;34166 R004.1577;34257 R004.1594;34362 R004.1578"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06452 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (241879) 67108864, degreeTerms% "06452 1;0645\
    4 -1;21874 -1;22289 -1;24242 -1;24371 -1;25798 -1;25929 -1;26661 -1;26915 -1;26167 -1;2632\
    5 -1;27020 -1;27129 -1;30529 -1;30596 -1;31028 -1;31107 -1;32219 -1;32285 -1;32718 -1;3279\
    6 -1;33171 -1;33249 -1;33842 -1;33897 -1;33384 -1;33462 -1;33943 -1;33994 -1;34075 -1;3416\
    6 -1;34257 -1;34362 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06454 R004.1546;21874 R005.1607;22289 R004.1555;24242 R004.1583;24371 R004.1556;25798 R004.159\
    7;25929 R004.1557;26661 R004.1584;26915 R004.1558;26167 R005.1604;26325 R004.1559;27020 R004.1\
    585;27129 R004.1560;30529 R004.1598;30596 R004.1561;31028 R004.1586;31107 R004.1562;32219 R005\
    .1608;32285 R004.1571;32718 R004.1591;32796 R004.1572;33171 R005.1601;33249 R004.1573;33842 R0\
    04.1592;33897 R004.1574;33384 R005.1606;33462 R004.1575;33943 R004.1593;33994 R004.1576;34075 \
    R005.1602;34166 R004.1577;34257 R004.1594;34362 R004.1578"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06452 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1099055) 67108864, degreeTerms% "06452 1;0\
    6453 -1;24719 -1;25200 -1;24939 -1;25397 -1;27734 -1;28377 -1;27877 -1;29045 -1;28487 -1;2\
    8598 -1;29147 -1;29280 -1;31417 -1;31484 -1;31780 -1;31859 -1;32219 -1;32285 -1;32718 -1;3\
    2796 -1;33171 -1;33249 -1;33842 -1;33897 -1;33384 -1;33462 -1;33943 -1;33994 -1;34075 -1;3\
    4166 -1;34257 -1;34362 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06453 R004.1546;24719 R005.1609;25200 R004.1563;24939 R004.1587;25397 R005.1612;27734 R004.159\
    9;28377 R004.1565;27877 R004.1588;29045 R005.1613;28487 R005.1605;28598 R004.1567;29147 R004.1\
    589;29280 R004.1568;31417 R005.1600;31484 R004.1569;31780 R004.1590;31859 R004.1570;32219 R005\
    .1608;32285 R004.1571;32718 R004.1591;32796 R004.1572;33171 R005.1601;33249 R004.1573;33842 R0\
    04.1592;33897 R004.1574;33384 R005.1606;33462 R004.1575;33943 R004.1593;33994 R004.1576;34075 \
    R005.1602;34166 R004.1577;34257 R004.1594;34362 R004.1578"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03025 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-162865) 33554432, degreeTerms% "03025 1;03028 \
    -1;06465 -1;08026 -1;10220 -1;10875 -1;10480 -1;11426 -1;13667 -1;14246 -1;12677 -1;13322 -1;1\
    3665 -1;14245 -1;14832 -1;15074 -1;15242 -1;15404 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03028 P000.0048;06465 P000.0073;08026 P000.0051;10220 P000.0093;10875 P000.0052;12677 P000.009\
    5;13322 P000.0055;13665 P000.0088;14245 P000.0056;10480 P000.0075;11426 P000.0059;13667 P000.0\
    094;14246 P000.0060;14832 P000.0096;15074 P000.0082;15242 P000.0072;15404 P000.0064"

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
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03025 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-538911) 67108864, degreeTerms% "03025 1;03032 \
    -1;05800 -1;08026 -1;08025 -1;10875 -1;10183 -1;11426 -1;13323 -1;14246 -1;10181 -1;13322 -1;1\
    1424 -1;14245 -1;14636 -1;15074 -1;15071 -1;15404 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03032 P000.0048;05800 P000.0049;08025 P000.0050;08026 P000.0051;10875 P000.0052;10181 P000.005\
    3;11424 P000.0054;13322 P000.0055;14245 P000.0056;10183 P000.0057;13323 P000.0058;11426 P000.0\
    059;14246 P000.0060;14636 P000.0081;15071 P000.0062;15074 P000.0082;15404 P000.0064"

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
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03025 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-725531) 33554432, degreeTerms% "03025 1;03029 \
    -1;06463 -1;10220 -1;08025 -1;10875 -1;12674 -1;13667 -1;13323 -1;14246 -1;10477 -1;13665 -1;1\
    1424 -1;14245 -1;14827 -1;15242 -1;15071 -1;15404 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03029 P000.0080;06463 P000.0065;08025 P000.0050;10220 P000.0093;10875 P000.0052;10477 P000.006\
    7;11424 P000.0054;13665 P000.0088;14245 P000.0056;12674 P000.0089;13323 P000.0058;13667 P000.0\
    094;14246 P000.0060;14827 P000.0090;15071 P000.0062;15242 P000.0072;15404 P000.0064"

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
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03025 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-353585) 33554432, degreeTerms% "03025 1;03026 \
    -1;08891 -1;10480 -1;10183 -1;11426 -1;12674 -1;13667 -1;13323 -1;14246 -1;13620 -1;14832 -1;1\
    4636 -1;15074 -1;14827 -1;15242 -1;15071 -1;15404 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03026 P000.0048;08891 P000.0079;10183 P000.0057;12674 P000.0089;13323 P000.0058;10480 P000.007\
    5;11426 P000.0059;13667 P000.0094;14246 P000.0060;13620 P000.0078;14636 P000.0081;14827 P000.0\
    090;15071 P000.0062;14832 P000.0096;15074 P000.0082;15242 P000.0072;15404 P000.0064"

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
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03025 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-120185) 33554432, degreeTerms% "03025 1;03027 \
    -1;08890 -1;12677 -1;10181 -1;13322 -1;10477 -1;13665 -1;11424 -1;14245 -1;13620 -1;14832 -1;1\
    4636 -1;15074 -1;14827 -1;15242 -1;15071 -1;15404 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03027 P000.0048;08890 P000.0077;10181 P000.0053;10477 P000.0067;11424 P000.0054;12677 P000.009\
    5;13322 P000.0055;13665 P000.0088;14245 P000.0056;13620 P000.0078;14636 P000.0081;14827 P000.0\
    090;15071 P000.0062;14832 P000.0096;15074 P000.0082;15242 P000.0072;15404 P000.0064"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07392
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07408


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06459 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-79735) 16777216, degreeTerms% "06459 1;0646\
    5 -1;16587 -1;17360 -1;18678 -1;19671 -1;18746 -1;19768 -1;23021 -1;23379 -1;22290 -1;2437\
    3 -1;25920 -1;26917 -1;26346 -1;27141 -1;30597 -1;31108 -1;25210 -1;25408 -1;28388 -1;2905\
    7 -1;28609 -1;29292 -1;31485 -1;31860 -1;32286 -1;32797 -1;33250 -1;33898 -1;33463 -1;3399\
    5 -1;34167 -1;34363 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06465 R004.1546;16587 R004.1547;17360 R004.1548;18678 R005.1614;19671 R004.1550;18746 R004.155\
    1;19768 R004.1552;23021 R004.1553;23379 R004.1554;22290 R004.1555;24373 R004.1556;25920 R005.1\
    615;26917 R004.1558;26346 R004.1559;27141 R004.1560;30597 R004.1561;31108 R004.1562;25210 R004\
    .1563;25408 R004.1564;28388 R004.1565;29057 R004.1566;28609 R004.1567;29292 R004.1568;31485 R0\
    04.1569;31860 R004.1570;32286 R004.1571;32797 R004.1572;33250 R004.1573;33898 R004.1574;33463 \
    R004.1575;33995 R004.1576;34167 R004.1577;34363 R004.1578"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06459 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-813981) 33554432, degreeTerms% "06459 1;06464 -\
    1;17004 -1;17360 -1;19474 -1;19671 -1;19560 -1;19768 -1;23289 -1;23379 -1;24243 -1;24373 -1;26\
    663 -1;26917 -1;27021 -1;27141 -1;31029 -1;31108 -1;24971 -1;25408 -1;27913 -1;29057 -1;29148 \
    -1;29292 -1;31781 -1;31860 -1;32719 -1;32797 -1;33843 -1;33898 -1;33944 -1;33995 -1;34258 -1;3\
    4363 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06464 R004.1546;17004 R004.1579;17360 R004.1548;19474 R004.1580;19671 R004.1550;19560 R004.158\
    1;19768 R004.1552;23289 R004.1582;23379 R004.1554;24243 R004.1583;24373 R004.1556;26663 R004.1\
    584;26917 R004.1558;27021 R005.1610;27141 R004.1560;31029 R004.1586;31108 R004.1562;24971 R004\
    .1587;25408 R004.1564;27913 R004.1588;29057 R004.1566;29148 R004.1589;29292 R004.1568;31781 R0\
    04.1590;31860 R004.1570;32719 R004.1591;32797 R004.1572;33843 R004.1592;33898 R004.1574;33944 \
    R004.1593;33995 R004.1576;34258 R004.1594;34363 R004.1578"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06459 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-922887) 67108864, degreeTerms% "06459 1;06463 -\
    1;18406 -1;18678 -1;19474 -1;19671 -1;22764 -1;23021 -1;23289 -1;23379 -1;25783 -1;25920 -1;26\
    663 -1;26917 -1;30530 -1;30597 -1;31029 -1;31108 -1;27744 -1;28388 -1;27913 -1;29057 -1;31418 \
    -1;31485 -1;31781 -1;31860 -1;33172 -1;33250 -1;33843 -1;33898 -1;34076 -1;34167 -1;34258 -1;3\
    4363 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06463 R004.1546;18406 R004.1595;18678 R005.1614;19474 R004.1580;19671 R004.1550;22764 R004.159\
    6;23021 R004.1553;23289 R004.1582;23379 R004.1554;25783 R004.1597;25920 R005.1615;26663 R004.1\
    584;26917 R004.1558;30530 R004.1598;30597 R004.1561;31029 R004.1586;31108 R004.1562;27744 R004\
    .1599;28388 R004.1565;27913 R004.1588;29057 R004.1566;31418 R005.1600;31485 R004.1569;31781 R0\
    04.1590;31860 R004.1570;33172 R005.1601;33250 R004.1573;33843 R004.1592;33898 R004.1574;34076 \
    R005.1602;34167 R004.1577;34258 R004.1594;34363 R004.1578"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06459 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-96387) 16777216, degreeTerms% "06459 1;0646\
    2 -1;18521 -1;18746 -1;19560 -1;19768 -1;22764 -1;23021 -1;23289 -1;23379 -1;26180 -1;2634\
    6 -1;27021 -1;27141 -1;30530 -1;30597 -1;31029 -1;31108 -1;28488 -1;28609 -1;29148 -1;2929\
    2 -1;31418 -1;31485 -1;31781 -1;31860 -1;33385 -1;33463 -1;33944 -1;33995 -1;34076 -1;3416\
    7 -1;34258 -1;34363 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06462 R004.1546;18521 R005.1603;18746 R004.1551;19560 R004.1581;19768 R004.1552;22764 R004.159\
    6;23021 R004.1553;23289 R004.1582;23379 R004.1554;26180 R005.1604;26346 R004.1559;27021 R005.1\
    610;27141 R004.1560;30530 R004.1598;30597 R004.1561;31029 R004.1586;31108 R004.1562;28488 R005\
    .1605;28609 R004.1567;29148 R004.1589;29292 R004.1568;31418 R005.1600;31485 R004.1569;31781 R0\
    04.1590;31860 R004.1570;33385 R005.1606;33463 R004.1575;33944 R004.1593;33995 R004.1576;34076 \
    R005.1602;34167 R004.1577;34258 R004.1594;34363 R004.1578"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06459 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-447807) 67108864, degreeTerms% "06459 1;06461 -\
    1;21875 -1;22290 -1;24243 -1;24373 -1;25783 -1;25920 -1;26663 -1;26917 -1;26180 -1;26346 -1;27\
    021 -1;27141 -1;30530 -1;30597 -1;31029 -1;31108 -1;32220 -1;32286 -1;32719 -1;32797 -1;33172 \
    -1;33250 -1;33843 -1;33898 -1;33385 -1;33463 -1;33944 -1;33995 -1;34076 -1;34167 -1;34258 -1;3\
    4363 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06461 R004.1546;21875 R005.1607;22290 R004.1555;24243 R004.1583;24373 R004.1556;25783 R004.159\
    7;25920 R005.1615;26663 R004.1584;26917 R004.1558;26180 R005.1604;26346 R004.1559;27021 R005.1\
    610;27141 R004.1560;30530 R004.1598;30597 R004.1561;31029 R004.1586;31108 R004.1562;32220 R005\
    .1608;32286 R004.1571;32719 R004.1591;32797 R004.1572;33172 R005.1601;33250 R004.1573;33843 R0\
    04.1592;33898 R004.1574;33385 R005.1606;33463 R004.1575;33944 R004.1593;33995 R004.1576;34076 \
    R005.1602;34167 R004.1577;34258 R004.1594;34363 R004.1578"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06459 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-2208871) 67108864, degreeTerms% "06459 1;06\
    460 -1;24746 -1;25210 -1;24971 -1;25408 -1;27744 -1;28388 -1;27913 -1;29057 -1;28488 -1;28\
    609 -1;29148 -1;29292 -1;31418 -1;31485 -1;31781 -1;31860 -1;32220 -1;32286 -1;32719 -1;32\
    797 -1;33172 -1;33250 -1;33843 -1;33898 -1;33385 -1;33463 -1;33944 -1;33995 -1;34076 -1;34\
    167 -1;34258 -1;34363 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06460 R004.1546;24746 R005.1609;25210 R004.1563;24971 R004.1587;25408 R004.1564;27744 R004.159\
    9;28388 R004.1565;27913 R004.1588;29057 R004.1566;28488 R005.1605;28609 R004.1567;29148 R004.1\
    589;29292 R004.1568;31418 R005.1600;31485 R004.1569;31781 R004.1590;31860 R004.1570;32220 R005\
    .1608;32286 R004.1571;32719 R004.1591;32797 R004.1572;33172 R005.1601;33250 R004.1573;33843 R0\
    04.1592;33898 R004.1574;33385 R005.1606;33463 R004.1575;33944 R004.1593;33995 R004.1576;34076 \
    R005.1602;34167 R004.1577;34258 R004.1594;34363 R004.1578"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03044 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-120429) 16777216, degreeTerms% "03044 1;03048 -\
    1;06472 -1;08033 -1;10232 -1;10889 -1;10494 -1;11439 -1;13681 -1;14259 -1;12606 -1;13335 -1;13\
    705 -1;14272 -1;14793 -1;15081 -1;15248 -1;15410 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03048 P000.0048;06472 P000.0065;08033 P000.0050;10232 P000.0093;10889 P000.0052;10494 P000.006\
    7;11439 P000.0054;13681 P000.0088;14259 P000.0056;12606 P000.0089;13335 P000.0058;13705 P000.0\
    094;14272 P000.0060;14793 P000.0090;15081 P000.0062;15248 P000.0072;15410 P000.0064"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03044 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-786027) 33554432, degreeTerms% "03044 1;03053 -\
    1;05807 -1;08033 -1;08038 -1;10889 -1;10190 -1;11439 -1;13329 -1;14259 -1;10194 -1;13335 -1;11\
    444 -1;14272 -1;14642 -1;15081 -1;15097 -1;15410 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03053 P000.0048;05807 P000.0049;08033 P000.0050;08038 P000.0051;10889 P000.0052;10190 P000.005\
    3;11439 P000.0054;13329 P000.0055;14259 P000.0056;10194 P000.0057;13335 P000.0058;11444 P000.0\
    059;14272 P000.0060;14642 P000.0061;15081 P000.0062;15097 P000.0082;15410 P000.0064"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03044 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1525847) 67108864, degreeTerms% "03044 1;03047 \
    -1;06505 -1;10232 -1;08038 -1;10889 -1;12706 -1;13681 -1;13329 -1;14259 -1;10519 -1;13705 -1;1\
    1444 -1;14272 -1;14845 -1;15248 -1;15097 -1;15410 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03047 P000.0048;06505 P000.0073;08038 P000.0051;10232 P000.0093;10889 P000.0052;12706 P000.009\
    5;13329 P000.0055;13681 P000.0088;14259 P000.0056;10519 P000.0075;11444 P000.0059;13705 P000.0\
    094;14272 P000.0060;14845 P000.0096;15097 P000.0082;15248 P000.0072;15410 P000.0064"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03044 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-2482619) 67108864, degreeTerms% "03044 1;03046 \
    -1;08898 -1;10494 -1;10190 -1;11439 -1;12706 -1;13681 -1;13329 -1;14259 -1;13561 -1;14793 -1;1\
    4642 -1;15081 -1;14845 -1;15248 -1;15097 -1;15410 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03046 P000.0048;08898 P000.0077;10190 P000.0053;10494 P000.0067;11439 P000.0054;12706 P000.009\
    5;13329 P000.0055;13681 P000.0088;14259 P000.0056;13561 P000.0086;14642 P000.0061;14793 P000.0\
    090;15081 P000.0062;14845 P000.0096;15097 P000.0082;15248 P000.0072;15410 P000.0064"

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
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03044 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-564243) 67108864, degreeTerms% "03044 1;03045 \
    -1;08750 -1;12606 -1;10194 -1;13335 -1;10519 -1;13705 -1;11444 -1;14272 -1;13561 -1;14793 -1;1\
    4642 -1;15081 -1;14845 -1;15248 -1;15097 -1;15410 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03045 P000.0048;08750 P000.0079;10194 P000.0057;12606 P000.0089;13335 P000.0058;10519 P000.007\
    5;11444 P000.0059;13705 P000.0094;14272 P000.0060;13561 P000.0086;14642 P000.0061;14793 P000.0\
    090;15081 P000.0062;14845 P000.0096;15097 P000.0082;15248 P000.0072;15410 P000.0064"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06466 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-58227) 8388608, degreeTerms% "06466 1;0647\
    2 -1;16588 -1;17361 -1;18680 -1;19673 -1;18748 -1;19770 -1;23023 -1;23381 -1;22273 -1;2437\
    4 -1;25922 -1;26919 -1;26338 -1;27142 -1;30598 -1;31109 -1;25211 -1;25410 -1;28390 -1;2905\
    9 -1;28611 -1;29294 -1;31486 -1;31861 -1;32287 -1;32798 -1;33251 -1;33899 -1;33464 -1;3399\
    6 -1;34168 -1;34364 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06472 R004.1546;16588 R004.1547;17361 R004.1548;18680 R005.1614;19673 R004.1550;18748 R004.155\
    1;19770 R004.1552;23023 R004.1553;23381 R004.1554;22273 R004.1555;24374 R004.1556;25922 R005.1\
    615;26919 R004.1558;26338 R004.1559;27142 R004.1560;30598 R004.1561;31109 R004.1562;25211 R004\
    .1563;25410 R004.1564;28390 R004.1565;29059 R004.1566;28611 R004.1567;29294 R004.1568;31486 R0\
    05.1616;31861 R005.1617;32287 R004.1571;32798 R004.1572;33251 R004.1573;33899 R004.1574;33464 \
    R004.1575;33996 R004.1576;34168 R004.1577;34364 R004.1578"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06466 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-143353) 4194304, degreeTerms% "06466 1;06471 -\
    1;17005 -1;17361 -1;19475 -1;19673 -1;19561 -1;19770 -1;23290 -1;23381 -1;24244 -1;24374 -1;26\
    664 -1;26919 -1;27022 -1;27142 -1;31030 -1;31109 -1;24973 -1;25410 -1;27915 -1;29059 -1;29150 \
    -1;29294 -1;31783 -1;31861 -1;32720 -1;32798 -1;33844 -1;33899 -1;33945 -1;33996 -1;34259 -1;3\
    4364 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06471 R004.1546;17005 R004.1579;17361 R004.1548;19475 R004.1580;19673 R004.1550;19561 R004.158\
    1;19770 R004.1552;23290 R004.1582;23381 R004.1554;24244 R004.1583;24374 R004.1556;26664 R004.1\
    584;26919 R004.1558;27022 R004.1585;27142 R004.1560;31030 R004.1586;31109 R004.1562;24973 R004\
    .1587;25410 R004.1564;27915 R004.1588;29059 R004.1566;29150 R004.1589;29294 R004.1568;31783 R0\
    04.1590;31861 R005.1617;32720 R004.1591;32798 R004.1572;33844 R004.1592;33899 R004.1574;33945 \
    R004.1593;33996 R004.1576;34259 R004.1594;34364 R004.1578"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06466 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1281101) 67108864, degreeTerms% "06466 1;0\
    6470 -1;18408 -1;18680 -1;19475 -1;19673 -1;22765 -1;23023 -1;23290 -1;23381 -1;25785 -1;2\
    5922 -1;26664 -1;26919 -1;30531 -1;30598 -1;31030 -1;31109 -1;27746 -1;28390 -1;27915 -1;2\
    9059 -1;31420 -1;31486 -1;31783 -1;31861 -1;33173 -1;33251 -1;33844 -1;33899 -1;34077 -1;3\
    4168 -1;34259 -1;34364 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06470 R004.1546;18408 R004.1595;18680 R005.1614;19475 R004.1580;19673 R004.1550;22765 R004.159\
    6;23023 R004.1553;23290 R004.1582;23381 R004.1554;25785 R004.1597;25922 R005.1615;26664 R004.1\
    584;26919 R004.1558;30531 R004.1598;30598 R004.1561;31030 R004.1586;31109 R004.1562;27746 R004\
    .1599;28390 R004.1565;27915 R004.1588;29059 R004.1566;31420 R005.1600;31486 R005.1616;31783 R0\
    04.1590;31861 R005.1617;33173 R005.1601;33251 R004.1573;33844 R004.1592;33899 R004.1574;34077 \
    R005.1602;34168 R004.1577;34259 R004.1594;34364 R004.1578"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06466 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (147711) 33554432, degreeTerms% "06466 1;06469 -\
    1;18522 -1;18748 -1;19561 -1;19770 -1;22765 -1;23023 -1;23290 -1;23381 -1;26172 -1;26338 -1;27\
    022 -1;27142 -1;30531 -1;30598 -1;31030 -1;31109 -1;28490 -1;28611 -1;29150 -1;29294 -1;31420 \
    -1;31486 -1;31783 -1;31861 -1;33386 -1;33464 -1;33945 -1;33996 -1;34077 -1;34168 -1;34259 -1;3\
    4364 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06469 R004.1546;18522 R005.1603;18748 R004.1551;19561 R004.1581;19770 R004.1552;22765 R004.159\
    6;23023 R004.1553;23290 R004.1582;23381 R004.1554;26172 R005.1604;26338 R004.1559;27022 R004.1\
    585;27142 R004.1560;30531 R004.1598;30598 R004.1561;31030 R004.1586;31109 R004.1562;28490 R005\
    .1605;28611 R004.1567;29150 R004.1589;29294 R004.1568;31420 R005.1600;31486 R005.1616;31783 R0\
    04.1590;31861 R005.1617;33386 R005.1606;33464 R004.1575;33945 R004.1593;33996 R004.1576;34077 \
    R005.1602;34168 R004.1577;34259 R004.1594;34364 R004.1578"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06466 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-118629) 8388608, degreeTerms% "06466 1;06468 -\
    1;21860 -1;22273 -1;24244 -1;24374 -1;25785 -1;25922 -1;26664 -1;26919 -1;26172 -1;26338 -1;27\
    022 -1;27142 -1;30531 -1;30598 -1;31030 -1;31109 -1;32221 -1;32287 -1;32720 -1;32798 -1;33173 \
    -1;33251 -1;33844 -1;33899 -1;33386 -1;33464 -1;33945 -1;33996 -1;34077 -1;34168 -1;34259 -1;3\
    4364 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06468 R004.1546;21860 R005.1607;22273 R004.1555;24244 R004.1583;24374 R004.1556;25785 R004.159\
    7;25922 R005.1615;26664 R004.1584;26919 R004.1558;26172 R005.1604;26338 R004.1559;27022 R004.1\
    585;27142 R004.1560;30531 R004.1598;30598 R004.1561;31030 R004.1586;31109 R004.1562;32221 R005\
    .1608;32287 R004.1571;32720 R004.1591;32798 R004.1572;33173 R005.1601;33251 R004.1573;33844 R0\
    04.1592;33899 R004.1574;33386 R005.1606;33464 R004.1575;33945 R004.1593;33996 R004.1576;34077 \
    R005.1602;34168 R004.1577;34259 R004.1594;34364 R004.1578"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07408
end
end
end
