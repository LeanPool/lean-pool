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
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part006
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008


public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size6Mask00758
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P026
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
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.P000
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013

public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P027
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P055

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section

/- ENReplay.Batches.Degree.B0108 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows06912


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06112 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-73865) 33554432, degreeTerms% "06112 1;0611\
    3 -1;24151 -1;25144 -1;24590 -1;25229 -1;27436 -2;28297 -2;27596 -2;28419 -2;31319 -1;3135\
    9 -1;31660 -1;31709 -1;32066 -1;32100 -1;32534 -1;32569 -1;32622 -2;32688 -2;32754 -2;3283\
    2 -2;32885 -1;32943 -1;33001 -1;33070 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06113 R004.1383;24151 R004.1445;25144 R004.1400;24590 R004.1424;25229 R004.1401;27436 R004.143\
    7;28297 R004.1402;27596 R004.1425;28419 R004.1403;27436 R004.1446;28297 R004.1404;27596 R004.1\
    426;28419 R004.1405;31319 R004.1438;31359 R004.1406;31660 R004.1427;31709 R004.1407;32066 R004\
    .1443;32100 R004.1408;32534 R004.1428;32569 R004.1409;32622 R004.1439;32688 R004.1410;32754 R0\
    04.1429;32832 R004.1411;32622 R004.1444;32688 R004.1412;32754 R004.1430;32832 R004.1413;32885 \
    R004.1440;32943 R004.1414;33001 R004.1431;33070 R004.1415"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02480 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1127655) 33554432, degreeTerms% "02480 1;02482 \
    -1;06124 -1;07348 -1;09663 -1;10109 -1;09690 -1;10162 -1;12906 -1;13265 -1;12362 -1;12468 -1;1\
    2870 -1;13185 -1;12956 -1;13315 -1;14528 -1;14589 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02482 P003.1073;06124 P003.1106;07348 P003.1078;09663 P003.1092;10109 P003.1079;12362 P003.110\
    0;12468 P003.1080;12870 P003.1093;13185 P003.1081;09690 P003.1104;10162 P003.1086;12906 P003.1\
    096;13265 P003.1087;12956 P003.1102;13315 P003.1088;14528 P003.1097;14589 P003.1089"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02480 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1282103) 67108864, degreeTerms% "02480 1;02490 \
    -1;04883 -1;07348 -1;07322 -1;10109 -1;07382 -1;10162 -1;12482 -1;13265 -1;07345 -1;12468 -1;1\
    0107 -1;13185 -1;10158 -1;13315 -1;13261 -1;14589 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02490 P003.1073;04883 P003.1074;07322 P003.1075;07345 P003.1076;10107 P003.1077;07348 P003.107\
    8;10109 P003.1079;12468 P003.1080;13185 P003.1081;07382 P003.1082;12482 P003.1083;10158 P003.1\
    084;13261 P003.1085;10162 P003.1086;13265 P003.1087;13315 P003.1088;14589 P003.1089"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02480 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-277421) 33554432, degreeTerms% "02480 1;02486 -\
    1;06103 -1;09663 -1;07322 -1;10109 -1;12384 -1;12906 -1;12482 -1;13265 -1;09661 -1;12870 -1;10\
    107 -1;13185 -1;12902 -1;14528 -1;13261 -1;14589 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02486 P003.1073;06103 P003.1090;07322 P003.1075;09661 P003.1091;10107 P003.1077;09663 P003.109\
    2;10109 P003.1079;12870 P003.1093;13185 P003.1081;12384 P003.1094;12482 P003.1083;12902 P003.1\
    095;13261 P003.1085;12906 P003.1096;13265 P003.1087;14528 P003.1097;14589 P003.1089"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02480 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1539273) 67108864, degreeTerms% "02480 1;02481 \
    -1;06198 -1;09690 -1;07382 -1;10162 -1;12384 -1;12906 -1;12482 -1;13265 -1;09686 -1;12956 -1;1\
    0158 -1;13315 -1;12902 -1;14528 -1;13261 -1;14589 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02481 P003.1073;06198 P003.1103;07382 P003.1082;12384 P003.1094;12482 P003.1083;09686 P003.110\
    1;10158 P003.1084;12902 P003.1095;13261 P003.1085;09690 P003.1104;10162 P003.1086;12906 P003.1\
    096;13265 P003.1087;12956 P003.1102;13315 P003.1088;14528 P003.1097;14589 P003.1089"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02480 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1369365) 67108864, degreeTerms% "02480 1;02483 \
    -1;06120 -1;12362 -1;07345 -1;12468 -1;09661 -1;12870 -1;10107 -1;13185 -1;09686 -1;12956 -1;1\
    0158 -1;13315 -1;12902 -1;14528 -1;13261 -1;14589 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02483 P003.1073;06120 P003.1099;07345 P003.1076;09661 P003.1091;10107 P003.1077;12362 P003.110\
    0;12468 P003.1080;12870 P003.1093;13185 P003.1081;09686 P003.1101;10158 P003.1084;12902 P003.1\
    095;13261 P003.1085;12956 P003.1102;13315 P003.1088;14528 P003.1097;14589 P003.1089"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06118 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2839701) 67108864, degreeTerms% "06118 1;06\
    124 -1;16535 -1;17305 -1;18652 -1;19571 -1;18653 -1;19573 -1;22933 -1;23300 -1;22114 -1;24\
    303 -1;25886 -1;26796 -1;25888 -1;26799 -1;30467 -1;30952 -1;25146 -1;25207 -1;28292 -1;28\
    384 -1;28299 -1;28401 -1;31362 -1;31713 -1;32103 -1;32572 -1;32689 -1;32833 -1;32690 -1;32\
    834 -1;32944 -1;33071 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06124 R004.1383;16535 R004.1384;17305 R004.1385;18652 R004.1386;19571 R004.1387;18653 R004.138\
    8;19573 R004.1389;22933 R004.1390;23300 R004.1391;22114 R004.1392;24303 R004.1393;25886 R004.1\
    394;26796 R004.1395;25888 R004.1396;26799 R004.1397;30467 R004.1398;30952 R004.1399;25146 R004\
    .1447;25207 R004.1401;28292 R004.1448;28384 R004.1403;28299 R004.1449;28401 R004.1405;31362 R0\
    04.1453;31713 R004.1454;32103 R004.1408;32572 R004.1409;32689 R004.1410;32833 R004.1411;32690 \
    R004.1412;32834 R004.1413;32944 R004.1414;33071 R004.1415"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06118 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-660667) 33554432, degreeTerms% "06118 1;06123 -\
    1;16755 -1;17305 -1;19413 -1;19571 -1;19414 -1;19573 -1;23225 -1;23300 -1;24186 -1;24303 -1;26\
    554 -1;26796 -1;26557 -1;26799 -1;30903 -1;30952 -1;24575 -1;25207 -1;27570 -1;28384 -1;27585 \
    -1;28401 -1;31669 -1;31713 -1;32537 -1;32572 -1;32755 -1;32833 -1;32756 -1;32834 -1;33002 -1;3\
    3071 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06123 R004.1383;16755 R004.1416;17305 R004.1385;19413 R004.1417;19571 R004.1387;19414 R004.141\
    8;19573 R004.1389;23225 R004.1419;23300 R004.1391;24186 R004.1420;24303 R004.1393;26554 R004.1\
    421;26796 R004.1395;26557 R004.1422;26799 R004.1397;30903 R004.1423;30952 R004.1399;24575 R004\
    .1424;25207 R004.1401;27570 R004.1425;28384 R004.1403;27585 R004.1426;28401 R004.1405;31669 R0\
    04.1427;31713 R004.1454;32537 R004.1428;32572 R004.1409;32755 R004.1429;32833 R004.1411;32756 \
    R004.1430;32834 R004.1413;33002 R004.1431;33071 R004.1415"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06118 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-91911) 16777216, degreeTerms% "06118 1;0612\
    2 -1;18390 -1;18652 -1;19413 -1;19571 -1;22687 -1;22933 -1;23225 -1;23300 -1;25749 -1;2588\
    6 -1;26554 -1;26796 -1;30427 -1;30467 -1;30903 -1;30952 -1;27426 -1;28292 -1;27570 -1;2838\
    4 -1;31326 -1;31362 -1;31669 -1;31713 -1;32623 -1;32689 -1;32755 -1;32833 -1;32886 -1;3294\
    4 -1;33002 -1;33071 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06122 R004.1383;18390 R004.1455;18652 R004.1386;19413 R004.1417;19571 R004.1387;22687 R004.143\
    4;22933 R004.1390;23225 R004.1419;23300 R004.1391;25749 R004.1435;25886 R004.1394;26554 R004.1\
    421;26796 R004.1395;30427 R004.1436;30467 R004.1398;30903 R004.1423;30952 R004.1399;27426 R004\
    .1456;28292 R004.1448;27570 R004.1425;28384 R004.1403;31326 R004.1438;31362 R004.1453;31669 R0\
    04.1427;31713 R004.1454;32623 R004.1439;32689 R004.1410;32755 R004.1429;32833 R004.1411;32886 \
    R004.1440;32944 R004.1414;33002 R004.1431;33071 R004.1415"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06118 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1305749) 33554432, degreeTerms% "06118 1;06\
    121 -1;18398 -1;18653 -1;19414 -1;19573 -1;22687 -1;22933 -1;23225 -1;23300 -1;25753 -1;25\
    888 -1;26557 -1;26799 -1;30427 -1;30467 -1;30903 -1;30952 -1;27431 -1;28299 -1;27585 -1;28\
    401 -1;31326 -1;31362 -1;31669 -1;31713 -1;32624 -1;32690 -1;32756 -1;32834 -1;32886 -1;32\
    944 -1;33002 -1;33071 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06121 R004.1383;18398 R004.1450;18653 R004.1388;19414 R004.1418;19573 R004.1389;22687 R004.143\
    4;22933 R004.1390;23225 R004.1419;23300 R004.1391;25753 R004.1442;25888 R004.1396;26557 R004.1\
    422;26799 R004.1397;30427 R004.1436;30467 R004.1398;30903 R004.1423;30952 R004.1399;27431 R004\
    .1446;28299 R004.1449;27585 R004.1426;28401 R004.1405;31326 R004.1438;31362 R004.1453;31669 R0\
    04.1427;31713 R004.1454;32624 R004.1444;32690 R004.1412;32756 R004.1430;32834 R004.1413;32886 \
    R004.1440;32944 R004.1414;33002 R004.1431;33071 R004.1415"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06118 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-242513) 33554432, degreeTerms% "06118 1;06\
    120 -1;21769 -1;22114 -1;24186 -1;24303 -1;25749 -1;25886 -1;26554 -1;26796 -1;25753 -1;25\
    888 -1;26557 -1;26799 -1;30427 -1;30467 -1;30903 -1;30952 -1;32068 -1;32103 -1;32537 -1;32\
    572 -1;32623 -1;32689 -1;32755 -1;32833 -1;32624 -1;32690 -1;32756 -1;32834 -1;32886 -1;32\
    944 -1;33002 -1;33071 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06120 R004.1383;21769 R004.1441;22114 R004.1392;24186 R004.1420;24303 R004.1393;25749 R004.143\
    5;25886 R004.1394;26554 R004.1421;26796 R004.1395;25753 R004.1442;25888 R004.1396;26557 R004.1\
    422;26799 R004.1397;30427 R004.1436;30467 R004.1398;30903 R004.1423;30952 R004.1399;32068 R004\
    .1452;32103 R004.1408;32537 R004.1428;32572 R004.1409;32623 R004.1439;32689 R004.1410;32755 R0\
    04.1429;32833 R004.1411;32624 R004.1444;32690 R004.1412;32756 R004.1430;32834 R004.1413;32886 \
    R004.1440;32944 R004.1414;33002 R004.1431;33071 R004.1415"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06118 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-20153) 1048576, degreeTerms% "06118 1;0611\
    9 -1;24167 -1;25146 -1;24575 -1;25207 -1;27426 -1;28292 -1;27570 -1;28384 -1;27431 -1;2829\
    9 -1;27585 -1;28401 -1;31326 -1;31362 -1;31669 -1;31713 -1;32068 -1;32103 -1;32537 -1;3257\
    2 -1;32623 -1;32689 -1;32755 -1;32833 -1;32624 -1;32690 -1;32756 -1;32834 -1;32886 -1;3294\
    4 -1;33002 -1;33071 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06119 R004.1383;24167 R004.1445;25146 R004.1447;24575 R004.1424;25207 R004.1401;27426 R004.145\
    6;28292 R004.1448;27570 R004.1425;28384 R004.1403;27431 R004.1446;28299 R004.1449;27585 R004.1\
    426;28401 R004.1405;31326 R004.1438;31362 R004.1453;31669 R004.1427;31713 R004.1454;32068 R004\
    .1452;32103 R004.1408;32537 R004.1428;32572 R004.1409;32623 R004.1439;32689 R004.1410;32755 R0\
    04.1429;32833 R004.1411;32624 R004.1444;32690 R004.1412;32756 R004.1430;32834 R004.1413;32886 \
    R004.1440;32944 R004.1414;33002 R004.1431;33071 R004.1415"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02462 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-31367) 67108864, degreeTerms% "02462 1;02463 -\
    1;06130 -1;07371 -1;09703 -2;10175 -2;12945 -1;13304 -1;12392 -1;12489 -1;12924 -2;13283 -2;14\
    521 -1;14582 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02463 P003.1073;06130 P003.1103;07371 P003.1082;12392 P003.1094;12489 P003.1083;09703 P003.110\
    1;10175 P003.1084;12924 P003.1095;13283 P003.1085;09703 P003.1104;10175 P003.1086;12924 P003.1\
    096;13283 P003.1087;12945 P003.1102;13304 P003.1088;14521 P003.1097;14582 P003.1089"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02462 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-739813) 67108864, degreeTerms% "02462 1;02473 \
    -1;04876 -1;07371 -1;07352 -2;10175 -2;12461 -1;13304 -1;07316 -1;12489 -1;10092 -2;13283 -2;1\
    3171 -1;14582 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02473 P003.1073;04876 P003.1074;07316 P003.1075;07352 P003.1076;10092 P003.1077;07352 P003.107\
    8;10092 P003.1079;12461 P003.1080;13171 P003.1081;07371 P003.1082;12489 P003.1083;10175 P003.1\
    084;13283 P003.1085;10175 P003.1086;13283 P003.1087;13304 P003.1088;14582 P003.1089"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02462 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-254779) 67108864, degreeTerms% "02462 1;02465 \
    -1;06185 -1;09703 -1;07352 -1;10175 -1;12354 -1;12945 -1;12461 -1;13304 -1;09646 -1;12924 -1;1\
    0092 -1;13283 -1;12856 -1;14521 -1;13171 -1;14582 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02465 P003.1098;06185 P003.1099;07352 P003.1076;09646 P003.1091;10092 P003.1077;12354 P003.110\
    0;12461 P003.1080;12856 P003.1093;13171 P003.1081;09703 P003.1101;10175 P003.1084;12924 P003.1\
    095;13283 P003.1085;12945 P003.1102;13304 P003.1088;14521 P003.1097;14582 P003.1089"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-254779) 67108864, degreeTerms% "02462 1;02465 \
    -1;06185 -1;09703 -1;07352 -1;10175 -1;12354 -1;12945 -1;12461 -1;13304 -1;09646 -1;12924 -1;1\
    0092 -1;13283 -1;12856 -1;14521 -1;13171 -1;14582 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows06912
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06928


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02462 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (226631) 67108864, degreeTerms% "02462 1;0246\
    9 -1;06077 -1;12392 -1;07316 -1;12489 -1;09646 -2;12924 -2;10092 -2;13283 -2;12856 -1;1452\
    1 -1;13171 -1;14582 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02469 P003.1073;06077 P003.1090;07316 P003.1075;09646 P003.1091;10092 P003.1077;09646 P003.109\
    2;10092 P003.1079;12856 P003.1093;13171 P003.1081;12392 P003.1094;12489 P003.1083;12924 P003.1\
    095;13283 P003.1085;12924 P003.1096;13283 P003.1087;14521 P003.1097;14582 P003.1089"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06125 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1602965) 67108864, degreeTerms% "06125 1;06130 \
    -1;16536 -1;17306 -1;18654 -2;19574 -2;22934 -1;23301 -1;22112 -1;24304 -1;25887 -2;26798 -2;3\
    0468 -1;30953 -1;25150 -1;25220 -1;28304 -2;28408 -2;31363 -1;31714 -1;32104 -1;32573 -1;3269\
    1 -2;32835 -2;32945 -1;33072 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06130 R004.1383;16536 R004.1384;17306 R004.1385;18654 R004.1386;19574 R004.1387;18654 R004.138\
    8;19574 R004.1389;22934 R004.1390;23301 R004.1391;22112 R004.1392;24304 R004.1393;25887 R004.1\
    394;26798 R004.1395;25887 R004.1396;26798 R004.1397;30468 R004.1398;30953 R004.1399;25150 R004\
    .1400;25220 R004.1401;28304 R004.1402;28408 R004.1403;28304 R004.1404;28408 R004.1405;31363 R0\
    04.1453;31714 R004.1454;32104 R004.1408;32573 R004.1409;32691 R004.1410;32835 R004.1411;32691 \
    R004.1412;32835 R004.1413;32945 R004.1414;33072 R004.1415"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06125 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1861839) 67108864, degreeTerms% "06125 1;06129 \
    -1;16760 -1;17306 -1;19415 -2;19574 -2;23226 -1;23301 -1;24185 -1;24304 -1;26556 -2;26798 -2;3\
    0904 -1;30953 -1;24586 -1;25220 -1;27591 -2;28408 -2;31670 -1;31714 -1;32538 -1;32573 -1;3275\
    7 -2;32835 -2;33003 -1;33072 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06129 R004.1383;16760 R004.1416;17306 R004.1385;19415 R004.1417;19574 R004.1387;19415 R004.141\
    8;19574 R004.1389;23226 R004.1419;23301 R004.1391;24185 R004.1420;24304 R004.1393;26556 R004.1\
    421;26798 R004.1395;26556 R004.1422;26798 R004.1397;30904 R004.1423;30953 R004.1399;24586 R004\
    .1424;25220 R004.1401;27591 R004.1425;28408 R004.1403;27591 R004.1426;28408 R004.1405;31670 R0\
    04.1427;31714 R004.1454;32538 R004.1428;32573 R004.1409;32757 R004.1429;32835 R004.1411;32757 \
    R004.1430;32835 R004.1413;33003 R004.1431;33072 R004.1415"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06125 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-83605) 8388608, degreeTerms% "06125 1;0612\
    8 -1;18399 -1;18654 -1;19415 -1;19574 -1;22688 -1;22934 -1;23226 -1;23301 -1;25752 -1;2588\
    7 -1;26556 -1;26798 -1;30428 -1;30468 -1;30904 -1;30953 -1;27433 -1;28304 -1;27591 -1;2840\
    8 -1;31327 -1;31363 -1;31670 -1;31714 -1;32625 -1;32691 -1;32757 -1;32835 -1;32887 -1;3294\
    5 -1;33003 -1;33072 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06128 R004.1432;18399 R004.1433;18654 R004.1386;19415 R004.1417;19574 R004.1387;22688 R004.143\
    4;22934 R004.1390;23226 R004.1419;23301 R004.1391;25752 R004.1435;25887 R004.1394;26556 R004.1\
    421;26798 R004.1395;30428 R004.1436;30468 R004.1398;30904 R004.1423;30953 R004.1399;27433 R004\
    .1456;28304 R004.1402;27591 R004.1425;28408 R004.1403;31327 R004.1438;31363 R004.1453;31670 R0\
    04.1427;31714 R004.1454;32625 R004.1439;32691 R004.1410;32757 R004.1429;32835 R004.1411;32887 \
    R004.1440;32945 R004.1414;33003 R004.1431;33072 R004.1415"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-83605) 8388608, degreeTerms% "06125 1;0612\
    8 -1;18399 -1;18654 -1;19415 -1;19574 -1;22688 -1;22934 -1;23226 -1;23301 -1;25752 -1;2588\
    7 -1;26556 -1;26798 -1;30428 -1;30468 -1;30904 -1;30953 -1;27433 -1;28304 -1;27591 -1;2840\
    8 -1;31327 -1;31363 -1;31670 -1;31714 -1;32625 -1;32691 -1;32757 -1;32835 -1;32887 -1;3294\
    5 -1;33003 -1;33072 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06125 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (13091) 67108864, degreeTerms% "06125 1;0612\
    7 -1;21767 -1;22112 -1;24185 -1;24304 -1;25752 -2;25887 -2;26556 -2;26798 -2;30428 -1;3046\
    8 -1;30904 -1;30953 -1;32058 -1;32104 -1;32538 -1;32573 -1;32625 -2;32691 -2;32757 -2;3283\
    5 -2;32887 -1;32945 -1;33003 -1;33072 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06127 R004.1383;21767 R004.1457;22112 R004.1392;24185 R004.1420;24304 R004.1393;25752 R004.143\
    5;25887 R004.1394;26556 R004.1421;26798 R004.1395;25752 R004.1442;25887 R004.1396;26556 R004.1\
    422;26798 R004.1397;30428 R004.1436;30468 R004.1398;30904 R004.1423;30953 R004.1399;32058 R004\
    .1452;32104 R004.1408;32538 R004.1428;32573 R004.1409;32625 R004.1439;32691 R004.1410;32757 R0\
    04.1429;32835 R004.1411;32625 R004.1444;32691 R004.1412;32757 R004.1430;32835 R004.1413;32887 \
    R004.1440;32945 R004.1414;33003 R004.1431;33072 R004.1415"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06125 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1174049) 67108864, degreeTerms% "06125 1;06126 \
    -1;24170 -1;25150 -1;24586 -1;25220 -1;27433 -2;28304 -2;27591 -2;28408 -2;31327 -1;31363 -1;3\
    1670 -1;31714 -1;32058 -1;32104 -1;32538 -1;32573 -1;32625 -2;32691 -2;32757 -2;32835 -2;3288\
    7 -1;32945 -1;33003 -1;33072 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06126 R004.1383;24170 R004.1445;25150 R004.1400;24586 R004.1424;25220 R004.1401;27433 R004.145\
    6;28304 R004.1402;27591 R004.1425;28408 R004.1403;27433 R004.1458;28304 R004.1404;27591 R004.1\
    426;28408 R004.1405;31327 R004.1438;31363 R004.1453;31670 R004.1427;31714 R004.1454;32058 R004\
    .1452;32104 R004.1408;32538 R004.1428;32573 R004.1409;32625 R004.1439;32691 R004.1410;32757 R0\
    04.1429;32835 R004.1411;32625 R004.1444;32691 R004.1412;32757 R004.1430;32835 R004.1413;32887 \
    R004.1440;32945 R004.1414;33003 R004.1431;33072 R004.1415"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02506 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-648881) 33554432, degreeTerms% "02506 1;02507 -\
    1;06136 -1;07400 -1;09742 -2;10214 -2;13002 -1;13361 -1;12415 -1;12504 -1;13000 -2;13359 -2;14\
    537 -1;14598 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02507 P003.1073;06136 P003.1103;07400 P003.1082;12415 P003.1094;12504 P003.1083;09742 P003.110\
    1;10214 P003.1084;13000 P003.1095;13359 P003.1085;09742 P003.1104;10214 P003.1086;13000 P003.1\
    096;13359 P003.1087;13002 P003.1102;13361 P003.1088;14537 P003.1097;14598 P003.1089"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02506 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-779323) 67108864, degreeTerms% "02506 1;02511 -\
    1;04902 -1;07400 -1;07399 -2;10214 -2;12502 -1;13361 -1;07398 -1;12504 -1;10212 -2;13359 -2;13\
    358 -1;14598 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02511 P003.1073;04902 P003.1074;07398 P003.1075;07399 P003.1076;10212 P003.1077;07399 P003.107\
    8;10212 P003.1079;12502 P003.1080;13358 P003.1081;07400 P003.1082;12504 P003.1083;10214 P003.1\
    084;13359 P003.1085;10214 P003.1086;13359 P003.1087;13361 P003.1088;14598 P003.1089"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02506 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-370321) 67108864, degreeTerms% "02506 1;02508 -\
    1;06134 -1;09742 -1;07399 -1;10214 -1;12413 -1;13002 -1;12502 -1;13361 -1;09740 -1;13000 -1;10\
    212 -1;13359 -1;12999 -1;14537 -1;13358 -1;14598 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02508 P003.1098;06134 P003.1099;07399 P003.1076;09740 P003.1091;10212 P003.1077;12413 P003.110\
    0;12502 P003.1080;12999 P003.1093;13358 P003.1081;09742 P003.1101;10214 P003.1084;13000 P003.1\
    095;13359 P003.1085;13002 P003.1102;13361 P003.1088;14537 P003.1097;14598 P003.1089"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-370321) 67108864, degreeTerms% "02506 1;02508 \
    -1;06134 -1;09742 -1;07399 -1;10214 -1;12413 -1;13002 -1;12502 -1;13361 -1;09740 -1;13000 -1;1\
    0212 -1;13359 -1;12999 -1;14537 -1;13358 -1;14598 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02506 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-127197) 16777216, degreeTerms% "02506 1;02509 \
    -1;06133 -1;12415 -1;07398 -1;12504 -1;09740 -2;13000 -2;10212 -2;13359 -2;12999 -1;14537 -1;1\
    3358 -1;14598 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02509 P003.1105;06133 P003.1090;07398 P003.1075;09740 P003.1091;10212 P003.1077;09740 P003.109\
    2;10212 P003.1079;12999 P003.1093;13358 P003.1081;12415 P003.1094;12504 P003.1083;13000 P003.1\
    095;13359 P003.1085;13000 P003.1096;13359 P003.1087;14537 P003.1097;14598 P003.1089"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06131 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1612003) 33554432, degreeTerms% "06131 1;0\
    6136 -1;16537 -1;17308 -1;18655 -2;19576 -2;22935 -1;23303 -1;22115 -1;24306 -1;25890 -2;2\
    6801 -2;30469 -1;30954 -1;25152 -1;25233 -1;28307 -2;28425 -2;31364 -1;31715 -1;32105 -1;3\
    2574 -1;32692 -2;32836 -2;32946 -1;33073 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06136 R004.1383;16537 R004.1384;17308 R004.1385;18655 R004.1386;19576 R004.1387;18655 R004.138\
    8;19576 R004.1389;22935 R004.1390;23303 R004.1391;22115 R004.1392;24306 R004.1393;25890 R004.1\
    394;26801 R004.1395;25890 R004.1396;26801 R004.1397;30469 R004.1398;30954 R004.1399;25152 R004\
    .1400;25233 R004.1401;28307 R004.1402;28425 R004.1403;28307 R004.1404;28425 R004.1405;31364 R0\
    04.1453;31715 R004.1454;32105 R004.1408;32574 R004.1409;32692 R004.1410;32836 R004.1411;32692 \
    R004.1412;32836 R004.1413;32946 R004.1414;33073 R004.1415"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06131 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-259515) 16777216, degreeTerms% "06131 1;06135 \
    -1;16769 -1;17308 -1;19416 -2;19576 -2;23227 -1;23303 -1;24189 -1;24306 -1;26559 -2;26801 -2;3\
    0907 -1;30954 -1;24595 -1;25233 -1;27602 -2;28425 -2;31673 -1;31715 -1;32539 -1;32574 -1;3275\
    8 -2;32836 -2;33004 -1;33073 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06135 R004.1383;16769 R004.1416;17308 R004.1385;19416 R004.1417;19576 R004.1387;19416 R004.141\
    8;19576 R004.1389;23227 R004.1419;23303 R004.1391;24189 R004.1420;24306 R004.1393;26559 R004.1\
    421;26801 R004.1395;26559 R004.1422;26801 R004.1397;30907 R004.1423;30954 R004.1399;24595 R004\
    .1424;25233 R004.1401;27602 R004.1425;28425 R004.1403;27602 R004.1426;28425 R004.1405;31673 R0\
    04.1427;31715 R004.1454;32539 R004.1428;32574 R004.1409;32758 R004.1429;32836 R004.1411;32758 \
    R004.1430;32836 R004.1413;33004 R004.1431;33073 R004.1415"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06131 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1078315) 33554432, degreeTerms% "06131 1;0\
    6134 -1;18396 -1;18655 -1;19416 -1;19576 -1;22689 -1;22935 -1;23227 -1;23303 -1;25751 -1;2\
    5890 -1;26559 -1;26801 -1;30431 -1;30469 -1;30907 -1;30954 -1;27441 -1;28307 -1;27602 -1;2\
    8425 -1;31330 -1;31364 -1;31673 -1;31715 -1;32626 -1;32692 -1;32758 -1;32836 -1;32888 -1;3\
    2946 -1;33004 -1;33073 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06134 R004.1432;18396 R004.1433;18655 R004.1386;19416 R004.1417;19576 R004.1387;22689 R004.143\
    4;22935 R004.1390;23227 R004.1419;23303 R004.1391;25751 R004.1435;25890 R004.1394;26559 R004.1\
    421;26801 R004.1395;30431 R004.1436;30469 R004.1398;30907 R004.1423;30954 R004.1399;27441 R004\
    .1437;28307 R004.1402;27602 R004.1425;28425 R004.1403;31330 R004.1438;31364 R004.1453;31673 R0\
    04.1427;31715 R004.1454;32626 R004.1439;32692 R004.1410;32758 R004.1429;32836 R004.1411;32888 \
    R004.1440;32946 R004.1414;33004 R004.1431;33073 R004.1415"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1078315) 33554432, degreeTerms% "06131 1;0\
    6134 -1;18396 -1;18655 -1;19416 -1;19576 -1;22689 -1;22935 -1;23227 -1;23303 -1;25751 -1;2\
    5890 -1;26559 -1;26801 -1;30431 -1;30469 -1;30907 -1;30954 -1;27441 -1;28307 -1;27602 -1;2\
    8425 -1;31330 -1;31364 -1;31673 -1;31715 -1;32626 -1;32692 -1;32758 -1;32836 -1;32888 -1;3\
    2946 -1;33004 -1;33073 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows06928
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06944


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06131 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-62439) 4194304, degreeTerms% "06131 1;0613\
    3 -1;21770 -1;22115 -1;24189 -1;24306 -1;25751 -2;25890 -2;26559 -2;26801 -2;30431 -1;3046\
    9 -1;30907 -1;30954 -1;32069 -1;32105 -1;32539 -1;32574 -1;32626 -2;32692 -2;32758 -2;3283\
    6 -2;32888 -1;32946 -1;33004 -1;33073 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06133 R004.1383;21770 R004.1441;22115 R004.1392;24189 R004.1420;24306 R004.1393;25751 R004.143\
    5;25890 R004.1394;26559 R004.1421;26801 R004.1395;25751 R004.1442;25890 R004.1396;26559 R004.1\
    422;26801 R004.1397;30431 R004.1436;30469 R004.1398;30907 R004.1423;30954 R004.1399;32069 R004\
    .1452;32105 R004.1408;32539 R004.1428;32574 R004.1409;32626 R004.1439;32692 R004.1410;32758 R0\
    04.1429;32836 R004.1411;32626 R004.1444;32692 R004.1412;32758 R004.1430;32836 R004.1413;32888 \
    R004.1440;32946 R004.1414;33004 R004.1431;33073 R004.1415"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06131 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1246021) 67108864, degreeTerms% "06131 1;06132 \
    -1;24173 -1;25152 -1;24595 -1;25233 -1;27441 -2;28307 -2;27602 -2;28425 -2;31330 -1;31364 -1;3\
    1673 -1;31715 -1;32069 -1;32105 -1;32539 -1;32574 -1;32626 -2;32692 -2;32758 -2;32836 -2;3288\
    8 -1;32946 -1;33004 -1;33073 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06132 R004.1383;24173 R004.1445;25152 R004.1400;24595 R004.1424;25233 R004.1401;27441 R004.143\
    7;28307 R004.1402;27602 R004.1425;28425 R004.1403;27441 R004.1446;28307 R004.1404;27602 R004.1\
    426;28425 R004.1405;31330 R004.1438;31364 R004.1453;31673 R004.1427;31715 R004.1454;32069 R004\
    .1452;32105 R004.1408;32539 R004.1428;32574 R004.1409;32626 R004.1439;32692 R004.1410;32758 R0\
    04.1429;32836 R004.1411;32626 R004.1444;32692 R004.1412;32758 R004.1430;32836 R004.1413;32888 \
    R004.1440;32946 R004.1414;33004 R004.1431;33073 R004.1415"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06137 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-831435) 67108864, degreeTerms% "06137 1;06142 -\
    1;16538 -1;17309 -1;18657 -2;19577 -2;22937 -1;23304 -1;22129 -1;24308 -1;25892 -2;26803 -2;30\
    470 -1;30955 -1;25142 -1;25228 -1;28296 -2;28418 -2;31358 -1;31708 -1;32106 -1;32575 -1;32693 \
    -2;32837 -2;32947 -1;33074 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06142 R004.1383;16538 R004.1384;17309 R004.1385;18657 R004.1386;19577 R004.1387;18657 R004.138\
    8;19577 R004.1389;22937 R004.1390;23304 R004.1391;22129 R004.1392;24308 R004.1393;25892 R004.1\
    394;26803 R004.1395;25892 R004.1396;26803 R004.1397;30470 R004.1398;30955 R004.1399;25142 R004\
    .1400;25228 R004.1401;28296 R004.1402;28418 R004.1403;28296 R004.1404;28418 R004.1405;31358 R0\
    04.1406;31708 R004.1407;32106 R004.1408;32575 R004.1409;32693 R004.1410;32837 R004.1411;32693 \
    R004.1412;32837 R004.1413;32947 R004.1414;33074 R004.1415"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06137 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-836015) 33554432, degreeTerms% "06137 1;06141 -\
    1;16770 -1;17309 -1;19417 -2;19577 -2;23228 -1;23304 -1;24190 -1;24308 -1;26561 -2;26803 -2;30\
    908 -1;30955 -1;24589 -1;25228 -1;27595 -2;28418 -2;31659 -1;31708 -1;32540 -1;32575 -1;32759 \
    -2;32837 -2;33005 -1;33074 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06141 R004.1383;16770 R004.1416;17309 R004.1385;19417 R004.1417;19577 R004.1387;19417 R004.141\
    8;19577 R004.1389;23228 R004.1419;23304 R004.1391;24190 R004.1420;24308 R004.1393;26561 R004.1\
    421;26803 R004.1395;26561 R004.1422;26803 R004.1397;30908 R004.1423;30955 R004.1399;24589 R004\
    .1424;25228 R004.1401;27595 R004.1425;28418 R004.1403;27595 R004.1426;28418 R004.1405;31659 R0\
    04.1427;31708 R004.1407;32540 R004.1428;32575 R004.1409;32759 R004.1429;32837 R004.1411;32759 \
    R004.1430;32837 R004.1413;33005 R004.1431;33074 R004.1415"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06137 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (1564455) 67108864, degreeTerms% "06137 1;06140 -\
    1;18400 -1;18657 -1;19417 -1;19577 -1;22691 -1;22937 -1;23228 -1;23304 -1;25755 -1;25892 -1;26\
    561 -1;26803 -1;30432 -1;30470 -1;30908 -1;30955 -1;27435 -1;28296 -1;27595 -1;28418 -1;31318 \
    -1;31358 -1;31659 -1;31708 -1;32627 -1;32693 -1;32759 -1;32837 -1;32889 -1;32947 -1;33005 -1;3\
    3074 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06140 R004.1432;18400 R004.1433;18657 R004.1386;19417 R004.1417;19577 R004.1387;22691 R004.143\
    4;22937 R004.1390;23228 R004.1419;23304 R004.1391;25755 R004.1435;25892 R004.1394;26561 R004.1\
    421;26803 R004.1395;30432 R004.1436;30470 R004.1398;30908 R004.1423;30955 R004.1399;27435 R004\
    .1437;28296 R004.1402;27595 R004.1425;28418 R004.1403;31318 R004.1438;31358 R004.1406;31659 R0\
    04.1427;31708 R004.1407;32627 R004.1439;32693 R004.1410;32759 R004.1429;32837 R004.1411;32889 \
    R004.1440;32947 R004.1414;33005 R004.1431;33074 R004.1415"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (1564455) 67108864, degreeTerms% "06137 1;06140 -\
    1;18400 -1;18657 -1;19417 -1;19577 -1;22691 -1;22937 -1;23228 -1;23304 -1;25755 -1;25892 -1;26\
    561 -1;26803 -1;30432 -1;30470 -1;30908 -1;30955 -1;27435 -1;28296 -1;27595 -1;28418 -1;31318 \
    -1;31358 -1;31659 -1;31708 -1;32627 -1;32693 -1;32759 -1;32837 -1;32889 -1;32947 -1;33005 -1;3\
    3074 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06137 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-4764507) 67108864, degreeTerms% "06137 1;06139 \
    -1;21777 -1;22129 -1;24190 -1;24308 -1;25755 -2;25892 -2;26561 -2;26803 -2;30432 -1;30470 -1;3\
    0908 -1;30955 -1;32070 -1;32106 -1;32540 -1;32575 -1;32627 -2;32693 -2;32759 -2;32837 -2;3288\
    9 -1;32947 -1;33005 -1;33074 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06139 R004.1383;21777 R004.1441;22129 R004.1392;24190 R004.1420;24308 R004.1393;25755 R004.143\
    5;25892 R004.1394;26561 R004.1421;26803 R004.1395;25755 R004.1442;25892 R004.1396;26561 R004.1\
    422;26803 R004.1397;30432 R004.1436;30470 R004.1398;30908 R004.1423;30955 R004.1399;32070 R004\
    .1443;32106 R004.1408;32540 R004.1428;32575 R004.1409;32627 R004.1439;32693 R004.1410;32759 R0\
    04.1429;32837 R004.1411;32627 R004.1444;32693 R004.1412;32759 R004.1430;32837 R004.1413;32889 \
    R004.1440;32947 R004.1414;33005 R004.1431;33074 R004.1415"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06137 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (100363) 4194304, degreeTerms% "06137 1;0613\
    8 -1;24146 -1;25142 -1;24589 -1;25228 -1;27435 -2;28296 -2;27595 -2;28418 -2;31318 -1;3135\
    8 -1;31659 -1;31708 -1;32070 -1;32106 -1;32540 -1;32575 -1;32627 -2;32693 -2;32759 -2;3283\
    7 -2;32889 -1;32947 -1;33005 -1;33074 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06138 R004.1383;24146 R004.1445;25142 R004.1400;24589 R004.1424;25228 R004.1401;27435 R004.143\
    7;28296 R004.1402;27595 R004.1425;28418 R004.1403;27435 R004.1446;28296 R004.1404;27595 R004.1\
    426;28418 R004.1405;31318 R004.1438;31358 R004.1406;31659 R004.1427;31708 R004.1407;32070 R004\
    .1443;32106 R004.1408;32540 R004.1428;32575 R004.1409;32627 R004.1439;32693 R004.1410;32759 R0\
    04.1429;32837 R004.1411;32627 R004.1444;32693 R004.1412;32759 R004.1430;32837 R004.1413;32889 \
    R004.1440;32947 R004.1414;33005 R004.1431;33074 R004.1415"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06143 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (123343) 67108864, degreeTerms% "06143 1;0614\
    9 -1;16540 -1;17310 -1;18658 -1;19578 -1;18659 -1;19580 -1;22938 -1;23306 -1;22132 -1;2430\
    9 -1;25893 -1;26804 -1;25895 -1;26807 -1;30471 -1;30957 -1;25145 -1;25206 -1;28291 -1;2838\
    3 -1;28298 -1;28400 -1;31360 -1;31711 -1;32109 -1;32577 -1;32694 -1;32838 -1;32695 -1;3283\
    9 -1;32948 -1;33075 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06149 R004.1383;16540 R004.1384;17310 R004.1385;18658 R004.1386;19578 R004.1387;18659 R004.138\
    8;19580 R004.1389;22938 R004.1390;23306 R004.1391;22132 R004.1392;24309 R004.1393;25893 R004.1\
    394;26804 R004.1395;25895 R004.1396;26807 R004.1397;30471 R004.1398;30957 R004.1399;25145 R004\
    .1400;25206 R004.1401;28291 R004.1448;28383 R004.1403;28298 R004.1404;28400 R004.1405;31360 R0\
    04.1406;31711 R004.1407;32109 R004.1408;32577 R004.1409;32694 R004.1410;32838 R004.1411;32695 \
    R004.1412;32839 R004.1413;32948 R004.1414;33075 R004.1415"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06143 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-353989) 67108864, degreeTerms% "06143 1;06148 -\
    1;16756 -1;17310 -1;19418 -1;19578 -1;19419 -1;19580 -1;23229 -1;23306 -1;24192 -1;24309 -1;26\
    562 -1;26804 -1;26565 -1;26807 -1;30910 -1;30957 -1;24574 -1;25206 -1;27569 -1;28383 -1;27584 \
    -1;28400 -1;31662 -1;31711 -1;32542 -1;32577 -1;32760 -1;32838 -1;32761 -1;32839 -1;33006 -1;3\
    3075 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06148 R004.1383;16756 R004.1416;17310 R004.1385;19418 R004.1417;19578 R004.1387;19419 R004.141\
    8;19580 R004.1389;23229 R004.1419;23306 R004.1391;24192 R004.1420;24309 R004.1393;26562 R004.1\
    421;26804 R004.1395;26565 R004.1422;26807 R004.1397;30910 R004.1423;30957 R004.1399;24574 R004\
    .1424;25206 R004.1401;27569 R004.1425;28383 R004.1403;27584 R004.1426;28400 R004.1405;31662 R0\
    04.1427;31711 R004.1407;32542 R004.1428;32577 R004.1409;32760 R004.1429;32838 R004.1411;32761 \
    R004.1430;32839 R004.1413;33006 R004.1431;33075 R004.1415"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06143 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-11505) 8388608, degreeTerms% "06143 1;0614\
    7 -1;18391 -1;18658 -1;19418 -1;19578 -1;22692 -1;22938 -1;23229 -1;23306 -1;25756 -1;2589\
    3 -1;26562 -1;26804 -1;30433 -1;30471 -1;30910 -1;30957 -1;27425 -1;28291 -1;27569 -1;2838\
    3 -1;31320 -1;31360 -1;31662 -1;31711 -1;32628 -1;32694 -1;32760 -1;32838 -1;32890 -1;3294\
    8 -1;33006 -1;33075 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06147 R004.1383;18391 R004.1455;18658 R004.1386;19418 R004.1417;19578 R004.1387;22692 R004.143\
    4;22938 R004.1390;23229 R004.1419;23306 R004.1391;25756 R004.1435;25893 R004.1394;26562 R004.1\
    421;26804 R004.1395;30433 R004.1436;30471 R004.1398;30910 R004.1423;30957 R004.1399;27425 R004\
    .1456;28291 R004.1448;27569 R004.1425;28383 R004.1403;31320 R004.1438;31360 R004.1406;31662 R0\
    04.1427;31711 R004.1407;32628 R004.1439;32694 R004.1410;32760 R004.1429;32838 R004.1411;32890 \
    R004.1440;32948 R004.1414;33006 R004.1431;33075 R004.1415"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06143 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (51643) 4194304, degreeTerms% "06143 1;0614\
    6 -1;18402 -1;18659 -1;19419 -1;19580 -1;22692 -1;22938 -1;23229 -1;23306 -1;25760 -1;2589\
    5 -1;26565 -1;26807 -1;30433 -1;30471 -1;30910 -1;30957 -1;27430 -1;28298 -1;27584 -1;2840\
    0 -1;31320 -1;31360 -1;31662 -1;31711 -1;32629 -1;32695 -1;32761 -1;32839 -1;32890 -1;3294\
    8 -1;33006 -1;33075 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06146 R004.1383;18402 R004.1450;18659 R004.1388;19419 R004.1418;19580 R004.1389;22692 R004.143\
    4;22938 R004.1390;23229 R004.1419;23306 R004.1391;25760 R004.1442;25895 R004.1396;26565 R004.1\
    422;26807 R004.1397;30433 R004.1436;30471 R004.1398;30910 R004.1423;30957 R004.1399;27430 R004\
    .1446;28298 R004.1404;27584 R004.1426;28400 R004.1405;31320 R004.1438;31360 R004.1406;31662 R0\
    04.1427;31711 R004.1407;32629 R004.1444;32695 R004.1412;32761 R004.1430;32839 R004.1413;32890 \
    R004.1440;32948 R004.1414;33006 R004.1431;33075 R004.1415"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06143 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (633323) 33554432, degreeTerms% "06143 1;06145 -\
    1;21779 -1;22132 -1;24192 -1;24309 -1;25756 -1;25893 -1;26562 -1;26804 -1;25760 -1;25895 -1;26\
    565 -1;26807 -1;30433 -1;30471 -1;30910 -1;30957 -1;32073 -1;32109 -1;32542 -1;32577 -1;32628 \
    -1;32694 -1;32760 -1;32838 -1;32629 -1;32695 -1;32761 -1;32839 -1;32890 -1;32948 -1;33006 -1;3\
    3075 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06145 R004.1383;21779 R004.1441;22132 R004.1392;24192 R004.1420;24309 R004.1393;25756 R004.143\
    5;25893 R004.1394;26562 R004.1421;26804 R004.1395;25760 R004.1442;25895 R004.1396;26565 R004.1\
    422;26807 R004.1397;30433 R004.1436;30471 R004.1398;30910 R004.1423;30957 R004.1399;32073 R004\
    .1443;32109 R004.1408;32542 R004.1428;32577 R004.1409;32628 R004.1439;32694 R004.1410;32760 R0\
    04.1429;32838 R004.1411;32629 R004.1444;32695 R004.1412;32761 R004.1430;32839 R004.1413;32890 \
    R004.1440;32948 R004.1414;33006 R004.1431;33075 R004.1415"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06143 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-63019) 16777216, degreeTerms% "06143 1;06144 -\
    1;24149 -1;25145 -1;24574 -1;25206 -1;27425 -1;28291 -1;27569 -1;28383 -1;27430 -1;28298 -1;27\
    584 -1;28400 -1;31320 -1;31360 -1;31662 -1;31711 -1;32073 -1;32109 -1;32542 -1;32577 -1;32628 \
    -1;32694 -1;32760 -1;32838 -1;32629 -1;32695 -1;32761 -1;32839 -1;32890 -1;32948 -1;33006 -1;3\
    3075 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06144 R004.1383;24149 R004.1445;25145 R004.1400;24574 R004.1424;25206 R004.1401;27425 R004.145\
    6;28291 R004.1448;27569 R004.1425;28383 R004.1403;27430 R004.1446;28298 R004.1404;27584 R004.1\
    426;28400 R004.1405;31320 R004.1438;31360 R004.1406;31662 R004.1427;31711 R004.1407;32073 R004\
    .1443;32109 R004.1408;32542 R004.1428;32577 R004.1409;32628 R004.1439;32694 R004.1410;32760 R0\
    04.1429;32838 R004.1411;32629 R004.1444;32695 R004.1412;32761 R004.1430;32839 R004.1413;32890 \
    R004.1440;32948 R004.1414;33006 R004.1431;33075 R004.1415"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06150 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-535853) 16777216, degreeTerms% "06150 1;06155 \
    -1;16541 -1;17311 -1;18660 -2;19581 -2;22939 -1;23307 -1;22130 -1;24310 -1;25894 -2;26806 -2;3\
    0472 -1;30958 -1;25146 -1;25219 -1;28299 -2;28407 -2;31361 -1;31712 -1;32110 -1;32578 -1;3269\
    6 -2;32840 -2;32949 -1;33076 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06155 R004.1383;16541 R004.1384;17311 R004.1385;18660 R004.1386;19581 R004.1387;18660 R004.138\
    8;19581 R004.1389;22939 R004.1390;23307 R004.1391;22130 R004.1392;24310 R004.1393;25894 R004.1\
    394;26806 R004.1395;25894 R004.1396;26806 R004.1397;30472 R004.1398;30958 R004.1399;25146 R004\
    .1400;25219 R004.1401;28299 R004.1402;28407 R004.1403;28299 R004.1404;28407 R004.1405;31361 R0\
    04.1406;31712 R004.1407;32110 R004.1408;32578 R004.1409;32696 R004.1410;32840 R004.1411;32696 \
    R004.1412;32840 R004.1413;32949 R004.1414;33076 R004.1415"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06150 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-452715) 16777216, degreeTerms% "06150 1;06154 \
    -1;16761 -1;17311 -1;19420 -2;19581 -2;23230 -1;23307 -1;24191 -1;24310 -1;26564 -2;26806 -2;3\
    0911 -1;30958 -1;24585 -1;25219 -1;27590 -2;28407 -2;31663 -1;31712 -1;32543 -1;32578 -1;3276\
    2 -2;32840 -2;33007 -1;33076 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06154 R004.1383;16761 R004.1416;17311 R004.1385;19420 R004.1417;19581 R004.1387;19420 R004.141\
    8;19581 R004.1389;23230 R004.1419;23307 R004.1391;24191 R004.1420;24310 R004.1393;26564 R004.1\
    421;26806 R004.1395;26564 R004.1422;26806 R004.1397;30911 R004.1423;30958 R004.1399;24585 R004\
    .1424;25219 R004.1401;27590 R004.1425;28407 R004.1403;27590 R004.1426;28407 R004.1405;31663 R0\
    04.1427;31712 R004.1407;32543 R004.1428;32578 R004.1409;32762 R004.1429;32840 R004.1411;32762 \
    R004.1430;32840 R004.1413;33007 R004.1431;33076 R004.1415"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06944
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06960


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06150 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (378383) 33554432, degreeTerms% "06150 1;0615\
    3 -1;18403 -1;18660 -1;19420 -1;19581 -1;22693 -1;22939 -1;23230 -1;23307 -1;25759 -1;2589\
    4 -1;26564 -1;26806 -1;30434 -1;30472 -1;30911 -1;30958 -1;27432 -1;28299 -1;27590 -1;2840\
    7 -1;31321 -1;31361 -1;31663 -1;31712 -1;32630 -1;32696 -1;32762 -1;32840 -1;32891 -1;3294\
    9 -1;33007 -1;33076 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06153 R004.1432;18403 R004.1433;18660 R004.1386;19420 R004.1417;19581 R004.1387;22693 R004.143\
    4;22939 R004.1390;23230 R004.1419;23307 R004.1391;25759 R004.1435;25894 R004.1394;26564 R004.1\
    421;26806 R004.1395;30434 R004.1436;30472 R004.1398;30911 R004.1423;30958 R004.1399;27432 R004\
    .1456;28299 R004.1402;27590 R004.1425;28407 R004.1403;31321 R004.1438;31361 R004.1406;31663 R0\
    04.1427;31712 R004.1407;32630 R004.1439;32696 R004.1410;32762 R004.1429;32840 R004.1411;32891 \
    R004.1440;32949 R004.1414;33007 R004.1431;33076 R004.1415"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (378383) 33554432, degreeTerms% "06150 1;0615\
    3 -1;18403 -1;18660 -1;19420 -1;19581 -1;22693 -1;22939 -1;23230 -1;23307 -1;25759 -1;2589\
    4 -1;26564 -1;26806 -1;30434 -1;30472 -1;30911 -1;30958 -1;27432 -1;28299 -1;27590 -1;2840\
    7 -1;31321 -1;31361 -1;31663 -1;31712 -1;32630 -1;32696 -1;32762 -1;32840 -1;32891 -1;3294\
    9 -1;33007 -1;33076 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06150 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (95995) 67108864, degreeTerms% "06150 1;0615\
    2 -1;21774 -1;22130 -1;24191 -1;24310 -1;25759 -2;25894 -2;26564 -2;26806 -2;30434 -1;3047\
    2 -1;30911 -1;30958 -1;32060 -1;32110 -1;32543 -1;32578 -1;32630 -2;32696 -2;32762 -2;3284\
    0 -2;32891 -1;32949 -1;33007 -1;33076 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06152 R004.1383;21774 R004.1457;22130 R004.1392;24191 R004.1420;24310 R004.1393;25759 R004.143\
    5;25894 R004.1394;26564 R004.1421;26806 R004.1395;25759 R004.1442;25894 R004.1396;26564 R004.1\
    422;26806 R004.1397;30434 R004.1436;30472 R004.1398;30911 R004.1423;30958 R004.1399;32060 R004\
    .1452;32110 R004.1408;32543 R004.1428;32578 R004.1409;32630 R004.1439;32696 R004.1410;32762 R0\
    04.1429;32840 R004.1411;32630 R004.1444;32696 R004.1412;32762 R004.1430;32840 R004.1413;32891 \
    R004.1440;32949 R004.1414;33007 R004.1431;33076 R004.1415"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06150 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-2797547) 67108864, degreeTerms% "06150 1;06151 \
    -1;24150 -1;25146 -1;24585 -1;25219 -1;27432 -2;28299 -2;27590 -2;28407 -2;31321 -1;31361 -1;3\
    1663 -1;31712 -1;32060 -1;32110 -1;32543 -1;32578 -1;32630 -2;32696 -2;32762 -2;32840 -2;3289\
    1 -1;32949 -1;33007 -1;33076 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06151 R004.1383;24150 R004.1445;25146 R004.1400;24585 R004.1424;25219 R004.1401;27432 R004.145\
    6;28299 R004.1402;27590 R004.1425;28407 R004.1403;27432 R004.1458;28299 R004.1404;27590 R004.1\
    426;28407 R004.1405;31321 R004.1438;31361 R004.1406;31663 R004.1427;31712 R004.1407;32060 R004\
    .1452;32110 R004.1408;32543 R004.1428;32578 R004.1409;32630 R004.1439;32696 R004.1410;32762 R0\
    04.1429;32840 R004.1411;32630 R004.1444;32696 R004.1412;32762 R004.1430;32840 R004.1413;32891 \
    R004.1440;32949 R004.1414;33007 R004.1431;33076 R004.1415"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06156 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1526145) 33554432, degreeTerms% "06156 1;06161 \
    -1;16542 -1;17312 -1;18661 -2;19583 -2;22940 -1;23309 -1;22133 -1;24311 -1;25897 -2;26809 -2;3\
    0473 -1;30959 -1;25148 -1;25230 -1;28302 -2;28421 -2;31364 -1;31715 -1;32111 -1;32579 -1;3269\
    7 -2;32841 -2;32950 -1;33077 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06161 R004.1383;16542 R004.1384;17312 R004.1385;18661 R004.1386;19583 R004.1387;18661 R004.138\
    8;19583 R004.1389;22940 R004.1390;23309 R004.1391;22133 R004.1392;24311 R004.1393;25897 R004.1\
    394;26809 R004.1395;25897 R004.1396;26809 R004.1397;30473 R004.1398;30959 R004.1399;25148 R004\
    .1400;25230 R004.1401;28302 R004.1402;28421 R004.1403;28302 R004.1404;28421 R004.1405;31364 R0\
    04.1406;31715 R004.1407;32111 R004.1408;32579 R004.1409;32697 R004.1410;32841 R004.1411;32697 \
    R004.1412;32841 R004.1413;32950 R004.1414;33077 R004.1415"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06156 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-883297) 33554432, degreeTerms% "06156 1;06160 -\
    1;16771 -1;17312 -1;19421 -2;19583 -2;23231 -1;23309 -1;24195 -1;24311 -1;26567 -2;26809 -2;30\
    914 -1;30959 -1;24592 -1;25230 -1;27598 -2;28421 -2;31666 -1;31715 -1;32544 -1;32579 -1;32763 \
    -2;32841 -2;33008 -1;33077 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06160 R004.1383;16771 R004.1416;17312 R004.1385;19421 R004.1417;19583 R004.1387;19421 R004.141\
    8;19583 R004.1389;23231 R004.1419;23309 R004.1391;24195 R004.1420;24311 R004.1393;26567 R004.1\
    421;26809 R004.1395;26567 R004.1422;26809 R004.1397;30914 R004.1423;30959 R004.1399;24592 R004\
    .1424;25230 R004.1401;27598 R004.1425;28421 R004.1403;27598 R004.1426;28421 R004.1405;31666 R0\
    04.1427;31715 R004.1407;32544 R004.1428;32579 R004.1409;32763 R004.1429;32841 R004.1411;32763 \
    R004.1430;32841 R004.1413;33008 R004.1431;33077 R004.1415"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06156 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-507163) 67108864, degreeTerms% "06156 1;06159 -\
    1;18397 -1;18661 -1;19421 -1;19583 -1;22694 -1;22940 -1;23231 -1;23309 -1;25758 -1;25897 -1;26\
    567 -1;26809 -1;30437 -1;30473 -1;30914 -1;30959 -1;27438 -1;28302 -1;27598 -1;28421 -1;31324 \
    -1;31364 -1;31666 -1;31715 -1;32631 -1;32697 -1;32763 -1;32841 -1;32892 -1;32950 -1;33008 -1;3\
    3077 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06159 R004.1432;18397 R004.1455;18661 R004.1386;19421 R004.1417;19583 R004.1387;22694 R004.143\
    4;22940 R004.1390;23231 R004.1419;23309 R004.1391;25758 R004.1435;25897 R004.1394;26567 R004.1\
    421;26809 R004.1395;30437 R004.1436;30473 R004.1398;30914 R004.1423;30959 R004.1399;27438 R004\
    .1437;28302 R004.1402;27598 R004.1425;28421 R004.1403;31324 R004.1438;31364 R004.1406;31666 R0\
    04.1427;31715 R004.1407;32631 R004.1439;32697 R004.1410;32763 R004.1429;32841 R004.1411;32892 \
    R004.1440;32950 R004.1414;33008 R004.1431;33077 R004.1415"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-507163) 67108864, degreeTerms% "06156 1;06159 -\
    1;18397 -1;18661 -1;19421 -1;19583 -1;22694 -1;22940 -1;23231 -1;23309 -1;25758 -1;25897 -1;26\
    567 -1;26809 -1;30437 -1;30473 -1;30914 -1;30959 -1;27438 -1;28302 -1;27598 -1;28421 -1;31324 \
    -1;31364 -1;31666 -1;31715 -1;32631 -1;32697 -1;32763 -1;32841 -1;32892 -1;32950 -1;33008 -1;3\
    3077 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06156 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-156839) 67108864, degreeTerms% "06156 1;06158 -\
    1;21780 -1;22133 -1;24195 -1;24311 -1;25758 -2;25897 -2;26567 -2;26809 -2;30437 -1;30473 -1;30\
    914 -1;30959 -1;32074 -1;32111 -1;32544 -1;32579 -1;32631 -2;32697 -2;32763 -2;32841 -2;32892 \
    -1;32950 -1;33008 -1;33077 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06158 R004.1383;21780 R004.1441;22133 R004.1392;24195 R004.1420;24311 R004.1393;25758 R004.143\
    5;25897 R004.1394;26567 R004.1421;26809 R004.1395;25758 R004.1442;25897 R004.1396;26567 R004.1\
    422;26809 R004.1397;30437 R004.1436;30473 R004.1398;30914 R004.1423;30959 R004.1399;32074 R004\
    .1443;32111 R004.1408;32544 R004.1428;32579 R004.1409;32631 R004.1439;32697 R004.1410;32763 R0\
    04.1429;32841 R004.1411;32631 R004.1444;32697 R004.1412;32763 R004.1430;32841 R004.1413;32892 \
    R004.1440;32950 R004.1414;33008 R004.1431;33077 R004.1415"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06156 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (742979) 67108864, degreeTerms% "06156 1;0615\
    7 -1;24152 -1;25148 -1;24592 -1;25230 -1;27438 -2;28302 -2;27598 -2;28421 -2;31324 -1;3136\
    4 -1;31666 -1;31715 -1;32074 -1;32111 -1;32544 -1;32579 -1;32631 -2;32697 -2;32763 -2;3284\
    1 -2;32892 -1;32950 -1;33008 -1;33077 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06157 R004.1383;24152 R004.1445;25148 R004.1400;24592 R004.1424;25230 R004.1401;27438 R004.143\
    7;28302 R004.1402;27598 R004.1425;28421 R004.1403;27438 R004.1446;28302 R004.1404;27598 R004.1\
    426;28421 R004.1405;31324 R004.1438;31364 R004.1406;31666 R004.1427;31715 R004.1407;32074 R004\
    .1443;32111 R004.1408;32544 R004.1428;32579 R004.1409;32631 R004.1439;32697 R004.1410;32763 R0\
    04.1429;32841 R004.1411;32631 R004.1444;32697 R004.1412;32763 R004.1430;32841 R004.1413;32892 \
    R004.1440;32950 R004.1414;33008 R004.1431;33077 R004.1415"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02423 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1465389) 67108864, degreeTerms% "02423 1;0\
    2425 -1;06168 -1;07329 -1;09616 -1;10055 -1;09671 -1;10143 -1;12879 -1;13238 -1;12338 -1;1\
    2447 -1;12832 -1;13141 -1;12931 -1;13290 -1;14493 -1;14554 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02425 P003.1073;06168 P003.1106;07329 P003.1078;09616 P003.1092;10055 P003.1079;12338 P003.110\
    0;12447 R004.1459;12832 P003.1093;13141 P003.1081;09671 P003.1104;10143 P003.1086;12879 P003.1\
    096;13238 P003.1087;12931 P003.1102;13290 P003.1088;14493 P003.1097;14554 P003.1089"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02423 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-47295) 33554432, degreeTerms% "02423 1;02433 -\
    1;04855 -1;07329 -1;07299 -1;10055 -1;07359 -1;10143 -1;12472 -1;13238 -1;07326 -1;12447 -1;10\
    053 -1;13141 -1;10139 -1;13290 -1;13234 -1;14554 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02433 P003.1073;04855 P003.1074;07299 P003.1075;07326 R004.1460;10053 P003.1077;07329 P003.107\
    8;10055 P003.1079;12447 R004.1459;13141 P003.1081;07359 P003.1082;12472 P003.1083;10139 P003.1\
    084;13234 P003.1085;10143 P003.1086;13238 P003.1087;13290 P003.1088;14554 P003.1089"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02423 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-618299) 33554432, degreeTerms% "02423 1;02429 \
    -1;06072 -1;09616 -1;07299 -1;10055 -1;12373 -1;12879 -1;12472 -1;13238 -1;09614 -1;12832 -1;1\
    0053 -1;13141 -1;12875 -1;14493 -1;13234 -1;14554 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02429 P003.1073;06072 P003.1090;07299 P003.1075;09614 P003.1091;10053 P003.1077;09616 P003.109\
    2;10055 P003.1079;12832 P003.1093;13141 P003.1081;12373 P003.1094;12472 P003.1083;12875 P003.1\
    095;13234 P003.1085;12879 P003.1096;13238 P003.1087;14493 P003.1097;14554 P003.1089"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02423 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-84023) 67108864, degreeTerms% "02423 1;02424 -\
    1;06192 -1;09671 -1;07359 -1;10143 -1;12373 -1;12879 -1;12472 -1;13238 -1;09667 -1;12931 -1;10\
    139 -1;13290 -1;12875 -1;14493 -1;13234 -1;14554 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02424 P003.1073;06192 P003.1103;07359 P003.1082;12373 P003.1094;12472 P003.1083;09667 P003.110\
    1;10139 P003.1084;12875 P003.1095;13234 P003.1085;09671 P003.1104;10143 P003.1086;12879 P003.1\
    096;13238 P003.1087;12931 P003.1102;13290 P003.1088;14493 P003.1097;14554 P003.1089"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02423 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-3045205) 67108864, degreeTerms% "02423 1;0\
    2426 -1;06164 -1;12338 -1;07326 -1;12447 -1;09614 -1;12832 -1;10053 -1;13141 -1;09667 -1;1\
    2931 -1;10139 -1;13290 -1;12875 -1;14493 -1;13234 -1;14554 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02426 P003.1073;06164 P003.1099;07326 R004.1460;09614 P003.1091;10053 P003.1077;12338 P003.110\
    0;12447 R004.1459;12832 P003.1093;13141 P003.1081;09667 P003.1101;10139 P003.1084;12875 P003.1\
    095;13234 P003.1085;12931 P003.1102;13290 P003.1088;14493 P003.1097;14554 P003.1089"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06162 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-7775) 4194304, degreeTerms% "06162 1;0616\
    8 -1;16543 -1;17313 -1;18663 -1;19584 -1;18668 -1;19595 -1;22942 -1;23315 -1;22141 -1;2431\
    3 -1;25899 -1;26811 -1;25910 -1;26829 -1;30474 -1;30964 -1;25142 -1;25201 -1;28287 -1;2837\
    8 -1;28296 -1;28397 -1;31365 -1;31720 -1;32121 -1;32580 -1;32698 -1;32842 -1;32702 -1;3284\
    6 -1;32951 -1;33078 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06168 R004.1383;16543 R004.1384;17313 R004.1385;18663 R004.1386;19584 R004.1387;18668 R004.138\
    8;19595 R004.1389;22942 R004.1390;23315 R004.1391;22141 R004.1392;24313 R004.1393;25899 R004.1\
    394;26811 R004.1395;25910 R004.1396;26829 R004.1397;30474 R004.1398;30964 R004.1399;25142 R004\
    .1447;25201 R004.1401;28287 R004.1448;28378 R004.1403;28296 R004.1449;28397 R004.1405;31365 R0\
    04.1406;31720 R004.1407;32121 R004.1408;32580 R004.1409;32698 R004.1410;32842 R004.1411;32702 \
    R004.1412;32846 R004.1413;32951 R004.1414;33078 R004.1415"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06960
end
end

/- ENReplay.Batches.Degree.B0109 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows06976


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06162 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (354797) 33554432, degreeTerms% "06162 1;0616\
    7 -1;16751 -1;17313 -1;19422 -1;19584 -1;19426 -1;19595 -1;23232 -1;23315 -1;24201 -1;2431\
    3 -1;26569 -1;26811 -1;26587 -1;26829 -1;30921 -1;30964 -1;24570 -1;25201 -1;27565 -1;2837\
    8 -1;27582 -1;28397 -1;31680 -1;31720 -1;32545 -1;32580 -1;32764 -1;32842 -1;32768 -1;3284\
    6 -1;33009 -1;33078 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06167 R004.1383;16751 R004.1416;17313 R004.1385;19422 R004.1417;19584 R004.1387;19426 R004.141\
    8;19595 R004.1389;23232 R004.1419;23315 R004.1391;24201 R004.1420;24313 R004.1393;26569 R004.1\
    421;26811 R004.1395;26587 R004.1422;26829 R004.1397;30921 R004.1423;30964 R004.1399;24570 R004\
    .1424;25201 R004.1401;27565 R004.1425;28378 R004.1403;27582 R004.1426;28397 R004.1405;31680 R0\
    04.1427;31720 R004.1407;32545 R004.1428;32580 R004.1409;32764 R004.1429;32842 R004.1411;32768 \
    R004.1430;32846 R004.1413;33009 R004.1431;33078 R004.1415"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06162 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (2272361) 67108864, degreeTerms% "06162 1;06166 -\
    1;18386 -1;18663 -1;19422 -1;19584 -1;22696 -1;22942 -1;23232 -1;23315 -1;25762 -1;25899 -1;26\
    569 -1;26811 -1;30438 -1;30474 -1;30921 -1;30964 -1;27419 -1;28287 -1;27565 -1;28378 -1;31331 \
    -1;31365 -1;31680 -1;31720 -1;32632 -1;32698 -1;32764 -1;32842 -1;32893 -1;32951 -1;33009 -1;3\
    3078 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06166 R004.1383;18386 R004.1455;18663 R004.1386;19422 R004.1417;19584 R004.1387;22696 R004.143\
    4;22942 R004.1390;23232 R004.1419;23315 R004.1391;25762 R004.1435;25899 R004.1394;26569 R004.1\
    421;26811 R004.1395;30438 R004.1436;30474 R004.1398;30921 R004.1423;30964 R004.1399;27419 R004\
    .1456;28287 R004.1448;27565 R004.1425;28378 R004.1403;31331 R004.1438;31365 R004.1406;31680 R0\
    04.1427;31720 R004.1407;32632 R004.1439;32698 R004.1410;32764 R004.1429;32842 R004.1411;32893 \
    R004.1440;32951 R004.1414;33009 R004.1431;33078 R004.1415"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06162 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-283955) 67108864, degreeTerms% "06162 1;06165 -\
    1;18404 -1;18668 -1;19426 -1;19595 -1;22696 -1;22942 -1;23232 -1;23315 -1;25780 -1;25910 -1;26\
    587 -1;26829 -1;30438 -1;30474 -1;30921 -1;30964 -1;27428 -1;28296 -1;27582 -1;28397 -1;31331 \
    -1;31365 -1;31680 -1;31720 -1;32636 -1;32702 -1;32768 -1;32846 -1;32893 -1;32951 -1;33009 -1;3\
    3078 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06165 R004.1383;18404 R004.1450;18668 R004.1388;19426 R004.1418;19595 R004.1389;22696 R004.143\
    4;22942 R004.1390;23232 R004.1419;23315 R004.1391;25780 R004.1442;25910 R004.1396;26587 R004.1\
    422;26829 R004.1397;30438 R004.1436;30474 R004.1398;30921 R004.1423;30964 R004.1399;27428 R004\
    .1446;28296 R004.1449;27582 R004.1426;28397 R004.1405;31331 R004.1438;31365 R004.1406;31680 R0\
    04.1427;31720 R004.1407;32636 R004.1444;32702 R004.1412;32768 R004.1430;32846 R004.1413;32893 \
    R004.1440;32951 R004.1414;33009 R004.1431;33078 R004.1415"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06162 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-279605) 4194304, degreeTerms% "06162 1;0616\
    4 -1;21781 -1;22141 -1;24201 -1;24313 -1;25762 -1;25899 -1;26569 -1;26811 -1;25780 -1;2591\
    0 -1;26587 -1;26829 -1;30438 -1;30474 -1;30921 -1;30964 -1;32078 -1;32121 -1;32545 -1;3258\
    0 -1;32632 -1;32698 -1;32764 -1;32842 -1;32636 -1;32702 -1;32768 -1;32846 -1;32893 -1;3295\
    1 -1;33009 -1;33078 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06164 R004.1383;21781 R004.1441;22141 R004.1392;24201 R004.1420;24313 R004.1393;25762 R004.143\
    5;25899 R004.1394;26569 R004.1421;26811 R004.1395;25780 R004.1442;25910 R004.1396;26587 R004.1\
    422;26829 R004.1397;30438 R004.1436;30474 R004.1398;30921 R004.1423;30964 R004.1399;32078 R004\
    .1452;32121 R004.1408;32545 R004.1428;32580 R004.1409;32632 R004.1439;32698 R004.1410;32764 R0\
    04.1429;32842 R004.1411;32636 R004.1444;32702 R004.1412;32768 R004.1430;32846 R004.1413;32893 \
    R004.1440;32951 R004.1414;33009 R004.1431;33078 R004.1415"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06162 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-343181) 16777216, degreeTerms% "06162 1;06163 -\
    1;24164 -1;25142 -1;24570 -1;25201 -1;27419 -1;28287 -1;27565 -1;28378 -1;27428 -1;28296 -1;27\
    582 -1;28397 -1;31331 -1;31365 -1;31680 -1;31720 -1;32078 -1;32121 -1;32545 -1;32580 -1;32632 \
    -1;32698 -1;32764 -1;32842 -1;32636 -1;32702 -1;32768 -1;32846 -1;32893 -1;32951 -1;33009 -1;3\
    3078 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06163 R004.1383;24164 R004.1445;25142 R004.1447;24570 R004.1424;25201 R004.1401;27419 R004.145\
    6;28287 R004.1448;27565 R004.1425;28378 R004.1403;27428 R004.1446;28296 R004.1449;27582 R004.1\
    426;28397 R004.1405;31331 R004.1438;31365 R004.1406;31680 R004.1427;31720 R004.1407;32078 R004\
    .1452;32121 R004.1408;32545 R004.1428;32580 R004.1409;32632 R004.1439;32698 R004.1410;32764 R0\
    04.1429;32842 R004.1411;32636 R004.1444;32702 R004.1412;32768 R004.1430;32846 R004.1413;32893 \
    R004.1440;32951 R004.1414;33009 R004.1431;33078 R004.1415"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02452 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-2900637) 33554432, degreeTerms% "02452 1;02454 \
    -1;06174 -1;07334 -1;09635 -2;10081 -2;12885 -1;13244 -1;12351 -1;12458 -1;12845 -2;13160 -2;1\
    4504 -1;14565 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02454 P003.1073;06174 P003.1106;07334 P003.1078;09635 P003.1092;10081 P003.1079;12351 P003.110\
    0;12458 R004.1459;12845 P003.1093;13160 P003.1081;09635 R004.1451;10081 P003.1108;12885 P003.1\
    096;13244 P003.1087;12845 P003.1102;13160 P003.1088;14504 P003.1097;14565 P003.1089"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02452 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1354743) 67108864, degreeTerms% "02452 1;02459 \
    -1;04866 -1;07334 -1;07311 -2;10081 -2;12477 -1;13244 -1;07332 -1;12458 -1;10079 -2;13160 -2;1\
    3241 -1;14565 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02459 P003.1073;04866 P003.1074;07311 P003.1075;07332 R004.1460;10079 P003.1077;07334 P003.107\
    8;10081 P003.1079;12458 R004.1459;13160 P003.1081;07311 P003.1082;12477 P003.1083;10079 P003.1\
    107;13241 P003.1085;10081 P003.1108;13244 P003.1087;13160 P003.1088;14565 P003.1089"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02452 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-144639) 33554432, degreeTerms% "02452 1;02453 -\
    1;06097 -1;09635 -1;07311 -1;10081 -1;12379 -1;12885 -1;12477 -1;13244 -1;09633 -1;12845 -1;10\
    079 -1;13160 -1;12882 -1;14504 -1;13241 -1;14565 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02453 P003.1109;06097 P003.1090;07311 P003.1075;09633 P003.1091;10079 P003.1077;09635 P003.109\
    2;10081 P003.1079;12845 P003.1093;13160 P003.1081;12379 P003.1094;12477 P003.1083;12882 P003.1\
    095;13241 P003.1085;12885 P003.1096;13244 P003.1087;14504 P003.1097;14565 P003.1089"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-144639) 33554432, degreeTerms% "02452 1;02453 -\
    1;06097 -1;09635 -1;07311 -1;10081 -1;12379 -1;12885 -1;12477 -1;13244 -1;09633 -1;12845 -1;10\
    079 -1;13160 -1;12882 -1;14504 -1;13241 -1;14565 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02452 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-5769323) 67108864, degreeTerms% "02452 1;02455 \
    -1;06171 -1;12351 -1;07332 -1;12458 -1;09633 -2;12845 -2;10079 -2;13160 -2;12882 -1;14504 -1;1\
    3241 -1;14565 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02455 P003.1073;06171 P003.1099;07332 R004.1460;09633 P003.1091;10079 P003.1077;12351 P003.110\
    0;12458 R004.1459;12845 P003.1093;13160 P003.1081;09633 P003.1110;10079 P003.1107;12882 P003.1\
    095;13241 P003.1085;12845 P003.1102;13160 P003.1088;14504 P003.1097;14565 P003.1089"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06169 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-8561021) 67108864, degreeTerms% "06169 1;0\
    6174 -1;16544 -1;17314 -1;18664 -2;19586 -2;22943 -1;23316 -1;22142 -1;24315 -1;25901 -2;2\
    6814 -2;30475 -1;30965 -1;25143 -1;25203 -1;28288 -2;28380 -2;31366 -1;31721 -1;32122 -1;3\
    2581 -1;32699 -2;32843 -2;32952 -1;33079 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06174 R004.1383;16544 R004.1384;17314 R004.1385;18664 R004.1386;19586 R004.1387;18664 R004.138\
    8;19586 R004.1389;22943 R004.1390;23316 R004.1391;22142 R004.1392;24315 R004.1393;25901 R004.1\
    394;26814 R004.1395;25901 R004.1396;26814 R004.1397;30475 R004.1398;30965 R004.1399;25143 R004\
    .1447;25203 R004.1401;28288 R004.1448;28380 R004.1403;28288 R004.1449;28380 R004.1405;31366 R0\
    04.1406;31721 R004.1407;32122 R004.1408;32581 R004.1409;32699 R004.1410;32843 R004.1411;32699 \
    R004.1412;32843 R004.1413;32952 R004.1414;33079 R004.1415"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06169 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (879827) 16777216, degreeTerms% "06169 1;06173 -\
    1;16752 -1;17314 -1;19423 -2;19586 -2;23233 -1;23316 -1;24202 -1;24315 -1;26572 -2;26814 -2;30\
    922 -1;30965 -1;24571 -1;25203 -1;27567 -2;28380 -2;31681 -1;31721 -1;32546 -1;32581 -1;32765 \
    -2;32843 -2;33010 -1;33079 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06173 R004.1383;16752 R004.1416;17314 R004.1385;19423 R004.1417;19586 R004.1387;19423 R004.141\
    8;19586 R004.1389;23233 R004.1419;23316 R004.1391;24202 R004.1420;24315 R004.1393;26572 R004.1\
    421;26814 R004.1395;26572 R004.1422;26814 R004.1397;30922 R004.1423;30965 R004.1399;24571 R004\
    .1424;25203 R004.1401;27567 R004.1425;28380 R004.1403;27567 R004.1426;28380 R004.1405;31681 R0\
    04.1427;31721 R004.1407;32546 R004.1428;32581 R004.1409;32765 R004.1429;32843 R004.1411;32765 \
    R004.1430;32843 R004.1413;33010 R004.1431;33079 R004.1415"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06169 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-491907) 67108864, degreeTerms% "06169 1;06\
    172 -1;18393 -1;18664 -1;19423 -1;19586 -1;22697 -1;22943 -1;23233 -1;23316 -1;25766 -1;25\
    901 -1;26572 -1;26814 -1;30439 -1;30475 -1;30922 -1;30965 -1;27422 -1;28288 -1;27567 -1;28\
    380 -1;31332 -1;31366 -1;31681 -1;31721 -1;32633 -1;32699 -1;32765 -1;32843 -1;32894 -1;32\
    952 -1;33010 -1;33079 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06172 R004.1432;18393 R004.1455;18664 R004.1386;19423 R004.1417;19586 R004.1387;22697 R004.143\
    4;22943 R004.1390;23233 R004.1419;23316 R004.1391;25766 R004.1435;25901 R004.1394;26572 R004.1\
    421;26814 R004.1395;30439 R004.1436;30475 R004.1398;30922 R004.1423;30965 R004.1399;27422 R004\
    .1456;28288 R004.1448;27567 R004.1425;28380 R004.1403;31332 R004.1438;31366 R004.1406;31681 R0\
    04.1427;31721 R004.1407;32633 R004.1439;32699 R004.1410;32765 R004.1429;32843 R004.1411;32894 \
    R004.1440;32952 R004.1414;33010 R004.1431;33079 R004.1415"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-491907) 67108864, degreeTerms% "06169 1;06\
    172 -1;18393 -1;18664 -1;19423 -1;19586 -1;22697 -1;22943 -1;23233 -1;23316 -1;25766 -1;25\
    901 -1;26572 -1;26814 -1;30439 -1;30475 -1;30922 -1;30965 -1;27422 -1;28288 -1;27567 -1;28\
    380 -1;31332 -1;31366 -1;31681 -1;31721 -1;32633 -1;32699 -1;32765 -1;32843 -1;32894 -1;32\
    952 -1;33010 -1;33079 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06169 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1703707) 33554432, degreeTerms% "06169 1;0\
    6171 -1;21782 -1;22142 -1;24202 -1;24315 -1;25766 -2;25901 -2;26572 -2;26814 -2;30439 -1;3\
    0475 -1;30922 -1;30965 -1;32079 -1;32122 -1;32546 -1;32581 -1;32633 -2;32699 -2;32765 -2;3\
    2843 -2;32894 -1;32952 -1;33010 -1;33079 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06171 R004.1383;21782 R004.1441;22142 R004.1392;24202 R004.1420;24315 R004.1393;25766 R004.143\
    5;25901 R004.1394;26572 R004.1421;26814 R004.1395;25766 R004.1442;25901 R004.1396;26572 R004.1\
    422;26814 R004.1397;30439 R004.1436;30475 R004.1398;30922 R004.1423;30965 R004.1399;32079 R004\
    .1452;32122 R004.1408;32546 R004.1428;32581 R004.1409;32633 R004.1439;32699 R004.1410;32765 R0\
    04.1429;32843 R004.1411;32633 R004.1444;32699 R004.1412;32765 R004.1430;32843 R004.1413;32894 \
    R004.1440;32952 R004.1414;33010 R004.1431;33079 R004.1415"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06169 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1226495) 67108864, degreeTerms% "06169 1;0\
    6170 -1;24165 -1;25143 -1;24571 -1;25203 -1;27422 -2;28288 -2;27567 -2;28380 -2;31332 -1;3\
    1366 -1;31681 -1;31721 -1;32079 -1;32122 -1;32546 -1;32581 -1;32633 -2;32699 -2;32765 -2;3\
    2843 -2;32894 -1;32952 -1;33010 -1;33079 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06170 R004.1383;24165 R004.1445;25143 R004.1447;24571 R004.1424;25203 R004.1401;27422 R004.145\
    6;28288 R004.1448;27567 R004.1425;28380 R004.1403;27422 R004.1458;28288 R004.1449;27567 R004.1\
    426;28380 R004.1405;31332 R004.1438;31366 R004.1406;31681 R004.1427;31721 R004.1407;32079 R004\
    .1452;32122 R004.1408;32546 R004.1428;32581 R004.1409;32633 R004.1439;32699 R004.1410;32765 R0\
    04.1429;32843 R004.1411;32633 R004.1444;32699 R004.1412;32765 R004.1430;32843 R004.1413;32894 \
    R004.1440;32952 R004.1414;33010 R004.1431;33079 R004.1415"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06976
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06992


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02437 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-668761) 33554432, degreeTerms% "02437 1;02438 -\
    1;06181 -1;07341 -1;09628 -1;10074 -1;09676 -1;10148 -1;12892 -1;13251 -1;12344 -1;12452 -1;12\
    838 -1;13153 -1;12889 -1;13248 -1;14498 -1;14559 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02438 P003.1073;06181 P003.1103;07341 P003.1082;12344 P003.1094;12452 R004.1461;09628 P003.110\
    1;10074 P003.1084;12838 P003.1095;13153 P003.1085;09676 P003.1104;10148 P003.1086;12889 P003.1\
    096;13248 P003.1087;12892 P003.1102;13251 P003.1088;14498 P003.1097;14559 P003.1089"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02437 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1757999) 67108864, degreeTerms% "02437 1;02446 \
    -1;04860 -1;07341 -1;07304 -1;10074 -1;07339 -1;10148 -1;12451 -1;13251 -1;07303 -1;12452 -1;1\
    0059 -1;13153 -1;10071 -1;13248 -1;13152 -1;14559 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02446 P003.1073;04860 P003.1074;07303 R004.1462;07304 P003.1076;10059 P003.1077;07339 P003.107\
    8;10071 P003.1079;12451 P003.1080;13152 P003.1081;07341 P003.1082;12452 R004.1461;10074 P003.1\
    084;13153 P003.1085;10148 P003.1086;13248 P003.1087;13251 P003.1088;14559 P003.1089"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02437 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2745259) 67108864, degreeTerms% "02437 1;02441 \
    -1;06090 -1;09628 -1;07304 -1;10074 -1;12342 -1;12892 -1;12451 -1;13251 -1;09620 -1;12838 -1;1\
    0059 -1;13153 -1;12837 -1;14498 -1;13152 -1;14559 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02441 P003.1073;06090 P003.1099;07304 P003.1076;09620 P003.1091;10059 P003.1077;12342 P003.110\
    0;12451 P003.1080;12837 P003.1093;13152 P003.1081;09628 P003.1101;10074 P003.1084;12838 P003.1\
    095;13153 P003.1085;12892 P003.1102;13251 P003.1088;14498 P003.1097;14559 P003.1089"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02437 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-66485) 4194304, degreeTerms% "02437 1;02439 -1;\
    06178 -1;09676 -1;07339 -1;10148 -1;12342 -1;12892 -1;12451 -1;13251 -1;09625 -1;12889 -1;1007\
    1 -1;13248 -1;12837 -1;14498 -1;13152 -1;14559 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02439 P003.1073;06178 P003.1106;07339 P003.1078;09625 P003.1092;10071 P003.1079;12342 P003.110\
    0;12451 P003.1080;12837 P003.1093;13152 P003.1081;09676 P003.1104;10148 P003.1086;12889 P003.1\
    096;13248 P003.1087;12892 P003.1102;13251 P003.1088;14498 P003.1097;14559 P003.1089"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02437 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-240759) 33554432, degreeTerms% "02437 1;02442 -\
    1;06089 -1;12344 -1;07303 -1;12452 -1;09620 -1;12838 -1;10059 -1;13153 -1;09625 -1;12889 -1;10\
    071 -1;13248 -1;12837 -1;14498 -1;13152 -1;14559 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02442 P003.1105;06089 P003.1090;07303 R004.1462;09620 P003.1091;10059 P003.1077;09625 P003.109\
    2;10071 P003.1079;12837 P003.1093;13152 P003.1081;12344 P003.1094;12452 R004.1461;12838 P003.1\
    095;13153 P003.1085;12889 P003.1096;13248 P003.1087;14498 P003.1097;14559 P003.1089"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06175 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1093693) 33554432, degreeTerms% "06175 1;06\
    181 -1;16545 -1;17315 -1;18665 -1;19587 -1;18669 -1;19596 -1;22944 -1;23317 -1;22136 -1;24\
    314 -1;25900 -1;26813 -1;25906 -1;26825 -1;30476 -1;30966 -1;25144 -1;25204 -1;28289 -1;28\
    381 -1;28297 -1;28398 -1;31367 -1;31722 -1;32123 -1;32582 -1;32700 -1;32844 -1;32703 -1;32\
    847 -1;32953 -1;33080 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06181 R004.1383;16545 R004.1384;17315 R004.1385;18665 R004.1386;19587 R004.1387;18669 R004.138\
    8;19596 R004.1389;22944 R004.1390;23317 R004.1391;22136 R004.1392;24314 R004.1393;25900 R004.1\
    394;26813 R004.1395;25906 R004.1396;26825 R004.1397;30476 R004.1398;30966 R004.1399;25144 R004\
    .1447;25204 R004.1401;28289 R004.1448;28381 R004.1403;28297 R004.1449;28398 R004.1405;31367 R0\
    04.1406;31722 R004.1407;32123 R004.1408;32582 R004.1409;32700 R004.1410;32844 R004.1411;32703 \
    R004.1412;32847 R004.1413;32953 R004.1414;33080 R004.1415"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06175 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (321261) 16777216, degreeTerms% "06175 1;0618\
    0 -1;16753 -1;17315 -1;19424 -1;19587 -1;19428 -1;19596 -1;23234 -1;23317 -1;24197 -1;2431\
    4 -1;26571 -1;26813 -1;26583 -1;26825 -1;30923 -1;30966 -1;24573 -1;25204 -1;27568 -1;2838\
    1 -1;27583 -1;28398 -1;31682 -1;31722 -1;32547 -1;32582 -1;32766 -1;32844 -1;32769 -1;3284\
    7 -1;33011 -1;33080 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06180 R004.1383;16753 R004.1416;17315 R004.1385;19424 R004.1417;19587 R004.1387;19428 R004.141\
    8;19596 R004.1389;23234 R004.1419;23317 R004.1391;24197 R004.1420;24314 R004.1393;26571 R004.1\
    421;26813 R004.1395;26583 R004.1422;26825 R004.1397;30923 R004.1423;30966 R004.1399;24573 R004\
    .1424;25204 R004.1401;27568 R004.1425;28381 R004.1403;27583 R004.1426;28398 R004.1405;31682 R0\
    04.1427;31722 R004.1407;32547 R004.1428;32582 R004.1409;32766 R004.1429;32844 R004.1411;32769 \
    R004.1430;32847 R004.1413;33011 R004.1431;33080 R004.1415"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06175 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-482065) 67108864, degreeTerms% "06175 1;06179 -\
    1;18392 -1;18665 -1;19424 -1;19587 -1;22698 -1;22944 -1;23234 -1;23317 -1;25765 -1;25900 -1;26\
    571 -1;26813 -1;30440 -1;30476 -1;30923 -1;30966 -1;27421 -1;28289 -1;27568 -1;28381 -1;31333 \
    -1;31367 -1;31682 -1;31722 -1;32634 -1;32700 -1;32766 -1;32844 -1;32895 -1;32953 -1;33011 -1;3\
    3080 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06179 R004.1383;18392 R004.1455;18665 R004.1386;19424 R004.1417;19587 R004.1387;22698 R004.143\
    4;22944 R004.1390;23234 R004.1419;23317 R004.1391;25765 R004.1435;25900 R004.1394;26571 R004.1\
    421;26813 R004.1395;30440 R004.1436;30476 R004.1398;30923 R004.1423;30966 R004.1399;27421 R004\
    .1456;28289 R004.1448;27568 R004.1425;28381 R004.1403;31333 R004.1438;31367 R004.1406;31682 R0\
    04.1427;31722 R004.1407;32634 R004.1439;32700 R004.1410;32766 R004.1429;32844 R004.1411;32895 \
    R004.1440;32953 R004.1414;33011 R004.1431;33080 R004.1415"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06175 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (92087) 33554432, degreeTerms% "06175 1;0617\
    8 -1;18405 -1;18669 -1;19428 -1;19596 -1;22698 -1;22944 -1;23234 -1;23317 -1;25778 -1;2590\
    6 -1;26583 -1;26825 -1;30440 -1;30476 -1;30923 -1;30966 -1;27429 -1;28297 -1;27583 -1;2839\
    8 -1;31333 -1;31367 -1;31682 -1;31722 -1;32637 -1;32703 -1;32769 -1;32847 -1;32895 -1;3295\
    3 -1;33011 -1;33080 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06178 R004.1383;18405 R004.1450;18669 R004.1388;19428 R004.1418;19596 R004.1389;22698 R004.143\
    4;22944 R004.1390;23234 R004.1419;23317 R004.1391;25778 R004.1442;25906 R004.1396;26583 R004.1\
    422;26825 R004.1397;30440 R004.1436;30476 R004.1398;30923 R004.1423;30966 R004.1399;27429 R004\
    .1446;28297 R004.1449;27583 R004.1426;28398 R004.1405;31333 R004.1438;31367 R004.1406;31682 R0\
    04.1427;31722 R004.1407;32637 R004.1444;32703 R004.1412;32769 R004.1430;32847 R004.1413;32895 \
    R004.1440;32953 R004.1414;33011 R004.1431;33080 R004.1415"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06175 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-833057) 33554432, degreeTerms% "06175 1;06177 -\
    1;21775 -1;22136 -1;24197 -1;24314 -1;25765 -1;25900 -1;26571 -1;26813 -1;25778 -1;25906 -1;26\
    583 -1;26825 -1;30440 -1;30476 -1;30923 -1;30966 -1;32062 -1;32123 -1;32547 -1;32582 -1;32634 \
    -1;32700 -1;32766 -1;32844 -1;32637 -1;32703 -1;32769 -1;32847 -1;32895 -1;32953 -1;33011 -1;3\
    3080 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06177 R004.1383;21775 R004.1457;22136 R004.1392;24197 R004.1420;24314 R004.1393;25765 R004.143\
    5;25900 R004.1394;26571 R004.1421;26813 R004.1395;25778 R004.1442;25906 R004.1396;26583 R004.1\
    422;26825 R004.1397;30440 R004.1436;30476 R004.1398;30923 R004.1423;30966 R004.1399;32062 R004\
    .1452;32123 R004.1408;32547 R004.1428;32582 R004.1409;32634 R004.1439;32700 R004.1410;32766 R0\
    04.1429;32844 R004.1411;32637 R004.1444;32703 R004.1412;32769 R004.1430;32847 R004.1413;32895 \
    R004.1440;32953 R004.1414;33011 R004.1431;33080 R004.1415"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06175 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1535193) 67108864, degreeTerms% "06175 1;0\
    6176 -1;24166 -1;25144 -1;24573 -1;25204 -1;27421 -1;28289 -1;27568 -1;28381 -1;27429 -1;2\
    8297 -1;27583 -1;28398 -1;31333 -1;31367 -1;31682 -1;31722 -1;32062 -1;32123 -1;32547 -1;3\
    2582 -1;32634 -1;32700 -1;32766 -1;32844 -1;32637 -1;32703 -1;32769 -1;32847 -1;32895 -1;3\
    2953 -1;33011 -1;33080 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06176 R004.1383;24166 R004.1445;25144 R004.1447;24573 R004.1424;25204 R004.1401;27421 R004.145\
    6;28289 R004.1448;27568 R004.1425;28381 R004.1403;27429 R004.1446;28297 R004.1449;27583 R004.1\
    426;28398 R004.1405;31333 R004.1438;31367 R004.1406;31682 R004.1427;31722 R004.1407;32062 R004\
    .1452;32123 R004.1408;32547 R004.1428;32582 R004.1409;32634 R004.1439;32700 R004.1410;32766 R0\
    04.1429;32844 R004.1411;32637 R004.1444;32703 R004.1412;32769 R004.1430;32847 R004.1413;32895 \
    R004.1440;32953 R004.1414;33011 R004.1431;33080 R004.1415"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02464 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-80573) 4194304, degreeTerms% "02464 1;0246\
    6 -1;06188 -1;07354 -1;09649 -1;10095 -1;09704 -1;10176 -1;12927 -1;13286 -1;12356 -1;1246\
    2 -1;12857 -1;13172 -1;12943 -1;13302 -1;14522 -1;14583 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02466 P003.1073;06188 P003.1106;07354 P003.1078;09649 P003.1092;10095 P003.1079;12356 P003.110\
    0;12462 R004.1459;12857 P003.1093;13172 P003.1081;09704 P003.1104;10176 P003.1086;12927 P003.1\
    096;13286 P003.1087;12943 P003.1102;13302 P003.1088;14522 P003.1097;14583 P003.1089"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02464 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-796893) 33554432, degreeTerms% "02464 1;02474 \
    -1;04877 -1;07354 -1;07317 -1;10095 -1;07370 -1;10176 -1;12487 -1;13286 -1;07351 -1;12462 -1;1\
    0093 -1;13172 -1;10172 -1;13302 -1;13282 -1;14583 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02474 P003.1073;04877 P003.1074;07317 P003.1075;07351 R004.1460;10093 P003.1077;07354 P003.107\
    8;10095 P003.1079;12462 R004.1459;13172 P003.1081;07370 P003.1082;12487 P003.1083;10172 P003.1\
    084;13282 P003.1085;10176 P003.1086;13286 P003.1087;13302 P003.1088;14583 P003.1089"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02464 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-492909) 33554432, degreeTerms% "02464 1;02470 \
    -1;06078 -1;09649 -1;07317 -1;10095 -1;12390 -1;12927 -1;12487 -1;13286 -1;09647 -1;12857 -1;1\
    0093 -1;13172 -1;12923 -1;14522 -1;13282 -1;14583 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02470 P003.1073;06078 P003.1090;07317 P003.1075;09647 P003.1091;10093 P003.1077;09649 P003.109\
    2;10095 P003.1079;12857 P003.1093;13172 P003.1081;12390 P003.1094;12487 P003.1083;12923 P003.1\
    095;13282 P003.1085;12927 P003.1096;13286 P003.1087;14522 P003.1097;14583 P003.1089"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02464 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-942469) 67108864, degreeTerms% "02464 1;02465 \
    -1;06128 -1;09704 -1;07370 -1;10176 -1;12390 -1;12927 -1;12487 -1;13286 -1;09700 -1;12943 -1;1\
    0172 -1;13302 -1;12923 -1;14522 -1;13282 -1;14583 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02465 P003.1073;06128 P003.1103;07370 P003.1082;12390 P003.1094;12487 P003.1083;09700 P003.110\
    1;10172 P003.1084;12923 P003.1095;13282 P003.1085;09704 P003.1104;10176 P003.1086;12927 P003.1\
    096;13286 P003.1087;12943 P003.1102;13302 P003.1088;14522 P003.1097;14583 P003.1089"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02464 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (173513) 67108864, degreeTerms% "02464 1;02467 -\
    1;06184 -1;12356 -1;07351 -1;12462 -1;09647 -1;12857 -1;10093 -1;13172 -1;09700 -1;12943 -1;10\
    172 -1;13302 -1;12923 -1;14522 -1;13282 -1;14583 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02467 P003.1073;06184 P003.1099;07351 R004.1460;09647 P003.1091;10093 P003.1077;12356 P003.110\
    0;12462 R004.1459;12857 P003.1093;13172 P003.1081;09700 P003.1101;10172 P003.1084;12923 P003.1\
    095;13282 P003.1085;12943 P003.1102;13302 P003.1088;14522 P003.1097;14583 P003.1089"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06992
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07008


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06182 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-402815) 33554432, degreeTerms% "06182 1;06188 -\
    1;16546 -1;17316 -1;18666 -1;19589 -1;18670 -1;19598 -1;22945 -1;23320 -1;22143 -1;24316 -1;25\
    903 -1;26816 -1;25912 -1;26831 -1;30480 -1;30970 -1;25147 -1;25208 -1;28294 -1;28386 -1;28301 \
    -1;28403 -1;31371 -1;31726 -1;32124 -1;32583 -1;32701 -1;32845 -1;32704 -1;32848 -1;32954 -1;3\
    3081 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06188 R004.1383;16546 R004.1384;17316 R004.1385;18666 R004.1386;19589 R004.1387;18670 R004.138\
    8;19598 R004.1389;22945 R004.1390;23320 R004.1391;22143 R004.1392;24316 R004.1393;25903 R004.1\
    394;26816 R004.1395;25912 R004.1396;26831 R004.1397;30480 R004.1398;30970 R004.1399;25147 R004\
    .1447;25208 R004.1401;28294 R004.1448;28386 R004.1403;28301 R004.1449;28403 R004.1405;31371 R0\
    04.1406;31726 R004.1407;32124 R004.1408;32583 R004.1409;32701 R004.1410;32845 R004.1411;32704 \
    R004.1412;32848 R004.1413;32954 R004.1414;33081 R004.1415"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06182 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-193539) 33554432, degreeTerms% "06182 1;06187 -\
    1;16757 -1;17316 -1;19425 -1;19589 -1;19429 -1;19598 -1;23235 -1;23320 -1;24205 -1;24316 -1;26\
    574 -1;26816 -1;26589 -1;26831 -1;30927 -1;30970 -1;24577 -1;25208 -1;27572 -1;28386 -1;27587 \
    -1;28403 -1;31686 -1;31726 -1;32548 -1;32583 -1;32767 -1;32845 -1;32770 -1;32848 -1;33012 -1;3\
    3081 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06187 R004.1383;16757 R004.1416;17316 R004.1385;19425 R004.1417;19589 R004.1387;19429 R004.141\
    8;19598 R004.1389;23235 R004.1419;23320 R004.1391;24205 R004.1420;24316 R004.1393;26574 R004.1\
    421;26816 R004.1395;26589 R004.1422;26831 R004.1397;30927 R004.1423;30970 R004.1399;24577 R004\
    .1424;25208 R004.1401;27572 R004.1425;28386 R004.1403;27587 R004.1426;28403 R004.1405;31686 R0\
    04.1427;31726 R004.1407;32548 R004.1428;32583 R004.1409;32767 R004.1429;32845 R004.1411;32770 \
    R004.1430;32848 R004.1413;33012 R004.1431;33081 R004.1415"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06182 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-545963) 67108864, degreeTerms% "06182 1;06186 -\
    1;18387 -1;18666 -1;19425 -1;19589 -1;22699 -1;22945 -1;23235 -1;23320 -1;25764 -1;25903 -1;26\
    574 -1;26816 -1;30444 -1;30480 -1;30927 -1;30970 -1;27424 -1;28294 -1;27572 -1;28386 -1;31337 \
    -1;31371 -1;31686 -1;31726 -1;32635 -1;32701 -1;32767 -1;32845 -1;32896 -1;32954 -1;33012 -1;3\
    3081 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06186 R004.1383;18387 R004.1455;18666 R004.1386;19425 R004.1417;19589 R004.1387;22699 R004.143\
    4;22945 R004.1390;23235 R004.1419;23320 R004.1391;25764 R004.1435;25903 R004.1394;26574 R004.1\
    421;26816 R004.1395;30444 R004.1436;30480 R004.1398;30927 R004.1423;30970 R004.1399;27424 R004\
    .1456;28294 R004.1448;27572 R004.1425;28386 R004.1403;31337 R004.1438;31371 R004.1406;31686 R0\
    04.1427;31726 R004.1407;32635 R004.1439;32701 R004.1410;32767 R004.1429;32845 R004.1411;32896 \
    R004.1440;32954 R004.1414;33012 R004.1431;33081 R004.1415"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06182 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-5637) 524288, degreeTerms% "06182 1;06185 -1;18\
    399 -1;18670 -1;19429 -1;19598 -1;22699 -1;22945 -1;23235 -1;23320 -1;25775 -1;25912 -1;26589 \
    -1;26831 -1;30444 -1;30480 -1;30927 -1;30970 -1;27433 -1;28301 -1;27587 -1;28403 -1;31337 -1;3\
    1371 -1;31686 -1;31726 -1;32638 -1;32704 -1;32770 -1;32848 -1;32896 -1;32954 -1;33012 -1;3308\
    1 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06185 R004.1383;18399 R004.1463;18670 R004.1388;19429 R004.1418;19598 R004.1389;22699 R004.143\
    4;22945 R004.1390;23235 R004.1419;23320 R004.1391;25775 R004.1442;25912 R004.1396;26589 R004.1\
    422;26831 R004.1397;30444 R004.1436;30480 R004.1398;30927 R004.1423;30970 R004.1399;27433 R004\
    .1446;28301 R004.1449;27587 R004.1426;28403 R004.1405;31337 R004.1438;31371 R004.1406;31686 R0\
    04.1427;31726 R004.1407;32638 R004.1444;32704 R004.1412;32770 R004.1430;32848 R004.1413;32896 \
    R004.1440;32954 R004.1414;33012 R004.1431;33081 R004.1415"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06182 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-522141) 16777216, degreeTerms% "06182 1;06184 -\
    1;21783 -1;22143 -1;24205 -1;24316 -1;25764 -1;25903 -1;26574 -1;26816 -1;25775 -1;25912 -1;26\
    589 -1;26831 -1;30444 -1;30480 -1;30927 -1;30970 -1;32080 -1;32124 -1;32548 -1;32583 -1;32635 \
    -1;32701 -1;32767 -1;32845 -1;32638 -1;32704 -1;32770 -1;32848 -1;32896 -1;32954 -1;33012 -1;3\
    3081 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06184 R004.1383;21783 R004.1441;22143 R004.1392;24205 R004.1420;24316 R004.1393;25764 R004.143\
    5;25903 R004.1394;26574 R004.1421;26816 R004.1395;25775 R004.1442;25912 R004.1396;26589 R004.1\
    422;26831 R004.1397;30444 R004.1436;30480 R004.1398;30927 R004.1423;30970 R004.1399;32080 R004\
    .1452;32124 R004.1408;32548 R004.1428;32583 R004.1409;32635 R004.1439;32701 R004.1410;32767 R0\
    04.1429;32845 R004.1411;32638 R004.1444;32704 R004.1412;32770 R004.1430;32848 R004.1413;32896 \
    R004.1440;32954 R004.1414;33012 R004.1431;33081 R004.1415"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06182 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-578837) 67108864, degreeTerms% "06182 1;06183 -\
    1;24168 -1;25147 -1;24577 -1;25208 -1;27424 -1;28294 -1;27572 -1;28386 -1;27433 -1;28301 -1;27\
    587 -1;28403 -1;31337 -1;31371 -1;31686 -1;31726 -1;32080 -1;32124 -1;32548 -1;32583 -1;32635 \
    -1;32701 -1;32767 -1;32845 -1;32638 -1;32704 -1;32770 -1;32848 -1;32896 -1;32954 -1;33012 -1;3\
    3081 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06183 R004.1383;24168 R004.1445;25147 R004.1447;24577 R004.1424;25208 R004.1401;27424 R004.145\
    6;28294 R004.1448;27572 R004.1425;28386 R004.1403;27433 R004.1446;28301 R004.1449;27587 R004.1\
    426;28403 R004.1405;31337 R004.1438;31371 R004.1406;31686 R004.1427;31726 R004.1407;32080 R004\
    .1452;32124 R004.1408;32548 R004.1428;32583 R004.1409;32635 R004.1439;32701 R004.1410;32767 R0\
    04.1429;32845 R004.1411;32638 R004.1444;32704 R004.1412;32770 R004.1430;32848 R004.1413;32896 \
    R004.1440;32954 R004.1414;33012 R004.1431;33081 R004.1415"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02421 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1540361) 67108864, degreeTerms% "02421 1;02422 \
    -1;06194 -1;07360 -1;09670 -2;10142 -2;12933 -1;13292 -1;12375 -1;12473 -1;12876 -2;13235 -2;1\
    4492 -1;14553 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02422 P003.1073;06194 P003.1103;07360 P003.1082;12375 P003.1094;12473 R004.1461;09670 P003.110\
    1;10142 P003.1084;12876 P003.1095;13235 P003.1085;09670 P003.1104;10142 P003.1086;12876 P003.1\
    096;13235 P003.1087;12933 P003.1102;13292 P003.1088;14492 P003.1097;14553 P003.1089"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02421 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-47477) 33554432, degreeTerms% "02421 1;0243\
    2 -1;04854 -1;07360 -1;07327 -2;10142 -2;12446 -1;13292 -1;07298 -1;12473 -1;10052 -2;1323\
    5 -2;13140 -1;14553 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02432 P003.1073;04854 P003.1074;07298 R004.1462;07327 P003.1076;10052 P003.1077;07327 P003.107\
    8;10052 P003.1079;12446 P003.1080;13140 P003.1081;07360 P003.1082;12473 R004.1461;10142 P003.1\
    084;13235 P003.1085;10142 P003.1086;13235 P003.1087;13292 P003.1088;14553 P003.1089"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02421 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-3181) 8388608, degreeTerms% "02421 1;02424 -1;0\
    6165 -1;09670 -1;07327 -1;10142 -1;12336 -1;12933 -1;12446 -1;13292 -1;09613 -1;12876 -1;1005\
    2 -1;13235 -1;12831 -1;14492 -1;13140 -1;14553 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02424 P003.1098;06165 P003.1099;07327 P003.1076;09613 P003.1091;10052 P003.1077;12336 P003.110\
    0;12446 P003.1080;12831 P003.1093;13140 P003.1081;09670 P003.1101;10142 P003.1084;12876 P003.1\
    095;13235 P003.1085;12933 P003.1102;13292 P003.1088;14492 P003.1097;14553 P003.1089"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-3181) 8388608, degreeTerms% "02421 1;02424 -1;0\
    6165 -1;09670 -1;07327 -1;10142 -1;12336 -1;12933 -1;12446 -1;13292 -1;09613 -1;12876 -1;1005\
    2 -1;13235 -1;12831 -1;14492 -1;13140 -1;14553 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02421 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-51355) 33554432, degreeTerms% "02421 1;02428 -\
    1;06071 -1;12375 -1;07298 -1;12473 -1;09613 -2;12876 -2;10052 -2;13235 -2;12831 -1;14492 -1;13\
    140 -1;14553 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02428 P003.1073;06071 P003.1090;07298 R004.1462;09613 P003.1091;10052 P003.1077;09613 P003.109\
    2;10052 P003.1079;12831 P003.1093;13140 P003.1081;12375 P003.1094;12473 R004.1461;12876 P003.1\
    095;13235 P003.1085;12876 P003.1096;13235 P003.1087;14492 P003.1097;14553 P003.1089"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06189 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2057321) 67108864, degreeTerms% "06189 1;0\
    6194 -1;16547 -1;17317 -1;18672 -2;19599 -2;22948 -1;23321 -1;22134 -1;24318 -1;25905 -2;2\
    6824 -2;30481 -1;30971 -1;25149 -1;25217 -1;28303 -2;28405 -2;31372 -1;31727 -1;32125 -1;3\
    2584 -1;32705 -2;32849 -2;32955 -1;33082 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06194 R004.1383;16547 R004.1384;17317 R004.1385;18672 R004.1386;19599 R004.1387;18672 R004.138\
    8;19599 R004.1389;22948 R004.1390;23321 R004.1391;22134 R004.1392;24318 R004.1393;25905 R004.1\
    394;26824 R004.1395;25905 R004.1396;26824 R004.1397;30481 R004.1398;30971 R004.1399;25149 R004\
    .1447;25217 R004.1401;28303 R004.1448;28405 R004.1403;28303 R004.1449;28405 R004.1405;31372 R0\
    04.1406;31727 R004.1407;32125 R004.1408;32584 R004.1409;32705 R004.1410;32849 R004.1411;32705 \
    R004.1412;32849 R004.1413;32955 R004.1414;33082 R004.1415"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06189 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-132847) 67108864, degreeTerms% "06189 1;06193 \
    -1;16758 -1;17317 -1;19431 -2;19599 -2;23237 -1;23321 -1;24196 -1;24318 -1;26582 -2;26824 -2;3\
    0928 -1;30971 -1;24584 -1;25217 -1;27589 -2;28405 -2;31687 -1;31727 -1;32549 -1;32584 -1;3277\
    1 -2;32849 -2;33013 -1;33082 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06193 R004.1383;16758 R004.1416;17317 R004.1385;19431 R004.1417;19599 R004.1387;19431 R004.141\
    8;19599 R004.1389;23237 R004.1419;23321 R004.1391;24196 R004.1420;24318 R004.1393;26582 R004.1\
    421;26824 R004.1395;26582 R004.1422;26824 R004.1397;30928 R004.1423;30971 R004.1399;24584 R004\
    .1424;25217 R004.1401;27589 R004.1425;28405 R004.1403;27589 R004.1426;28405 R004.1405;31687 R0\
    04.1427;31727 R004.1407;32549 R004.1428;32584 R004.1409;32771 R004.1429;32849 R004.1411;32771 \
    R004.1430;32849 R004.1413;33013 R004.1431;33082 R004.1415"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06189 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-161829) 67108864, degreeTerms% "06189 1;06\
    192 -1;18404 -1;18672 -1;19431 -1;19599 -1;22702 -1;22948 -1;23237 -1;23321 -1;25777 -1;25\
    905 -1;26582 -1;26824 -1;30445 -1;30481 -1;30928 -1;30971 -1;27428 -1;28303 -1;27589 -1;28\
    405 -1;31338 -1;31372 -1;31687 -1;31727 -1;32639 -1;32705 -1;32771 -1;32849 -1;32897 -1;32\
    955 -1;33013 -1;33082 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06192 R004.1432;18404 R004.1455;18672 R004.1386;19431 R004.1417;19599 R004.1387;22702 R004.143\
    4;22948 R004.1390;23237 R004.1419;23321 R004.1391;25777 R004.1435;25905 R004.1394;26582 R004.1\
    421;26824 R004.1395;30445 R004.1436;30481 R004.1398;30928 R004.1423;30971 R004.1399;27428 R004\
    .1456;28303 R004.1448;27589 R004.1425;28405 R004.1403;31338 R004.1438;31372 R004.1406;31687 R0\
    04.1427;31727 R004.1407;32639 R004.1439;32705 R004.1410;32771 R004.1429;32849 R004.1411;32897 \
    R004.1440;32955 R004.1414;33013 R004.1431;33082 R004.1415"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-161829) 67108864, degreeTerms% "06189 1;06\
    192 -1;18404 -1;18672 -1;19431 -1;19599 -1;22702 -1;22948 -1;23237 -1;23321 -1;25777 -1;25\
    905 -1;26582 -1;26824 -1;30445 -1;30481 -1;30928 -1;30971 -1;27428 -1;28303 -1;27589 -1;28\
    405 -1;31338 -1;31372 -1;31687 -1;31727 -1;32639 -1;32705 -1;32771 -1;32849 -1;32897 -1;32\
    955 -1;33013 -1;33082 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06189 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-56905) 33554432, degreeTerms% "06189 1;06191 -\
    1;21771 -1;22134 -1;24196 -1;24318 -1;25777 -2;25905 -2;26582 -2;26824 -2;30445 -1;30481 -1;30\
    928 -1;30971 -1;32057 -1;32125 -1;32549 -1;32584 -1;32639 -2;32705 -2;32771 -2;32849 -2;32897 \
    -1;32955 -1;33013 -1;33082 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06191 R004.1383;21771 R004.1457;22134 R004.1392;24196 R004.1420;24318 R004.1393;25777 R004.143\
    5;25905 R004.1394;26582 R004.1421;26824 R004.1395;25777 R004.1442;25905 R004.1396;26582 R004.1\
    422;26824 R004.1397;30445 R004.1436;30481 R004.1398;30928 R004.1423;30971 R004.1399;32057 R004\
    .1452;32125 R004.1408;32549 R004.1428;32584 R004.1409;32639 R004.1439;32705 R004.1410;32771 R0\
    04.1429;32849 R004.1411;32639 R004.1444;32705 R004.1412;32771 R004.1430;32849 R004.1413;32897 \
    R004.1440;32955 R004.1414;33013 R004.1431;33082 R004.1415"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07008
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07024


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06189 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1628515) 67108864, degreeTerms% "06189 1;06190 \
    -1;24169 -1;25149 -1;24584 -1;25217 -1;27428 -2;28303 -2;27589 -2;28405 -2;31338 -1;31372 -1;3\
    1687 -1;31727 -1;32057 -1;32125 -1;32549 -1;32584 -1;32639 -2;32705 -2;32771 -2;32849 -2;3289\
    7 -1;32955 -1;33013 -1;33082 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06190 R004.1383;24169 R004.1445;25149 R004.1447;24584 R004.1424;25217 R004.1401;27428 R004.145\
    6;28303 R004.1448;27589 R004.1425;28405 R004.1403;27428 R004.1458;28303 R004.1449;27589 R004.1\
    426;28405 R004.1405;31338 R004.1438;31372 R004.1406;31687 R004.1427;31727 R004.1407;32057 R004\
    .1452;32125 R004.1408;32549 R004.1428;32584 R004.1409;32639 R004.1439;32705 R004.1410;32771 R0\
    04.1429;32849 R004.1411;32639 R004.1444;32705 R004.1412;32771 R004.1430;32849 R004.1413;32897 \
    R004.1440;32955 R004.1414;33013 R004.1431;33082 R004.1415"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02478 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-340621) 16777216, degreeTerms% "02478 1;02479 -\
    1;06200 -1;07383 -1;09689 -2;10161 -2;12958 -1;13317 -1;12386 -1;12483 -1;12903 -2;13262 -2;14\
    527 -1;14588 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02479 P003.1073;06200 P003.1103;07383 P003.1082;12386 P003.1094;12483 R004.1461;09689 P003.110\
    1;10161 P003.1084;12903 P003.1095;13262 P003.1085;09689 P003.1104;10161 P003.1086;12903 P003.1\
    096;13262 P003.1087;12958 P003.1102;13317 P003.1088;14527 P003.1097;14588 P003.1089"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02478 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (85009) 16777216, degreeTerms% "02478 1;02489 -1;\
    04882 -1;07383 -1;07346 -2;10161 -2;12466 -1;13317 -1;07321 -1;12483 -1;10106 -2;13262 -2;1318\
    4 -1;14588 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02489 P003.1073;04882 P003.1074;07321 R004.1462;07346 P003.1076;10106 P003.1077;07346 P003.107\
    8;10106 P003.1079;12466 P003.1080;13184 P003.1081;07383 P003.1082;12483 R004.1461;10161 P003.1\
    084;13262 P003.1085;10161 P003.1086;13262 P003.1087;13317 P003.1088;14588 P003.1089"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02478 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-495973) 67108864, degreeTerms% "02478 1;02481 -\
    1;06121 -1;09689 -1;07346 -1;10161 -1;12360 -1;12958 -1;12466 -1;13317 -1;09660 -1;12903 -1;10\
    106 -1;13262 -1;12869 -1;14527 -1;13184 -1;14588 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02481 P003.1098;06121 P003.1099;07346 P003.1076;09660 P003.1091;10106 P003.1077;12360 P003.110\
    0;12466 P003.1080;12869 P003.1093;13184 P003.1081;09689 P003.1101;10161 P003.1084;12903 P003.1\
    095;13262 P003.1085;12958 P003.1102;13317 P003.1088;14527 P003.1097;14588 P003.1089"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-495973) 67108864, degreeTerms% "02478 1;02481 -\
    1;06121 -1;09689 -1;07346 -1;10161 -1;12360 -1;12958 -1;12466 -1;13317 -1;09660 -1;12903 -1;10\
    106 -1;13262 -1;12869 -1;14527 -1;13184 -1;14588 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02478 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-220655) 33554432, degreeTerms% "02478 1;02485 -\
    1;06102 -1;12386 -1;07321 -1;12483 -1;09660 -2;12903 -2;10106 -2;13262 -2;12869 -1;14527 -1;13\
    184 -1;14588 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02485 P003.1073;06102 P003.1090;07321 R004.1462;09660 P003.1091;10106 P003.1077;09660 P003.109\
    2;10106 P003.1079;12869 P003.1093;13184 P003.1081;12386 P003.1094;12483 R004.1461;12903 P003.1\
    095;13262 P003.1085;12903 P003.1096;13262 P003.1087;14527 P003.1097;14588 P003.1089"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06195 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-12651) 1048576, degreeTerms% "06195 1;0620\
    0 -1;16548 -1;17319 -1;18673 -2;19601 -2;22949 -1;23323 -1;22137 -1;24320 -1;25908 -2;2682\
    7 -2;30483 -1;30973 -1;25151 -1;25221 -1;28306 -2;28410 -2;31374 -1;31729 -1;32126 -1;3258\
    5 -1;32706 -2;32850 -2;32956 -1;33083 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06200 R004.1383;16548 R004.1384;17319 R004.1385;18673 R004.1386;19601 R004.1387;18673 R004.138\
    8;19601 R004.1389;22949 R004.1390;23323 R004.1391;22137 R004.1392;24320 R004.1393;25908 R004.1\
    394;26827 R004.1395;25908 R004.1396;26827 R004.1397;30483 R004.1398;30973 R004.1399;25151 R004\
    .1447;25221 R004.1401;28306 R004.1448;28410 R004.1403;28306 R004.1449;28410 R004.1405;31374 R0\
    04.1406;31729 R004.1407;32126 R004.1408;32585 R004.1409;32706 R004.1410;32850 R004.1411;32706 \
    R004.1412;32850 R004.1413;32956 R004.1414;33083 R004.1415"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06195 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-197365) 67108864, degreeTerms% "06195 1;06199 -\
    1;16762 -1;17319 -1;19432 -2;19601 -2;23238 -1;23323 -1;24200 -1;24320 -1;26585 -2;26827 -2;30\
    931 -1;30973 -1;24588 -1;25221 -1;27593 -2;28410 -2;31690 -1;31729 -1;32550 -1;32585 -1;32772 \
    -2;32850 -2;33014 -1;33083 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06199 R004.1383;16762 R004.1416;17319 R004.1385;19432 R004.1417;19601 R004.1387;19432 R004.141\
    8;19601 R004.1389;23238 R004.1419;23323 R004.1391;24200 R004.1420;24320 R004.1393;26585 R004.1\
    421;26827 R004.1395;26585 R004.1422;26827 R004.1397;30931 R004.1423;30973 R004.1399;24588 R004\
    .1424;25221 R004.1401;27593 R004.1425;28410 R004.1403;27593 R004.1426;28410 R004.1405;31690 R0\
    04.1427;31729 R004.1407;32550 R004.1428;32585 R004.1409;32772 R004.1429;32850 R004.1411;32772 \
    R004.1430;32850 R004.1413;33014 R004.1431;33083 R004.1415"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06195 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-485355) 67108864, degreeTerms% "06195 1;06198 -\
    1;18398 -1;18673 -1;19432 -1;19601 -1;22703 -1;22949 -1;23238 -1;23323 -1;25774 -1;25908 -1;26\
    585 -1;26827 -1;30448 -1;30483 -1;30931 -1;30973 -1;27431 -1;28306 -1;27593 -1;28410 -1;31341 \
    -1;31374 -1;31690 -1;31729 -1;32640 -1;32706 -1;32772 -1;32850 -1;32898 -1;32956 -1;33014 -1;3\
    3083 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06198 R004.1432;18398 R004.1455;18673 R004.1386;19432 R004.1417;19601 R004.1387;22703 R004.143\
    4;22949 R004.1390;23238 R004.1419;23323 R004.1391;25774 R004.1435;25908 R004.1394;26585 R004.1\
    421;26827 R004.1395;30448 R004.1436;30483 R004.1398;30931 R004.1423;30973 R004.1399;27431 R004\
    .1456;28306 R004.1448;27593 R004.1425;28410 R004.1403;31341 R004.1438;31374 R004.1406;31690 R0\
    04.1427;31729 R004.1407;32640 R004.1439;32706 R004.1410;32772 R004.1429;32850 R004.1411;32898 \
    R004.1440;32956 R004.1414;33014 R004.1431;33083 R004.1415"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-485355) 67108864, degreeTerms% "06195 1;06198 -\
    1;18398 -1;18673 -1;19432 -1;19601 -1;22703 -1;22949 -1;23238 -1;23323 -1;25774 -1;25908 -1;26\
    585 -1;26827 -1;30448 -1;30483 -1;30931 -1;30973 -1;27431 -1;28306 -1;27593 -1;28410 -1;31341 \
    -1;31374 -1;31690 -1;31729 -1;32640 -1;32706 -1;32772 -1;32850 -1;32898 -1;32956 -1;33014 -1;3\
    3083 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06195 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-559909) 67108864, degreeTerms% "06195 1;06197 \
    -1;21776 -1;22137 -1;24200 -1;24320 -1;25774 -2;25908 -2;26585 -2;26827 -2;30448 -1;30483 -1;3\
    0931 -1;30973 -1;32064 -1;32126 -1;32550 -1;32585 -1;32640 -2;32706 -2;32772 -2;32850 -2;3289\
    8 -1;32956 -1;33014 -1;33083 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06197 R004.1383;21776 R004.1457;22137 R004.1392;24200 R004.1420;24320 R004.1393;25774 R004.143\
    5;25908 R004.1394;26585 R004.1421;26827 R004.1395;25774 R004.1442;25908 R004.1396;26585 R004.1\
    422;26827 R004.1397;30448 R004.1436;30483 R004.1398;30931 R004.1423;30973 R004.1399;32064 R004\
    .1452;32126 R004.1408;32550 R004.1428;32585 R004.1409;32640 R004.1439;32706 R004.1410;32772 R0\
    04.1429;32850 R004.1411;32640 R004.1444;32706 R004.1412;32772 R004.1430;32850 R004.1413;32898 \
    R004.1440;32956 R004.1414;33014 R004.1431;33083 R004.1415"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06195 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-759443) 67108864, degreeTerms% "06195 1;06196 \
    -1;24171 -1;25151 -1;24588 -1;25221 -1;27431 -2;28306 -2;27593 -2;28410 -2;31341 -1;31374 -1;3\
    1690 -1;31729 -1;32064 -1;32126 -1;32550 -1;32585 -1;32640 -2;32706 -2;32772 -2;32850 -2;3289\
    8 -1;32956 -1;33014 -1;33083 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06196 R004.1383;24171 R004.1445;25151 R004.1447;24588 R004.1424;25221 R004.1401;27431 R004.145\
    6;28306 R004.1448;27593 R004.1425;28410 R004.1403;27431 R004.1458;28306 R004.1449;27593 R004.1\
    426;28410 R004.1405;31341 R004.1438;31374 R004.1406;31690 R004.1427;31729 R004.1407;32064 R004\
    .1452;32126 R004.1408;32550 R004.1428;32585 R004.1409;32640 R004.1439;32706 R004.1410;32772 R0\
    04.1429;32850 R004.1411;32640 R004.1444;32706 R004.1412;32772 R004.1430;32850 R004.1413;32898 \
    R004.1440;32956 R004.1414;33014 R004.1431;33083 R004.1415"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02496 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-2310863) 67108864, degreeTerms% "02496 1;0\
    2498 -1;06206 -1;07405 -1;09736 -2;10208 -2;13028 -1;13387 -1;12410 -1;12499 -1;12987 -2;1\
    3346 -2;14534 -1;14595 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02498 P003.1073;06206 P003.1106;07405 P003.1078;09736 P003.1092;10208 P003.1079;12410 P003.110\
    0;12499 R004.1459;12987 P003.1093;13346 P003.1081;09736 R004.1451;10208 P003.1108;13028 P003.1\
    096;13387 P003.1087;12987 P003.1102;13346 P003.1088;14534 P003.1097;14595 P003.1089"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02496 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (796859) 67108864, degreeTerms% "02496 1;02503 -\
    1;04898 -1;07405 -1;07388 -2;10208 -2;12507 -1;13387 -1;07403 -1;12499 -1;10206 -2;13346 -2;13\
    384 -1;14595 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02503 P003.1073;04898 P003.1074;07388 P003.1075;07403 R004.1460;10206 P003.1077;07405 P003.107\
    8;10208 P003.1079;12499 R004.1459;13346 P003.1081;07388 P003.1082;12507 P003.1083;10206 P003.1\
    107;13384 P003.1085;10208 P003.1108;13387 P003.1087;13346 P003.1088;14595 P003.1089"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02496 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-413857) 67108864, degreeTerms% "02496 1;02497 \
    -1;06109 -1;09736 -1;07388 -1;10208 -1;12424 -1;13028 -1;12507 -1;13387 -1;09734 -1;12987 -1;1\
    0206 -1;13346 -1;13025 -1;14534 -1;13384 -1;14595 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02497 P003.1109;06109 P003.1090;07388 P003.1075;09734 P003.1091;10206 P003.1077;09736 P003.109\
    2;10208 P003.1079;12987 P003.1093;13346 P003.1081;12424 P003.1094;12507 P003.1083;13025 P003.1\
    095;13384 P003.1085;13028 P003.1096;13387 P003.1087;14534 P003.1097;14595 P003.1089"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-413857) 67108864, degreeTerms% "02496 1;02497 \
    -1;06109 -1;09736 -1;07388 -1;10208 -1;12424 -1;13028 -1;12507 -1;13387 -1;09734 -1;12987 -1;1\
    0206 -1;13346 -1;13025 -1;14534 -1;13384 -1;14595 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows07024
end
end

/- ENReplay.Batches.Degree.B0110 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows07040


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02496 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-5275135) 67108864, degreeTerms% "02496 1;02499 \
    -1;06203 -1;12410 -1;07403 -1;12499 -1;09734 -2;12987 -2;10206 -2;13346 -2;13025 -1;14534 -1;1\
    3384 -1;14595 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02499 P003.1073;06203 P003.1099;07403 R004.1460;09734 P003.1091;10206 P003.1077;12410 P003.110\
    0;12499 R004.1459;12987 P003.1093;13346 P003.1081;09734 P003.1110;10206 P003.1107;13025 P003.1\
    095;13384 P003.1085;12987 P003.1102;13346 P003.1088;14534 P003.1097;14595 P003.1089"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06201 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1395875) 67108864, degreeTerms% "06201 1;06206 \
    -1;16549 -1;17320 -1;18675 -2;19604 -2;22951 -1;23327 -1;22144 -1;24322 -1;25917 -2;26836 -2;3\
    0484 -1;30974 -1;25153 -1;25235 -1;28310 -2;28430 -2;31375 -1;31730 -1;32127 -1;32586 -1;3270\
    7 -2;32851 -2;32957 -1;33084 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06206 R004.1383;16549 R004.1384;17320 R004.1385;18675 R004.1386;19604 R004.1387;18675 R004.138\
    8;19604 R004.1389;22951 R004.1390;23327 R004.1391;22144 R004.1392;24322 R004.1393;25917 R004.1\
    394;26836 R004.1395;25917 R004.1396;26836 R004.1397;30484 R004.1398;30974 R004.1399;25153 R004\
    .1447;25235 R004.1401;28310 R004.1448;28430 R004.1403;28310 R004.1449;28430 R004.1405;31375 R0\
    04.1406;31730 R004.1407;32127 R004.1408;32586 R004.1409;32707 R004.1410;32851 R004.1411;32707 \
    R004.1412;32851 R004.1413;32957 R004.1414;33084 R004.1415"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06201 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-18839) 67108864, degreeTerms% "06201 1;0620\
    5 -1;16772 -1;17320 -1;19433 -2;19604 -2;23239 -1;23327 -1;24211 -1;24322 -1;26594 -2;2683\
    6 -2;30938 -1;30974 -1;24598 -1;25235 -1;27607 -2;28430 -2;31697 -1;31730 -1;32551 -1;3258\
    6 -1;32773 -2;32851 -2;33015 -1;33084 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06205 R004.1383;16772 R004.1416;17320 R004.1385;19433 R004.1417;19604 R004.1387;19433 R004.141\
    8;19604 R004.1389;23239 R004.1419;23327 R004.1391;24211 R004.1420;24322 R004.1393;26594 R004.1\
    421;26836 R004.1395;26594 R004.1422;26836 R004.1397;30938 R004.1423;30974 R004.1399;24598 R004\
    .1424;25235 R004.1401;27607 R004.1425;28430 R004.1403;27607 R004.1426;28430 R004.1405;31697 R0\
    04.1427;31730 R004.1407;32551 R004.1428;32586 R004.1409;32773 R004.1429;32851 R004.1411;32773 \
    R004.1430;32851 R004.1413;33015 R004.1431;33084 R004.1415"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06201 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-84749) 33554432, degreeTerms% "06201 1;0620\
    4 -1;18394 -1;18675 -1;19433 -1;19604 -1;22705 -1;22951 -1;23239 -1;23327 -1;25773 -1;2591\
    7 -1;26594 -1;26836 -1;30455 -1;30484 -1;30938 -1;30974 -1;27440 -1;28310 -1;27607 -1;2843\
    0 -1;31348 -1;31375 -1;31697 -1;31730 -1;32641 -1;32707 -1;32773 -1;32851 -1;32899 -1;3295\
    7 -1;33015 -1;33084 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06204 R004.1432;18394 R004.1455;18675 R004.1386;19433 R004.1417;19604 R004.1387;22705 R004.143\
    4;22951 R004.1390;23239 R004.1419;23327 R004.1391;25773 R004.1435;25917 R004.1394;26594 R004.1\
    421;26836 R004.1395;30455 R004.1436;30484 R004.1398;30938 R004.1423;30974 R004.1399;27440 R004\
    .1456;28310 R004.1448;27607 R004.1425;28430 R004.1403;31348 R004.1438;31375 R004.1406;31697 R0\
    04.1427;31730 R004.1407;32641 R004.1439;32707 R004.1410;32773 R004.1429;32851 R004.1411;32899 \
    R004.1440;32957 R004.1414;33015 R004.1431;33084 R004.1415"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-84749) 33554432, degreeTerms% "06201 1;0620\
    4 -1;18394 -1;18675 -1;19433 -1;19604 -1;22705 -1;22951 -1;23239 -1;23327 -1;25773 -1;2591\
    7 -1;26594 -1;26836 -1;30455 -1;30484 -1;30938 -1;30974 -1;27440 -1;28310 -1;27607 -1;2843\
    0 -1;31348 -1;31375 -1;31697 -1;31730 -1;32641 -1;32707 -1;32773 -1;32851 -1;32899 -1;3295\
    7 -1;33015 -1;33084 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06201 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1244363) 67108864, degreeTerms% "06201 1;06203 \
    -1;21784 -1;22144 -1;24211 -1;24322 -1;25773 -2;25917 -2;26594 -2;26836 -2;30455 -1;30484 -1;3\
    0938 -1;30974 -1;32081 -1;32127 -1;32551 -1;32586 -1;32641 -2;32707 -2;32773 -2;32851 -2;3289\
    9 -1;32957 -1;33015 -1;33084 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06203 R004.1383;21784 R004.1441;22144 R004.1392;24211 R004.1420;24322 R004.1393;25773 R004.143\
    5;25917 R004.1394;26594 R004.1421;26836 R004.1395;25773 R004.1442;25917 R004.1396;26594 R004.1\
    422;26836 R004.1397;30455 R004.1436;30484 R004.1398;30938 R004.1423;30974 R004.1399;32081 R004\
    .1452;32127 R004.1408;32551 R004.1428;32586 R004.1409;32641 R004.1439;32707 R004.1410;32773 R0\
    04.1429;32851 R004.1411;32641 R004.1444;32707 R004.1412;32773 R004.1430;32851 R004.1413;32899 \
    R004.1440;32957 R004.1414;33015 R004.1431;33084 R004.1415"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06201 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-8199) 4194304, degreeTerms% "06201 1;06202 \
    -1;24174 -1;25153 -1;24598 -1;25235 -1;27440 -2;28310 -2;27607 -2;28430 -2;31348 -1;31375 \
    -1;31697 -1;31730 -1;32081 -1;32127 -1;32551 -1;32586 -1;32641 -2;32707 -2;32773 -2;32851 \
    -2;32899 -1;32957 -1;33015 -1;33084 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06202 R004.1383;24174 R004.1445;25153 R004.1447;24598 R004.1424;25235 R004.1401;27440 R004.145\
    6;28310 R004.1448;27607 R004.1425;28430 R004.1403;27440 R004.1458;28310 R004.1449;27607 R004.1\
    426;28430 R004.1405;31348 R004.1438;31375 R004.1406;31697 R004.1427;31730 R004.1407;32081 R004\
    .1452;32127 R004.1408;32551 R004.1428;32586 R004.1409;32641 R004.1439;32707 R004.1410;32773 R0\
    04.1429;32851 R004.1411;32641 R004.1444;32707 R004.1412;32773 R004.1430;32851 R004.1413;32899 \
    R004.1440;32957 R004.1414;33015 R004.1431;33084 R004.1415"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02623 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (429091) 67108864, degreeTerms% "02623 1;0262\
    5 -1;06213 -1;07826 -1;09617 -1;10625 -1;10280 -1;11201 -1;13464 -1;13970 -1;12547 -1;1296\
    3 -1;12877 -1;13724 -1;14679 -1;14860 -1;14827 -1;15071 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02625 P000.0000;06213 P000.0001;09617 P000.0002;07826 P000.0003;10625 P000.0004;12547 P000.000\
    5;12877 P000.0006;12963 P000.0007;13724 P000.0008;10280 P000.0009;13464 P000.0010;11201 P000.0\
    011;13970 P000.0012;14679 P000.0033;14827 P000.0014;14860 P000.0031;15071 P000.0016"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02623 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-2287273) 67108864, degreeTerms% "02623 1;02632 \
    -1;05648 -1;07826 -1;07650 -1;10625 -1;10034 -1;11201 -1;13106 -1;13970 -1;09709 -1;12963 -1;1\
    0532 -1;13724 -1;13567 -1;14860 -1;13934 -1;15071 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02632 P000.0000;05648 P000.0029;07650 P000.0026;09709 P000.0030;10532 P000.0028;07826 P000.000\
    3;10625 P000.0004;12963 P000.0007;13724 P000.0008;10034 P000.0019;13106 P000.0020;13567 P000.0\
    023;13934 P000.0024;11201 P000.0011;13970 P000.0012;14860 P000.0031;15071 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02623 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-2559) 65536, degreeTerms% "02623 1;02637 -1;055\
    42 -1;09617 -1;07650 -1;10625 -1;09906 -1;13464 -1;13106 -1;13970 -1;07783 -1;12877 -1;10532 -\
    1;13724 -1;11171 -1;14827 -1;13934 -1;15071 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02637 P000.0000;05542 P000.0025;07650 P000.0026;07783 P000.0027;10532 P000.0028;09617 P000.000\
    2;10625 P000.0004;12877 P000.0006;13724 P000.0008;09906 P000.0018;13106 P000.0020;11171 P000.0\
    022;13934 P000.0024;13464 P000.0010;13970 P000.0012;14827 P000.0014;15071 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02623 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-164213) 8388608, degreeTerms% "02623 1;02624 -\
    1;08315 -1;10280 -1;10034 -1;11201 -1;09906 -1;13464 -1;13106 -1;13970 -1;10400 -1;14679 -1;13\
    567 -1;14860 -1;11171 -1;14827 -1;13934 -1;15071 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02624 P000.0000;08315 P000.0017;09906 P000.0018;10034 P000.0019;13106 P000.0020;10400 P000.002\
    1;11171 P000.0022;13567 P000.0023;13934 P000.0024;10280 P000.0009;13464 P000.0010;11201 P000.0\
    011;13970 P000.0012;14679 P000.0033;14827 P000.0014;14860 P000.0031;15071 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02623 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1888193) 67108864, degreeTerms% "02623 1;0\
    2628 -1;06384 -1;12547 -1;09709 -1;12963 -1;07783 -1;12877 -1;10532 -1;13724 -1;10400 -1;1\
    4679 -1;13567 -1;14860 -1;11171 -1;14827 -1;13934 -1;15071 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02628 P000.0000;06384 P000.0032;07783 P000.0027;09709 P000.0030;10532 P000.0028;12547 P000.000\
    5;12877 P000.0006;12963 P000.0007;13724 P000.0008;10400 P000.0021;11171 P000.0022;13567 P000.0\
    023;13934 P000.0024;14679 P000.0033;14827 P000.0014;14860 P000.0031;15071 P000.0016"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06207 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-927453) 67108864, degreeTerms% "06207 1;06\
    213 -1;16550 -1;17321 -1;18633 -1;19605 -1;18709 -1;19726 -1;22955 -1;23328 -1;22190 -1;24\
    325 -1;25865 -1;26839 -1;26292 -1;27063 -1;30530 -1;31029 -1;25164 -1;25372 -1;28322 -1;29\
    014 -1;28543 -1;29214 -1;31418 -1;31781 -1;32165 -1;32653 -1;33127 -1;33277 -1;33343 -1;33\
    490 -1;33634 -1;33803 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06213 R004.1464;16550 R004.1465;17321 R004.1466;18633 R004.1467;19605 R004.1468;18709 R004.146\
    9;19726 R004.1470;22955 R004.1471;23328 R004.1472;22190 R004.1473;24325 R004.1474;25865 R004.1\
    475;26839 R004.1476;26292 R004.1477;27063 R004.1478;30530 R004.1479;31029 R004.1480;25164 R004\
    .1481;25372 R004.1482;28322 R004.1483;29014 R004.1484;28543 R004.1485;29214 R004.1486;31418 R0\
    04.1487;31781 R004.1488;32165 R004.1489;32653 R004.1490;33127 R004.1491;33277 R004.1492;33343 \
    R004.1493;33490 R004.1494;33634 R004.1495;33803 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06207 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1472323) 33554432, degreeTerms% "06207 1;0\
    6212 -1;16959 -1;17321 -1;19435 -1;19605 -1;19505 -1;19726 -1;23241 -1;23328 -1;24212 -1;2\
    4325 -1;26597 -1;26839 -1;26983 -1;27063 -1;30975 -1;31029 -1;24916 -1;25372 -1;27847 -1;2\
    9014 -1;29082 -1;29214 -1;31731 -1;31781 -1;32587 -1;32653 -1;33199 -1;33277 -1;33412 -1;3\
    3490 -1;33712 -1;33803 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06212 R004.1464;16959 R004.1497;17321 R004.1466;19435 R004.1498;19605 R004.1468;19505 R004.149\
    9;19726 R004.1470;23241 R004.1500;23328 R004.1472;24212 R004.1501;24325 R004.1474;26597 R004.1\
    502;26839 R004.1476;26983 R004.1503;27063 R004.1478;30975 R004.1504;31029 R004.1480;24916 R004\
    .1505;25372 R004.1482;27847 R004.1506;29014 R004.1484;29082 R004.1507;29214 R004.1486;31731 R0\
    04.1508;31781 R004.1488;32587 R004.1509;32653 R004.1490;33199 R004.1510;33277 R004.1492;33412 \
    R004.1511;33490 R004.1494;33712 R004.1512;33803 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06207 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (1694405) 33554432, degreeTerms% "06207 1;06\
    211 -1;18019 -1;18633 -1;19435 -1;19605 -1;22709 -1;22955 -1;23241 -1;23328 -1;24756 -1;25\
    865 -1;26597 -1;26839 -1;30485 -1;30530 -1;30975 -1;31029 -1;27474 -1;28322 -1;27847 -1;29\
    014 -1;31376 -1;31418 -1;31731 -1;31781 -1;33085 -1;33127 -1;33199 -1;33277 -1;33556 -1;33\
    634 -1;33712 -1;33803 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06211 R004.1464;18019 R004.1513;18633 R004.1467;19435 R004.1498;19605 R004.1468;22709 R004.151\
    4;22955 R004.1471;23241 R004.1500;23328 R004.1472;24756 R004.1515;25865 R004.1475;26597 R004.1\
    502;26839 R004.1476;30485 R004.1516;30530 R004.1479;30975 R004.1504;31029 R004.1480;27474 R004\
    .1517;28322 R004.1483;27847 R004.1506;29014 R004.1484;31376 R004.1518;31418 R004.1487;31731 R0\
    04.1508;31781 R004.1488;33085 R004.1519;33127 R004.1491;33199 R004.1510;33277 R004.1492;33556 \
    R004.1520;33634 R004.1495;33712 R004.1512;33803 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06207 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-2860781) 33554432, degreeTerms% "06207 1;0\
    6210 -1;18431 -1;18709 -1;19505 -1;19726 -1;22709 -1;22955 -1;23241 -1;23328 -1;26070 -1;2\
    6292 -1;26983 -1;27063 -1;30485 -1;30530 -1;30975 -1;31029 -1;28433 -1;28543 -1;29082 -1;2\
    9214 -1;31376 -1;31418 -1;31731 -1;31781 -1;33305 -1;33343 -1;33412 -1;33490 -1;33556 -1;3\
    3634 -1;33712 -1;33803 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06210 R004.1464;18431 R004.1521;18709 R004.1469;19505 R004.1499;19726 R004.1470;22709 R004.151\
    4;22955 R004.1471;23241 R004.1500;23328 R004.1472;26070 R004.1522;26292 R004.1477;26983 R004.1\
    503;27063 R004.1478;30485 R004.1516;30530 R004.1479;30975 R004.1504;31029 R004.1480;28433 R004\
    .1523;28543 R004.1485;29082 R004.1507;29214 R004.1486;31376 R004.1518;31418 R004.1487;31731 R0\
    04.1508;31781 R004.1488;33305 R004.1524;33343 R004.1493;33412 R004.1511;33490 R004.1494;33556 \
    R004.1520;33634 R004.1495;33712 R004.1512;33803 R004.1496"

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

end EN.Certificate.ReplayDegreeRows.Rows07040
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07056


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06207 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-682475) 33554432, degreeTerms% "06207 1;06209 -\
    1;21806 -1;22190 -1;24212 -1;24325 -1;24756 -1;25865 -1;26597 -1;26839 -1;26070 -1;26292 -1;26\
    983 -1;27063 -1;30485 -1;30530 -1;30975 -1;31029 -1;32128 -1;32165 -1;32587 -1;32653 -1;33085 \
    -1;33127 -1;33199 -1;33277 -1;33305 -1;33343 -1;33412 -1;33490 -1;33556 -1;33634 -1;33712 -1;3\
    3803 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06209 R004.1464;21806 R004.1525;22190 R004.1473;24212 R004.1501;24325 R004.1474;24756 R004.151\
    5;25865 R004.1475;26597 R004.1502;26839 R004.1476;26070 R004.1522;26292 R004.1477;26983 R004.1\
    503;27063 R004.1478;30485 R004.1516;30530 R004.1479;30975 R004.1504;31029 R004.1480;32128 R004\
    .1526;32165 R004.1489;32587 R004.1509;32653 R004.1490;33085 R004.1519;33127 R004.1491;33199 R0\
    04.1510;33277 R004.1492;33305 R004.1524;33343 R004.1493;33412 R004.1511;33490 R004.1494;33556 \
    R004.1520;33634 R004.1495;33712 R004.1512;33803 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06207 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-6100647) 67108864, degreeTerms% "06207 1;06\
    208 -1;24701 -1;25164 -1;24916 -1;25372 -1;27474 -1;28322 -1;27847 -1;29014 -1;28433 -1;28\
    543 -1;29082 -1;29214 -1;31376 -1;31418 -1;31731 -1;31781 -1;32128 -1;32165 -1;32587 -1;32\
    653 -1;33085 -1;33127 -1;33199 -1;33277 -1;33305 -1;33343 -1;33412 -1;33490 -1;33556 -1;33\
    634 -1;33712 -1;33803 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06208 R004.1464;24701 R004.1527;25164 R004.1481;24916 R004.1505;25372 R004.1482;27474 R004.151\
    7;28322 R004.1483;27847 R004.1506;29014 R004.1484;28433 R004.1523;28543 R004.1485;29082 R004.1\
    507;29214 R004.1486;31376 R004.1518;31418 R004.1487;31731 R004.1508;31781 R004.1488;32128 R004\
    .1526;32165 R004.1489;32587 R004.1509;32653 R004.1490;33085 R004.1519;33127 R004.1491;33199 R0\
    04.1510;33277 R004.1492;33305 R004.1524;33343 R004.1493;33412 R004.1511;33490 R004.1494;33556 \
    R004.1520;33634 R004.1495;33712 R004.1512;33803 R004.1496"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02699 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-623013) 33554432, degreeTerms% "02699 1;02701 -\
    1;06220 -1;07833 -1;09643 -1;10653 -1;10287 -1;11214 -1;13478 -1;13983 -1;12527 -1;12976 -1;12\
    911 -1;13764 -1;14665 -1;14866 -1;14845 -1;15097 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02701 P000.0000;06220 P000.0001;09643 P000.0002;07833 P000.0003;10653 P000.0004;12527 P000.004\
    3;12911 P000.0006;12976 P000.0007;13764 P000.0008;10287 P000.0034;13478 P000.0010;11214 P000.0\
    011;13983 P000.0012;14665 P000.0013;14845 P000.0014;14866 P000.0015;15097 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02699 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-394139) 33554432, degreeTerms% "02699 1;02708 -\
    1;05662 -1;07833 -1;07674 -1;10653 -1;10041 -1;11214 -1;13116 -1;13983 -1;09722 -1;12976 -1;10\
    574 -1;13764 -1;13574 -1;14866 -1;13947 -1;15097 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02708 P000.0000;05662 P000.0029;07674 P000.0026;09722 P000.0030;10574 P000.0028;07833 P000.000\
    3;10653 P000.0004;12976 P000.0007;13764 P000.0008;10041 P000.0019;13116 P000.0020;13574 P000.0\
    023;13947 P000.0024;11214 P000.0011;13983 P000.0012;14866 P000.0015;15097 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02699 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (2143463) 67108864, degreeTerms% "02699 1;02713 -\
    1;05577 -1;09643 -1;07674 -1;10653 -1;09941 -1;13478 -1;13116 -1;13983 -1;07803 -1;12911 -1;10\
    574 -1;13764 -1;11184 -1;14845 -1;13947 -1;15097 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02713 P000.0000;05577 P000.0025;07674 P000.0026;07803 P000.0027;10574 P000.0028;09643 P000.000\
    2;10653 P000.0004;12911 P000.0006;13764 P000.0008;09941 P000.0018;13116 P000.0020;11184 P000.0\
    022;13947 P000.0024;13478 P000.0010;13983 P000.0012;14845 P000.0014;15097 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02699 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1968795) 67108864, degreeTerms% "02699 1;02700 \
    -1;08327 -1;10287 -1;10041 -1;11214 -1;09941 -1;13478 -1;13116 -1;13983 -1;10349 -1;14665 -1;1\
    3574 -1;14866 -1;11184 -1;14845 -1;13947 -1;15097 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02700 P000.0000;08327 P000.0017;09941 P000.0018;10041 P000.0019;13116 P000.0020;10349 P000.004\
    0;11184 P000.0022;13574 P000.0023;13947 P000.0024;10287 P000.0034;13478 P000.0010;11214 P000.0\
    011;13983 P000.0012;14665 P000.0013;14845 P000.0014;14866 P000.0015;15097 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02699 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (1672009) 67108864, degreeTerms% "02699 1;02704 -\
    1;06286 -1;12527 -1;09722 -1;12976 -1;07803 -1;12911 -1;10574 -1;13764 -1;10349 -1;14665 -1;13\
    574 -1;14866 -1;11184 -1;14845 -1;13947 -1;15097 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02704 P000.0000;06286 P000.0032;07803 P000.0027;09722 P000.0030;10574 P000.0028;12527 P000.004\
    3;12911 P000.0006;12976 P000.0007;13764 P000.0008;10349 P000.0040;11184 P000.0022;13574 P000.0\
    023;13947 P000.0024;14665 P000.0013;14845 P000.0014;14866 P000.0015;15097 P000.0016"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06214 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (32557) 4194304, degreeTerms% "06214 1;06220 \
    -1;16551 -1;17322 -1;18634 -1;19607 -1;18710 -1;19728 -1;22957 -1;23330 -1;22182 -1;24326 \
    -1;25866 -1;26841 -1;26284 -1;27064 -1;30531 -1;31030 -1;25165 -1;25374 -1;28324 -1;29016 \
    -1;28545 -1;29216 -1;31419 -1;31782 -1;32166 -1;32654 -1;33128 -1;33278 -1;33344 -1;33491 \
    -1;33635 -1;33804 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06220 R004.1464;16551 R004.1465;17322 R004.1466;18634 R004.1467;19607 R004.1468;18710 R004.152\
    8;19728 R004.1470;22957 R004.1471;23330 R004.1472;22182 R004.1473;24326 R004.1474;25866 R004.1\
    475;26841 R004.1476;26284 R004.1529;27064 R004.1478;30531 R004.1479;31030 R004.1480;25165 R004\
    .1481;25374 R004.1482;28324 R004.1483;29016 R004.1484;28545 R004.1485;29216 R004.1486;31419 R0\
    04.1487;31782 R004.1488;32166 R004.1489;32654 R004.1490;33128 R004.1491;33278 R004.1492;33344 \
    R004.1493;33491 R004.1494;33635 R004.1495;33804 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06214 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (986715) 33554432, degreeTerms% "06214 1;0621\
    9 -1;16960 -1;17322 -1;19436 -1;19607 -1;19506 -1;19728 -1;23242 -1;23330 -1;24213 -1;2432\
    6 -1;26598 -1;26841 -1;26984 -1;27064 -1;30976 -1;31030 -1;24918 -1;25374 -1;27849 -1;2901\
    6 -1;29084 -1;29216 -1;31732 -1;31782 -1;32588 -1;32654 -1;33200 -1;33278 -1;33413 -1;3349\
    1 -1;33713 -1;33804 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06219 R004.1464;16960 R004.1497;17322 R004.1466;19436 R004.1498;19607 R004.1468;19506 R004.149\
    9;19728 R004.1470;23242 R004.1500;23330 R004.1472;24213 R004.1501;24326 R004.1474;26598 R004.1\
    502;26841 R004.1476;26984 R004.1530;27064 R004.1478;30976 R004.1504;31030 R004.1480;24918 R004\
    .1505;25374 R004.1482;27849 R004.1506;29016 R004.1484;29084 R004.1507;29216 R004.1486;31732 R0\
    04.1531;31782 R004.1488;32588 R004.1509;32654 R004.1490;33200 R004.1510;33278 R004.1492;33413 \
    R004.1511;33491 R004.1494;33713 R004.1512;33804 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06214 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-2402393) 33554432, degreeTerms% "06214 1;06\
    218 -1;18023 -1;18634 -1;19436 -1;19607 -1;22710 -1;22957 -1;23242 -1;23330 -1;24760 -1;25\
    866 -1;26598 -1;26841 -1;30486 -1;30531 -1;30976 -1;31030 -1;27481 -1;28324 -1;27849 -1;29\
    016 -1;31377 -1;31419 -1;31732 -1;31782 -1;33086 -1;33128 -1;33200 -1;33278 -1;33557 -1;33\
    635 -1;33713 -1;33804 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06218 R004.1464;18023 R004.1513;18634 R004.1467;19436 R004.1498;19607 R004.1468;22710 R004.151\
    4;22957 R004.1471;23242 R004.1500;23330 R004.1472;24760 R004.1515;25866 R004.1475;26598 R004.1\
    502;26841 R004.1476;30486 R004.1516;30531 R004.1479;30976 R004.1504;31030 R004.1480;27481 R004\
    .1517;28324 R004.1483;27849 R004.1506;29016 R004.1484;31377 R004.1532;31419 R004.1487;31732 R0\
    04.1531;31782 R004.1488;33086 R004.1519;33128 R004.1491;33200 R004.1510;33278 R004.1492;33557 \
    R004.1520;33635 R004.1495;33713 R004.1512;33804 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06214 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-3739659) 67108864, degreeTerms% "06214 1;0\
    6217 -1;18432 -1;18710 -1;19506 -1;19728 -1;22710 -1;22957 -1;23242 -1;23330 -1;26062 -1;2\
    6284 -1;26984 -1;27064 -1;30486 -1;30531 -1;30976 -1;31030 -1;28435 -1;28545 -1;29084 -1;2\
    9216 -1;31377 -1;31419 -1;31732 -1;31782 -1;33306 -1;33344 -1;33413 -1;33491 -1;33557 -1;3\
    3635 -1;33713 -1;33804 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06217 R004.1464;18432 R004.1521;18710 R004.1528;19506 R004.1499;19728 R004.1470;22710 R004.151\
    4;22957 R004.1471;23242 R004.1500;23330 R004.1472;26062 R004.1522;26284 R004.1529;26984 R004.1\
    530;27064 R004.1478;30486 R004.1516;30531 R004.1479;30976 R004.1504;31030 R004.1480;28435 R004\
    .1523;28545 R004.1485;29084 R004.1507;29216 R004.1486;31377 R004.1532;31419 R004.1487;31732 R0\
    04.1531;31782 R004.1488;33306 R004.1524;33344 R004.1493;33413 R004.1511;33491 R004.1494;33557 \
    R004.1520;33635 R004.1495;33713 R004.1512;33804 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06214 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-3946153) 33554432, degreeTerms% "06214 1;0\
    6216 -1;21802 -1;22182 -1;24213 -1;24326 -1;24760 -1;25866 -1;26598 -1;26841 -1;26062 -1;2\
    6284 -1;26984 -1;27064 -1;30486 -1;30531 -1;30976 -1;31030 -1;32129 -1;32166 -1;32588 -1;3\
    2654 -1;33086 -1;33128 -1;33200 -1;33278 -1;33306 -1;33344 -1;33413 -1;33491 -1;33557 -1;3\
    3635 -1;33713 -1;33804 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06216 R004.1464;21802 R004.1525;22182 R004.1473;24213 R004.1501;24326 R004.1474;24760 R004.151\
    5;25866 R004.1475;26598 R004.1502;26841 R004.1476;26062 R004.1522;26284 R004.1529;26984 R004.1\
    530;27064 R004.1478;30486 R004.1516;30531 R004.1479;30976 R004.1504;31030 R004.1480;32129 R004\
    .1526;32166 R004.1489;32588 R004.1509;32654 R004.1490;33086 R004.1519;33128 R004.1491;33200 R0\
    04.1510;33278 R004.1492;33306 R004.1524;33344 R004.1493;33413 R004.1511;33491 R004.1494;33557 \
    R004.1520;33635 R004.1495;33713 R004.1512;33804 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06214 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1132701) 8388608, degreeTerms% "06214 1;06\
    215 -1;24702 -1;25165 -1;24918 -1;25374 -1;27481 -1;28324 -1;27849 -1;29016 -1;28435 -1;28\
    545 -1;29084 -1;29216 -1;31377 -1;31419 -1;31732 -1;31782 -1;32129 -1;32166 -1;32588 -1;32\
    654 -1;33086 -1;33128 -1;33200 -1;33278 -1;33306 -1;33344 -1;33413 -1;33491 -1;33557 -1;33\
    635 -1;33713 -1;33804 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06215 R004.1464;24702 R004.1527;25165 R004.1481;24918 R004.1505;25374 R004.1482;27481 R004.151\
    7;28324 R004.1483;27849 R004.1506;29016 R004.1484;28435 R004.1523;28545 R004.1485;29084 R004.1\
    507;29216 R004.1486;31377 R004.1532;31419 R004.1487;31732 R004.1531;31782 R004.1488;32129 R004\
    .1526;32166 R004.1489;32588 R004.1509;32654 R004.1490;33086 R004.1519;33128 R004.1491;33200 R0\
    04.1510;33278 R004.1492;33306 R004.1524;33344 R004.1493;33413 R004.1511;33491 R004.1494;33557 \
    R004.1520;33635 R004.1495;33713 R004.1512;33804 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06221 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (124771) 8388608, degreeTerms% "06221 1;0622\
    7 -1;16552 -1;17323 -1;18636 -1;19608 -1;18711 -1;19729 -1;22958 -1;23331 -1;22192 -1;2432\
    7 -1;25868 -1;26842 -1;26293 -1;27065 -1;30532 -1;31031 -1;25156 -1;25373 -1;28323 -1;2901\
    5 -1;28544 -1;29215 -1;31420 -1;31783 -1;32167 -1;32655 -1;33129 -1;33279 -1;33345 -1;3349\
    2 -1;33636 -1;33805 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06227 R004.1464;16552 R004.1465;17323 R004.1466;18636 R004.1467;19608 R004.1468;18711 R004.146\
    9;19729 R004.1470;22958 R004.1471;23331 R004.1472;22192 R004.1473;24327 R004.1474;25868 R004.1\
    475;26842 R004.1476;26293 R004.1477;27065 R004.1478;30532 R004.1479;31031 R004.1480;25156 R004\
    .1481;25373 R004.1482;28323 R004.1483;29015 R004.1484;28544 R004.1485;29215 R004.1486;31420 R0\
    04.1487;31783 R004.1488;32167 R004.1489;32655 R004.1490;33129 R004.1491;33279 R004.1492;33345 \
    R004.1493;33492 R004.1494;33636 R004.1495;33805 R004.1496"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06221 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-6530337) 67108864, degreeTerms% "06221 1;0\
    6226 -1;16961 -1;17323 -1;19437 -1;19608 -1;19507 -1;19729 -1;23243 -1;23331 -1;24214 -1;2\
    4327 -1;26599 -1;26842 -1;26985 -1;27065 -1;30977 -1;31031 -1;24917 -1;25373 -1;27848 -1;2\
    9015 -1;29083 -1;29215 -1;31732 -1;31783 -1;32589 -1;32655 -1;33201 -1;33279 -1;33414 -1;3\
    3492 -1;33714 -1;33805 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06226 R004.1464;16961 R004.1497;17323 R004.1466;19437 R004.1498;19608 R004.1468;19507 R004.149\
    9;19729 R004.1470;23243 R004.1500;23331 R004.1472;24214 R004.1501;24327 R004.1474;26599 R004.1\
    502;26842 R004.1476;26985 R004.1503;27065 R004.1478;30977 R004.1504;31031 R004.1480;24917 R004\
    .1505;25373 R004.1482;27848 R004.1506;29015 R004.1484;29083 R004.1507;29215 R004.1486;31732 R0\
    04.1508;31783 R004.1488;32589 R004.1509;32655 R004.1490;33201 R004.1510;33279 R004.1492;33414 \
    R004.1511;33492 R004.1494;33714 R004.1512;33805 R004.1496"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06221 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-414757) 8388608, degreeTerms% "06221 1;06225 -\
    1;18024 -1;18636 -1;19437 -1;19608 -1;22711 -1;22958 -1;23243 -1;23331 -1;24763 -1;25868 -1;26\
    599 -1;26842 -1;30487 -1;30532 -1;30977 -1;31031 -1;27479 -1;28323 -1;27848 -1;29015 -1;31377 \
    -1;31420 -1;31732 -1;31783 -1;33087 -1;33129 -1;33201 -1;33279 -1;33558 -1;33636 -1;33714 -1;3\
    3805 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06225 R004.1464;18024 R004.1513;18636 R004.1467;19437 R004.1498;19608 R004.1468;22711 R004.151\
    4;22958 R004.1471;23243 R004.1500;23331 R004.1472;24763 R004.1515;25868 R004.1475;26599 R004.1\
    502;26842 R004.1476;30487 R004.1516;30532 R004.1479;30977 R004.1504;31031 R004.1480;27479 R004\
    .1517;28323 R004.1483;27848 R004.1506;29015 R004.1484;31377 R004.1518;31420 R004.1487;31732 R0\
    04.1508;31783 R004.1488;33087 R004.1519;33129 R004.1491;33201 R004.1510;33279 R004.1492;33558 \
    R004.1520;33636 R004.1495;33714 R004.1512;33805 R004.1496"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07056
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07072


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06221 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-2844805) 67108864, degreeTerms% "06221 1;06\
    224 -1;18433 -1;18711 -1;19507 -1;19729 -1;22711 -1;22958 -1;23243 -1;23331 -1;26071 -1;26\
    293 -1;26985 -1;27065 -1;30487 -1;30532 -1;30977 -1;31031 -1;28434 -1;28544 -1;29083 -1;29\
    215 -1;31377 -1;31420 -1;31732 -1;31783 -1;33307 -1;33345 -1;33414 -1;33492 -1;33558 -1;33\
    636 -1;33714 -1;33805 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06224 R004.1464;18433 R004.1521;18711 R004.1469;19507 R004.1499;19729 R004.1470;22711 R004.151\
    4;22958 R004.1471;23243 R004.1500;23331 R004.1472;26071 R004.1522;26293 R004.1477;26985 R004.1\
    503;27065 R004.1478;30487 R004.1516;30532 R004.1479;30977 R004.1504;31031 R004.1480;28434 R004\
    .1523;28544 R004.1485;29083 R004.1507;29215 R004.1486;31377 R004.1518;31420 R004.1487;31732 R0\
    04.1508;31783 R004.1488;33307 R004.1524;33345 R004.1493;33414 R004.1511;33492 R004.1494;33558 \
    R004.1520;33636 R004.1495;33714 R004.1512;33805 R004.1496"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06221 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2444071) 33554432, degreeTerms% "06221 1;06\
    223 -1;21807 -1;22192 -1;24214 -1;24327 -1;24763 -1;25868 -1;26599 -1;26842 -1;26071 -1;26\
    293 -1;26985 -1;27065 -1;30487 -1;30532 -1;30977 -1;31031 -1;32130 -1;32167 -1;32589 -1;32\
    655 -1;33087 -1;33129 -1;33201 -1;33279 -1;33307 -1;33345 -1;33414 -1;33492 -1;33558 -1;33\
    636 -1;33714 -1;33805 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06223 R004.1464;21807 R004.1525;22192 R004.1473;24214 R004.1501;24327 R004.1474;24763 R004.151\
    5;25868 R004.1475;26599 R004.1502;26842 R004.1476;26071 R004.1522;26293 R004.1477;26985 R004.1\
    503;27065 R004.1478;30487 R004.1516;30532 R004.1479;30977 R004.1504;31031 R004.1480;32130 R004\
    .1526;32167 R004.1489;32589 R004.1509;32655 R004.1490;33087 R004.1519;33129 R004.1491;33201 R0\
    04.1510;33279 R004.1492;33307 R004.1524;33345 R004.1493;33414 R004.1511;33492 R004.1494;33558 \
    R004.1520;33636 R004.1495;33714 R004.1512;33805 R004.1496"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06221 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-5593307) 33554432, degreeTerms% "06221 1;06\
    222 -1;24697 -1;25156 -1;24917 -1;25373 -1;27479 -1;28323 -1;27848 -1;29015 -1;28434 -1;28\
    544 -1;29083 -1;29215 -1;31377 -1;31420 -1;31732 -1;31783 -1;32130 -1;32167 -1;32589 -1;32\
    655 -1;33087 -1;33129 -1;33201 -1;33279 -1;33307 -1;33345 -1;33414 -1;33492 -1;33558 -1;33\
    636 -1;33714 -1;33805 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06222 R004.1464;24697 R004.1527;25156 R004.1481;24917 R004.1505;25373 R004.1482;27479 R004.151\
    7;28323 R004.1483;27848 R004.1506;29015 R004.1484;28434 R004.1523;28544 R004.1485;29083 R004.1\
    507;29215 R004.1486;31377 R004.1518;31420 R004.1487;31732 R004.1508;31783 R004.1488;32130 R004\
    .1526;32167 R004.1489;32589 R004.1509;32655 R004.1490;33087 R004.1519;33129 R004.1491;33201 R0\
    04.1510;33279 R004.1492;33307 R004.1524;33345 R004.1493;33414 R004.1511;33492 R004.1494;33558 \
    R004.1520;33636 R004.1495;33714 R004.1512;33805 R004.1496"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02568 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-358525) 16777216, degreeTerms% "02568 1;02570 -\
    1;06234 -1;07734 -1;09622 -1;10443 -1;10299 -1;11140 -1;13483 -1;13858 -1;12524 -1;12852 -1;12\
    839 -1;13637 -1;14660 -1;14763 -1;14735 -1;15052 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02570 P000.0000;06234 P000.0001;09622 P003.1154;07734 P000.0003;10443 P000.0004;12524 P000.000\
    5;12839 P000.0006;12852 P000.0007;13637 P000.0008;10299 P000.0009;13483 P000.0045;11140 P000.0\
    011;13858 P000.0012;14660 P003.1155;14735 P000.0014;14763 P000.0015;15052 P000.0016"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02568 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-2015) 33554432, degreeTerms% "02568 1;02577 -1;\
    05522 -1;07734 -1;07633 -1;10443 -1;09894 -1;11140 -1;13042 -1;13858 -1;09641 -1;12852 -1;1042\
    7 -1;13637 -1;13473 -1;14763 -1;13847 -1;15052 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02577 P000.0000;05522 P000.0029;07633 P000.0026;09641 P000.0030;10427 P000.0028;07734 P000.000\
    3;10443 P000.0004;12852 P000.0007;13637 P000.0008;09894 P000.0019;13042 P000.0020;13473 P000.0\
    023;13847 P000.0024;11140 P000.0011;13858 P000.0012;14763 P000.0015;15052 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02568 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-988455) 67108864, degreeTerms% "02568 1;02582 -\
    1;05500 -1;09622 -1;07633 -1;10443 -1;09864 -1;13483 -1;13042 -1;13858 -1;07725 -1;12839 -1;10\
    427 -1;13637 -1;11129 -1;14735 -1;13847 -1;15052 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02582 P000.0000;05500 P000.0025;07633 P000.0026;07725 P000.0027;10427 P000.0028;09622 P003.115\
    4;10443 P000.0004;12839 P000.0006;13637 P000.0008;09864 P000.0018;13042 P000.0020;11129 P000.0\
    022;13847 P000.0024;13483 P000.0045;13858 P000.0012;14735 P000.0014;15052 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02568 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-84591) 8388608, degreeTerms% "02568 1;02569 -1;\
    08303 -1;10299 -1;09894 -1;11140 -1;09864 -1;13483 -1;13042 -1;13858 -1;10381 -1;14660 -1;1347\
    3 -1;14763 -1;11129 -1;14735 -1;13847 -1;15052 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02569 P000.0000;08303 P000.0017;09864 P000.0018;09894 P000.0019;13042 P000.0020;10381 P000.002\
    1;11129 P000.0022;13473 P000.0023;13847 P000.0024;10299 P000.0009;13483 P000.0045;11140 P000.0\
    011;13858 P000.0012;14660 P003.1155;14735 P000.0014;14763 P000.0015;15052 P000.0016"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02568 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1782059) 67108864, degreeTerms% "02568 1;02573 \
    -1;06349 -1;12524 -1;09641 -1;12852 -1;07725 -1;12839 -1;10427 -1;13637 -1;10381 -1;14660 -1;1\
    3473 -1;14763 -1;11129 -1;14735 -1;13847 -1;15052 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02573 P000.0000;06349 P000.0032;07725 P000.0027;09641 P000.0030;10427 P000.0028;12524 P000.000\
    5;12839 P000.0006;12852 P000.0007;13637 P000.0008;10381 P000.0021;11129 P000.0022;13473 P000.0\
    023;13847 P000.0024;14660 P003.1155;14735 P000.0014;14763 P000.0015;15052 P000.0016"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06228 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-499709) 16777216, degreeTerms% "06228 1;06234 -\
    1;16553 -1;17324 -1;18637 -1;19609 -1;18713 -1;19731 -1;22959 -1;23332 -1;22195 -1;24328 -1;25\
    869 -1;26843 -1;26296 -1;27068 -1;30536 -1;31036 -1;25166 -1;25366 -1;28325 -1;29007 -1;28547 \
    -1;29219 -1;31424 -1;31788 -1;32170 -1;32659 -1;33133 -1;33280 -1;33350 -1;33493 -1;33637 -1;3\
    3806 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06234 R004.1464;16553 R004.1465;17324 R004.1466;18637 R004.1467;19609 R004.1468;18713 R004.146\
    9;19731 R004.1470;22959 R004.1471;23332 R004.1472;22195 R004.1473;24328 R004.1474;25869 R004.1\
    475;26843 R004.1476;26296 R004.1477;27068 R004.1478;30536 R004.1479;31036 R004.1480;25166 R004\
    .1481;25366 R004.1533;28325 R004.1483;29007 R004.1534;28547 R004.1485;29219 R004.1486;31424 R0\
    04.1487;31788 R004.1488;32170 R004.1489;32659 R004.1490;33133 R004.1491;33280 R004.1492;33350 \
    R004.1493;33493 R004.1494;33637 R004.1495;33806 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06228 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1171851) 33554432, degreeTerms% "06228 1;06\
    233 -1;16937 -1;17324 -1;19438 -1;19609 -1;19509 -1;19731 -1;23244 -1;23332 -1;24215 -1;24\
    328 -1;26600 -1;26843 -1;26988 -1;27068 -1;30979 -1;31036 -1;24890 -1;25366 -1;27817 -1;29\
    007 -1;29087 -1;29219 -1;31734 -1;31788 -1;32593 -1;32659 -1;33202 -1;33280 -1;33415 -1;33\
    493 -1;33715 -1;33806 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06233 R004.1464;16937 R004.1497;17324 R004.1466;19438 R004.1498;19609 R004.1468;19509 R004.149\
    9;19731 R004.1470;23244 R004.1500;23332 R004.1472;24215 R004.1501;24328 R004.1474;26600 R004.1\
    502;26843 R004.1476;26988 R004.1503;27068 R004.1478;30979 R004.1504;31036 R004.1480;24890 R004\
    .1505;25366 R004.1533;27817 R004.1506;29007 R004.1534;29087 R004.1507;29219 R004.1486;31734 R0\
    04.1508;31788 R004.1488;32593 R004.1509;32659 R004.1490;33202 R004.1510;33280 R004.1492;33415 \
    R004.1511;33493 R004.1494;33715 R004.1512;33806 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06228 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (1013935) 67108864, degreeTerms% "06228 1;06\
    232 -1;18020 -1;18637 -1;19438 -1;19609 -1;22712 -1;22959 -1;23244 -1;23332 -1;24757 -1;25\
    869 -1;26600 -1;26843 -1;30488 -1;30536 -1;30979 -1;31036 -1;27466 -1;28325 -1;27817 -1;29\
    007 -1;31378 -1;31424 -1;31734 -1;31788 -1;33091 -1;33133 -1;33202 -1;33280 -1;33559 -1;33\
    637 -1;33715 -1;33806 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06232 R004.1464;18020 R004.1513;18637 R004.1467;19438 R004.1498;19609 R004.1468;22712 R004.151\
    4;22959 R004.1471;23244 R004.1500;23332 R004.1472;24757 R004.1515;25869 R004.1475;26600 R004.1\
    502;26843 R004.1476;30488 R004.1516;30536 R004.1479;30979 R004.1504;31036 R004.1480;27466 R004\
    .1517;28325 R004.1483;27817 R004.1506;29007 R004.1534;31378 R004.1518;31424 R004.1487;31734 R0\
    04.1508;31788 R004.1488;33091 R004.1519;33133 R004.1491;33202 R004.1510;33280 R004.1492;33559 \
    R004.1520;33637 R004.1495;33715 R004.1512;33806 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06228 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-902145) 67108864, degreeTerms% "06228 1;06\
    231 -1;18437 -1;18713 -1;19509 -1;19731 -1;22712 -1;22959 -1;23244 -1;23332 -1;26076 -1;26\
    296 -1;26988 -1;27068 -1;30488 -1;30536 -1;30979 -1;31036 -1;28437 -1;28547 -1;29087 -1;29\
    219 -1;31378 -1;31424 -1;31734 -1;31788 -1;33312 -1;33350 -1;33415 -1;33493 -1;33559 -1;33\
    637 -1;33715 -1;33806 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06231 R004.1464;18437 R004.1521;18713 R004.1469;19509 R004.1499;19731 R004.1470;22712 R004.151\
    4;22959 R004.1471;23244 R004.1500;23332 R004.1472;26076 R004.1522;26296 R004.1477;26988 R004.1\
    503;27068 R004.1478;30488 R004.1516;30536 R004.1479;30979 R004.1504;31036 R004.1480;28437 R004\
    .1523;28547 R004.1485;29087 R004.1507;29219 R004.1486;31378 R004.1518;31424 R004.1487;31734 R0\
    04.1508;31788 R004.1488;33312 R004.1524;33350 R004.1493;33415 R004.1511;33493 R004.1494;33559 \
    R004.1520;33637 R004.1495;33715 R004.1512;33806 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06228 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (269367) 67108864, degreeTerms% "06228 1;06230 -\
    1;21810 -1;22195 -1;24215 -1;24328 -1;24757 -1;25869 -1;26600 -1;26843 -1;26076 -1;26296 -1;26\
    988 -1;27068 -1;30488 -1;30536 -1;30979 -1;31036 -1;32133 -1;32170 -1;32593 -1;32659 -1;33091 \
    -1;33133 -1;33202 -1;33280 -1;33312 -1;33350 -1;33415 -1;33493 -1;33559 -1;33637 -1;33715 -1;3\
    3806 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06230 R004.1464;21810 R004.1525;22195 R004.1473;24215 R004.1501;24328 R004.1474;24757 R004.151\
    5;25869 R004.1475;26600 R004.1502;26843 R004.1476;26076 R004.1522;26296 R004.1477;26988 R004.1\
    503;27068 R004.1478;30488 R004.1516;30536 R004.1479;30979 R004.1504;31036 R004.1480;32133 R004\
    .1526;32170 R004.1489;32593 R004.1509;32659 R004.1490;33091 R004.1519;33133 R004.1491;33202 R0\
    04.1510;33280 R004.1492;33312 R004.1524;33350 R004.1493;33415 R004.1511;33493 R004.1494;33559 \
    R004.1520;33637 R004.1495;33715 R004.1512;33806 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06228 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-426851) 16777216, degreeTerms% "06228 1;06\
    229 -1;24679 -1;25166 -1;24890 -1;25366 -1;27466 -1;28325 -1;27817 -1;29007 -1;28437 -1;28\
    547 -1;29087 -1;29219 -1;31378 -1;31424 -1;31734 -1;31788 -1;32133 -1;32170 -1;32593 -1;32\
    659 -1;33091 -1;33133 -1;33202 -1;33280 -1;33312 -1;33350 -1;33415 -1;33493 -1;33559 -1;33\
    637 -1;33715 -1;33806 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06229 R004.1464;24679 R004.1527;25166 R004.1481;24890 R004.1505;25366 R004.1533;27466 R004.151\
    7;28325 R004.1483;27817 R004.1506;29007 R004.1534;28437 R004.1523;28547 R004.1485;29087 R004.1\
    507;29219 R004.1486;31378 R004.1518;31424 R004.1487;31734 R004.1508;31788 R004.1488;32133 R004\
    .1526;32170 R004.1489;32593 R004.1509;32659 R004.1490;33091 R004.1519;33133 R004.1491;33202 R0\
    04.1510;33280 R004.1492;33312 R004.1524;33350 R004.1493;33415 R004.1511;33493 R004.1494;33559 \
    R004.1520;33637 R004.1495;33715 R004.1512;33806 R004.1496"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02678 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-3014397) 67108864, degreeTerms% "02678 1;0\
    2680 -1;06241 -1;07766 -1;09664 -1;10590 -1;10292 -1;11100 -1;13490 -1;13912 -1;12562 -1;1\
    2938 -1;12904 -1;13743 -1;14674 -1;14809 -1;14852 -1;15090 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02680 P000.0000;06241 P000.0001;09664 P000.0002;07766 P000.0003;10590 P000.0004;12562 P000.000\
    5;12904 P000.0006;12938 P000.0007;13743 P000.0008;10292 P000.0009;13490 P000.0010;11100 P000.0\
    011;13912 P000.0012;14674 P000.0041;14852 P000.0014;14809 P000.0015;15090 P000.0016"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02678 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (1039353) 67108864, degreeTerms% "02678 1;02687 \
    -1;05599 -1;07766 -1;07668 -1;10590 -1;09845 -1;11100 -1;13080 -1;13912 -1;09695 -1;12938 -1;1\
    0560 -1;13743 -1;13586 -1;14809 -1;13959 -1;15090 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02687 P000.0000;05599 P000.0029;07668 P000.0026;09695 P000.0036;10560 P000.0028;07766 P000.000\
    3;10590 P000.0004;12938 P000.0007;13743 P000.0008;09845 P000.0019;13080 P000.0039;13586 P000.0\
    023;13959 P000.0024;11100 P000.0011;13912 P000.0012;14809 P000.0015;15090 P000.0016"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07072
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07088


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02678 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-165259) 33554432, degreeTerms% "02678 1;02692 -\
    1;05570 -1;09664 -1;07668 -1;10590 -1;09920 -1;13490 -1;13080 -1;13912 -1;07817 -1;12904 -1;10\
    560 -1;13743 -1;11190 -1;14852 -1;13959 -1;15090 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02692 P000.0000;05570 P000.0025;07668 P000.0026;07817 P000.0027;10560 P000.0028;09664 P000.000\
    2;10590 P000.0004;12904 P000.0006;13743 P000.0008;09920 P000.0018;13080 P000.0039;11190 P000.0\
    022;13959 P000.0024;13490 P000.0010;13912 P000.0012;14852 P000.0014;15090 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02678 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (133581) 67108864, degreeTerms% "02678 1;0267\
    9 -1;08264 -1;10292 -1;09845 -1;11100 -1;09920 -1;13490 -1;13080 -1;13912 -1;10394 -1;1467\
    4 -1;13586 -1;14809 -1;11190 -1;14852 -1;13959 -1;15090 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02679 P000.0000;08264 P000.0042;09920 P000.0018;09845 P000.0019;13080 P000.0039;10394 P000.004\
    0;11190 P000.0022;13586 P000.0023;13959 P000.0024;10292 P000.0009;13490 P000.0010;11100 P000.0\
    011;13912 P000.0012;14674 P000.0041;14852 P000.0014;14809 P000.0015;15090 P000.0016"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02678 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (717977) 33554432, degreeTerms% "02678 1;0268\
    3 -1;06391 -1;12562 -1;09695 -1;12938 -1;07817 -1;12904 -1;10560 -1;13743 -1;10394 -1;1467\
    4 -1;13586 -1;14809 -1;11190 -1;14852 -1;13959 -1;15090 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02683 P000.0000;06391 P000.0032;07817 P000.0027;09695 P000.0036;10560 P000.0028;12562 P000.000\
    5;12904 P000.0006;12938 P000.0007;13743 P000.0008;10394 P000.0040;11190 P000.0022;13586 P000.0\
    023;13959 P000.0024;14674 P000.0041;14852 P000.0014;14809 P000.0015;15090 P000.0016"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06235 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-709943) 16777216, degreeTerms% "06235 1;06241 -\
    1;16554 -1;17325 -1;18640 -1;19611 -1;18712 -1;19730 -1;22960 -1;23334 -1;22196 -1;24330 -1;25\
    873 -1;26846 -1;26294 -1;27067 -1;30537 -1;31037 -1;25167 -1;25376 -1;28326 -1;29018 -1;28546 \
    -1;29218 -1;31425 -1;31789 -1;32171 -1;32660 -1;33134 -1;33281 -1;33349 -1;33494 -1;33638 -1;3\
    3807 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06241 R004.1464;16554 R004.1465;17325 R004.1466;18640 R004.1467;19611 R004.1468;18712 R004.146\
    9;19730 R004.1470;22960 R004.1471;23334 R004.1472;22196 R004.1473;24330 R004.1474;25873 R004.1\
    475;26846 R004.1476;26294 R004.1477;27067 R004.1478;30537 R004.1479;31037 R004.1480;25167 R004\
    .1481;25376 R004.1482;28326 R004.1483;29018 R004.1484;28546 R004.1485;29218 R004.1486;31425 R0\
    04.1487;31789 R004.1488;32171 R004.1489;32660 R004.1490;33134 R004.1491;33281 R004.1492;33349 \
    R004.1493;33494 R004.1494;33638 R004.1495;33807 R004.1496"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06235 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-2835049) 67108864, degreeTerms% "06235 1;06\
    240 -1;16944 -1;17325 -1;19439 -1;19611 -1;19508 -1;19730 -1;23245 -1;23334 -1;24218 -1;24\
    330 -1;26603 -1;26846 -1;26987 -1;27067 -1;30980 -1;31037 -1;24905 -1;25376 -1;27834 -1;29\
    018 -1;29086 -1;29218 -1;31735 -1;31789 -1;32594 -1;32660 -1;33203 -1;33281 -1;33416 -1;33\
    494 -1;33716 -1;33807 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06240 R004.1464;16944 R004.1497;17325 R004.1466;19439 R004.1498;19611 R004.1468;19508 R004.149\
    9;19730 R004.1470;23245 R004.1500;23334 R004.1472;24218 R004.1501;24330 R004.1474;26603 R004.1\
    502;26846 R004.1476;26987 R004.1503;27067 R004.1478;30980 R004.1504;31037 R004.1480;24905 R004\
    .1505;25376 R004.1482;27834 R004.1506;29018 R004.1484;29086 R004.1507;29218 R004.1486;31735 R0\
    04.1508;31789 R004.1488;32594 R004.1509;32660 R004.1490;33203 R004.1510;33281 R004.1492;33416 \
    R004.1511;33494 R004.1494;33716 R004.1512;33807 R004.1496"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06235 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-6446837) 67108864, degreeTerms% "06235 1;06\
    239 -1;18026 -1;18640 -1;19439 -1;19611 -1;22713 -1;22960 -1;23245 -1;23334 -1;24764 -1;25\
    873 -1;26603 -1;26846 -1;30489 -1;30537 -1;30980 -1;31037 -1;27478 -1;28326 -1;27834 -1;29\
    018 -1;31379 -1;31425 -1;31735 -1;31789 -1;33092 -1;33134 -1;33203 -1;33281 -1;33560 -1;33\
    638 -1;33716 -1;33807 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06239 R004.1464;18026 R004.1513;18640 R004.1467;19439 R004.1498;19611 R004.1468;22713 R004.151\
    4;22960 R004.1471;23245 R004.1500;23334 R004.1472;24764 R004.1515;25873 R004.1475;26603 R004.1\
    502;26846 R004.1476;30489 R004.1516;30537 R004.1479;30980 R004.1504;31037 R004.1480;27478 R004\
    .1517;28326 R004.1483;27834 R004.1506;29018 R004.1484;31379 R004.1518;31425 R004.1487;31735 R0\
    04.1508;31789 R004.1488;33092 R004.1519;33134 R004.1491;33203 R004.1510;33281 R004.1492;33560 \
    R004.1520;33638 R004.1495;33716 R004.1512;33807 R004.1496"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06235 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-729367) 8388608, degreeTerms% "06235 1;0623\
    8 -1;18434 -1;18712 -1;19508 -1;19730 -1;22713 -1;22960 -1;23245 -1;23334 -1;26072 -1;2629\
    4 -1;26987 -1;27067 -1;30489 -1;30537 -1;30980 -1;31037 -1;28436 -1;28546 -1;29086 -1;2921\
    8 -1;31379 -1;31425 -1;31735 -1;31789 -1;33311 -1;33349 -1;33416 -1;33494 -1;33560 -1;3363\
    8 -1;33716 -1;33807 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06238 R004.1464;18434 R004.1521;18712 R004.1469;19508 R004.1499;19730 R004.1470;22713 R004.151\
    4;22960 R004.1471;23245 R004.1500;23334 R004.1472;26072 R004.1522;26294 R004.1477;26987 R004.1\
    503;27067 R004.1478;30489 R004.1516;30537 R004.1479;30980 R004.1504;31037 R004.1480;28436 R004\
    .1523;28546 R004.1485;29086 R004.1507;29218 R004.1486;31379 R004.1518;31425 R004.1487;31735 R0\
    04.1508;31789 R004.1488;33311 R004.1524;33349 R004.1493;33416 R004.1511;33494 R004.1494;33560 \
    R004.1520;33638 R004.1495;33716 R004.1512;33807 R004.1496"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06235 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-4130929) 33554432, degreeTerms% "06235 1;06\
    237 -1;21811 -1;22196 -1;24218 -1;24330 -1;24764 -1;25873 -1;26603 -1;26846 -1;26072 -1;26\
    294 -1;26987 -1;27067 -1;30489 -1;30537 -1;30980 -1;31037 -1;32134 -1;32171 -1;32594 -1;32\
    660 -1;33092 -1;33134 -1;33203 -1;33281 -1;33311 -1;33349 -1;33416 -1;33494 -1;33560 -1;33\
    638 -1;33716 -1;33807 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06237 R004.1464;21811 R004.1525;22196 R004.1473;24218 R004.1501;24330 R004.1474;24764 R004.151\
    5;25873 R004.1475;26603 R004.1502;26846 R004.1476;26072 R004.1522;26294 R004.1477;26987 R004.1\
    503;27067 R004.1478;30489 R004.1516;30537 R004.1479;30980 R004.1504;31037 R004.1480;32134 R004\
    .1526;32171 R004.1489;32594 R004.1509;32660 R004.1490;33092 R004.1519;33134 R004.1491;33203 R0\
    04.1510;33281 R004.1492;33311 R004.1524;33349 R004.1493;33416 R004.1511;33494 R004.1494;33560 \
    R004.1520;33638 R004.1495;33716 R004.1512;33807 R004.1496"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06235 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-2275765) 33554432, degreeTerms% "06235 1;06\
    236 -1;24686 -1;25167 -1;24905 -1;25376 -1;27478 -1;28326 -1;27834 -1;29018 -1;28436 -1;28\
    546 -1;29086 -1;29218 -1;31379 -1;31425 -1;31735 -1;31789 -1;32134 -1;32171 -1;32594 -1;32\
    660 -1;33092 -1;33134 -1;33203 -1;33281 -1;33311 -1;33349 -1;33416 -1;33494 -1;33560 -1;33\
    638 -1;33716 -1;33807 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06236 R004.1464;24686 R004.1527;25167 R004.1481;24905 R004.1505;25376 R004.1482;27478 R004.151\
    7;28326 R004.1483;27834 R004.1506;29018 R004.1484;28436 R004.1523;28546 R004.1485;29086 R004.1\
    507;29218 R004.1486;31379 R004.1518;31425 R004.1487;31735 R004.1508;31789 R004.1488;32134 R004\
    .1526;32171 R004.1489;32594 R004.1509;32660 R004.1490;33092 R004.1519;33134 R004.1491;33203 R0\
    04.1510;33281 R004.1492;33311 R004.1524;33349 R004.1493;33416 R004.1511;33494 R004.1494;33560 \
    R004.1520;33638 R004.1495;33716 R004.1512;33807 R004.1496"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02665 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1656801) 33554432, degreeTerms% "02665 1;02667 \
    -1;06248 -1;07799 -1;09657 -1;10548 -1;10306 -1;11181 -1;13497 -1;13944 -1;12558 -1;12898 -1;1\
    2897 -1;13738 -1;14682 -1;14841 -1;14838 -1;15085 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02667 P000.0000;06248 P000.0001;09657 P000.0002;07799 P000.0003;10548 P000.0004;12558 P000.000\
    5;12897 P000.0006;12898 P000.0007;13738 P000.0008;10306 P000.0009;13497 P000.0010;11181 P000.0\
    011;13944 P000.0012;14682 P000.0033;14838 P000.0014;14841 P000.0015;15085 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02665 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (1385559) 67108864, degreeTerms% "02665 1;02671 \
    -1;05564 -1;07799 -1;07663 -1;10548 -1;09936 -1;11181 -1;13112 -1;13944 -1;09655 -1;12898 -1;1\
    0546 -1;13738 -1;13492 -1;14841 -1;13940 -1;15085 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02671 P000.0000;05564 P000.0029;07663 P000.0026;09655 P000.0036;10546 P000.0028;07799 P000.000\
    3;10548 P000.0004;12898 P000.0007;13738 P000.0008;09936 P000.0019;13112 P000.0020;13492 P000.0\
    037;13940 P000.0024;11181 P000.0011;13944 P000.0012;14841 P000.0015;15085 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02665 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-21827) 67108864, degreeTerms% "02665 1;02672 -\
    1;05563 -1;09657 -1;07663 -1;10548 -1;09934 -1;13497 -1;13112 -1;13944 -1;07796 -1;12897 -1;10\
    546 -1;13738 -1;11177 -1;14838 -1;13940 -1;15085 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02672 P000.0035;05563 P000.0025;07663 P000.0026;07796 P000.0027;10546 P000.0028;09657 P000.000\
    2;10548 P000.0004;12897 P000.0006;13738 P000.0008;09934 P000.0018;13112 P000.0020;11177 P000.0\
    022;13940 P000.0024;13497 P000.0010;13944 P000.0012;14838 P000.0014;15085 P000.0016"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02665 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-672159) 33554432, degreeTerms% "02665 1;02666 \
    -1;08322 -1;10306 -1;09936 -1;11181 -1;09934 -1;13497 -1;13112 -1;13944 -1;10301 -1;14682 -1;1\
    3492 -1;14841 -1;11177 -1;14838 -1;13940 -1;15085 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02666 P000.0000;08322 P000.0017;09934 P000.0018;09936 P000.0019;13112 P000.0020;10301 P000.002\
    1;11177 P000.0022;13492 P000.0037;13940 P000.0024;10306 P000.0009;13497 P000.0010;11181 P000.0\
    011;13944 P000.0012;14682 P000.0033;14838 P000.0014;14841 P000.0015;15085 P000.0016"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02665 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-758669) 33554432, degreeTerms% "02665 1;02668 \
    -1;06244 -1;12558 -1;09655 -1;12898 -1;07796 -1;12897 -1;10546 -1;13738 -1;10301 -1;14682 -1;1\
    3492 -1;14841 -1;11177 -1;14838 -1;13940 -1;15085 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02668 P000.0000;06244 P000.0032;07796 P000.0027;09655 P000.0036;10546 P000.0028;12558 P000.000\
    5;12897 P000.0006;12898 P000.0007;13738 P000.0008;10301 P000.0021;11177 P000.0022;13492 P000.0\
    037;13940 P000.0024;14682 P000.0033;14838 P000.0014;14841 P000.0015;15085 P000.0016"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06242 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-4431721) 67108864, degreeTerms% "06242 1;0\
    6248 -1;16555 -1;17326 -1;18641 -1;19612 -1;18714 -1;19733 -1;22961 -1;23335 -1;22193 -1;2\
    4329 -1;25872 -1;26845 -1;26295 -1;27069 -1;30538 -1;31038 -1;25168 -1;25377 -1;28327 -1;2\
    9019 -1;28548 -1;29220 -1;31426 -1;31790 -1;32172 -1;32661 -1;33135 -1;33282 -1;33351 -1;3\
    3495 -1;33639 -1;33808 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06248 R004.1464;16555 R004.1465;17326 R004.1466;18641 R004.1467;19612 R004.1468;18714 R004.146\
    9;19733 R004.1470;22961 R004.1471;23335 R004.1472;22193 R004.1473;24329 R004.1474;25872 R004.1\
    475;26845 R004.1476;26295 R004.1477;27069 R004.1478;30538 R004.1479;31038 R004.1480;25168 R004\
    .1481;25377 R004.1482;28327 R004.1483;29019 R004.1484;28548 R004.1485;29220 R004.1486;31426 R0\
    04.1487;31790 R004.1488;32172 R004.1489;32661 R004.1490;33135 R004.1491;33282 R004.1492;33351 \
    R004.1493;33495 R004.1494;33639 R004.1495;33808 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06242 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-3500413) 33554432, degreeTerms% "06242 1;0\
    6247 -1;16950 -1;17326 -1;19440 -1;19612 -1;19511 -1;19733 -1;23246 -1;23335 -1;24216 -1;2\
    4329 -1;26602 -1;26845 -1;26989 -1;27069 -1;30981 -1;31038 -1;24911 -1;25377 -1;27841 -1;2\
    9019 -1;29088 -1;29220 -1;31736 -1;31790 -1;32595 -1;32661 -1;33204 -1;33282 -1;33417 -1;3\
    3495 -1;33717 -1;33808 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06247 R004.1464;16950 R004.1497;17326 R004.1466;19440 R004.1498;19612 R004.1468;19511 R004.149\
    9;19733 R004.1470;23246 R004.1500;23335 R004.1472;24216 R004.1501;24329 R004.1474;26602 R004.1\
    502;26845 R004.1476;26989 R004.1503;27069 R004.1478;30981 R004.1504;31038 R004.1480;24911 R004\
    .1505;25377 R004.1482;27841 R004.1506;29019 R004.1484;29088 R004.1507;29220 R004.1486;31736 R0\
    04.1508;31790 R004.1488;32595 R004.1509;32661 R004.1490;33204 R004.1510;33282 R004.1492;33417 \
    R004.1511;33495 R004.1494;33717 R004.1512;33808 R004.1496"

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

end EN.Certificate.ReplayDegreeRows.Rows07088
end
end

/- ENReplay.Batches.Degree.B0111 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows07104


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06242 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1193737) 16777216, degreeTerms% "06242 1;06\
    246 -1;18025 -1;18641 -1;19440 -1;19612 -1;22714 -1;22961 -1;23246 -1;23335 -1;24761 -1;25\
    872 -1;26602 -1;26845 -1;30490 -1;30538 -1;30981 -1;31038 -1;27477 -1;28327 -1;27841 -1;29\
    019 -1;31380 -1;31426 -1;31736 -1;31790 -1;33093 -1;33135 -1;33204 -1;33282 -1;33561 -1;33\
    639 -1;33717 -1;33808 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06246 R004.1464;18025 R004.1513;18641 R004.1467;19440 R004.1498;19612 R004.1468;22714 R004.151\
    4;22961 R004.1471;23246 R004.1500;23335 R004.1472;24761 R004.1515;25872 R004.1475;26602 R004.1\
    502;26845 R004.1476;30490 R004.1516;30538 R004.1479;30981 R004.1504;31038 R004.1480;27477 R004\
    .1517;28327 R004.1483;27841 R004.1506;29019 R004.1484;31380 R004.1518;31426 R004.1487;31736 R0\
    04.1508;31790 R004.1488;33093 R004.1519;33135 R004.1491;33204 R004.1510;33282 R004.1492;33561 \
    R004.1520;33639 R004.1495;33717 R004.1512;33808 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06242 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-266401) 67108864, degreeTerms% "06242 1;06245 -\
    1;18438 -1;18714 -1;19511 -1;19733 -1;22714 -1;22961 -1;23246 -1;23335 -1;26075 -1;26295 -1;26\
    989 -1;27069 -1;30490 -1;30538 -1;30981 -1;31038 -1;28438 -1;28548 -1;29088 -1;29220 -1;31380 \
    -1;31426 -1;31736 -1;31790 -1;33313 -1;33351 -1;33417 -1;33495 -1;33561 -1;33639 -1;33717 -1;3\
    3808 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06245 R004.1464;18438 R004.1521;18714 R004.1469;19511 R004.1499;19733 R004.1470;22714 R004.151\
    4;22961 R004.1471;23246 R004.1500;23335 R004.1472;26075 R004.1522;26295 R004.1477;26989 R004.1\
    503;27069 R004.1478;30490 R004.1516;30538 R004.1479;30981 R004.1504;31038 R004.1480;28438 R004\
    .1523;28548 R004.1485;29088 R004.1507;29220 R004.1486;31380 R004.1518;31426 R004.1487;31736 R0\
    04.1508;31790 R004.1488;33313 R004.1524;33351 R004.1493;33417 R004.1511;33495 R004.1494;33561 \
    R004.1520;33639 R004.1495;33717 R004.1512;33808 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06242 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-7562243) 67108864, degreeTerms% "06242 1;06\
    244 -1;21808 -1;22193 -1;24216 -1;24329 -1;24761 -1;25872 -1;26602 -1;26845 -1;26075 -1;26\
    295 -1;26989 -1;27069 -1;30490 -1;30538 -1;30981 -1;31038 -1;32135 -1;32172 -1;32595 -1;32\
    661 -1;33093 -1;33135 -1;33204 -1;33282 -1;33313 -1;33351 -1;33417 -1;33495 -1;33561 -1;33\
    639 -1;33717 -1;33808 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06244 R004.1464;21808 R004.1525;22193 R004.1473;24216 R004.1501;24329 R004.1474;24761 R004.151\
    5;25872 R004.1475;26602 R004.1502;26845 R004.1476;26075 R004.1522;26295 R004.1477;26989 R004.1\
    503;27069 R004.1478;30490 R004.1516;30538 R004.1479;30981 R004.1504;31038 R004.1480;32135 R004\
    .1535;32172 R004.1489;32595 R004.1509;32661 R004.1490;33093 R004.1519;33135 R004.1491;33204 R0\
    04.1510;33282 R004.1492;33313 R004.1524;33351 R004.1493;33417 R004.1511;33495 R004.1494;33561 \
    R004.1520;33639 R004.1495;33717 R004.1512;33808 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06242 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-16284149) 67108864, degreeTerms% "06242 1;0\
    6243 -1;24692 -1;25168 -1;24911 -1;25377 -1;27477 -1;28327 -1;27841 -1;29019 -1;28438 -1;2\
    8548 -1;29088 -1;29220 -1;31380 -1;31426 -1;31736 -1;31790 -1;32135 -1;32172 -1;32595 -1;3\
    2661 -1;33093 -1;33135 -1;33204 -1;33282 -1;33313 -1;33351 -1;33417 -1;33495 -1;33561 -1;3\
    3639 -1;33717 -1;33808 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06243 R004.1464;24692 R004.1527;25168 R004.1481;24911 R004.1505;25377 R004.1482;27477 R004.151\
    7;28327 R004.1483;27841 R004.1506;29019 R004.1484;28438 R004.1523;28548 R004.1485;29088 R004.1\
    507;29220 R004.1486;31380 R004.1518;31426 R004.1487;31736 R004.1508;31790 R004.1488;32135 R004\
    .1535;32172 R004.1489;32595 R004.1509;32661 R004.1490;33093 R004.1519;33135 R004.1491;33204 R0\
    04.1510;33282 R004.1492;33313 R004.1524;33351 R004.1493;33417 R004.1511;33495 R004.1494;33561 \
    R004.1520;33639 R004.1495;33717 R004.1512;33808 R004.1496"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02644 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1681465) 67108864, degreeTerms% "02644 1;02646 \
    -1;06255 -1;07839 -1;09629 -1;10639 -1;10299 -1;11221 -1;13504 -1;13997 -1;12552 -1;12969 -1;1\
    2890 -1;13731 -1;14660 -1;14865 -1;14788 -1;15078 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02646 P000.0000;06255 P000.0001;09629 P000.0002;07839 P000.0003;10639 P000.0004;12552 P000.000\
    5;12890 P000.0006;12969 P000.0007;13731 P000.0008;10299 P000.0034;13504 P000.0010;11221 P000.0\
    011;13997 P000.0012;14660 P000.0033;14788 P000.0014;14865 P000.0031;15078 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02644 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (462255) 67108864, degreeTerms% "02644 1;0265\
    3 -1;05655 -1;07839 -1;07657 -1;10639 -1;09999 -1;11221 -1;13069 -1;13997 -1;09716 -1;1296\
    9 -1;10539 -1;13731 -1;13527 -1;14865 -1;13902 -1;15078 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02653 P000.0000;05655 P000.0029;07657 P000.0026;09716 P000.0030;10539 P000.0028;07839 P000.000\
    3;10639 P000.0004;12969 P000.0007;13731 P000.0008;09999 P000.0019;13069 P000.0020;13527 P000.0\
    023;13902 P000.0024;11221 P000.0011;13997 P000.0012;14865 P000.0031;15078 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02644 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (234825) 33554432, degreeTerms% "02644 1;0265\
    8 -1;05549 -1;09629 -1;07657 -1;10639 -1;09815 -1;13504 -1;13069 -1;13997 -1;07757 -1;1289\
    0 -1;10539 -1;13731 -1;11090 -1;14788 -1;13902 -1;15078 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02658 P000.0000;05549 P000.0025;07657 P000.0026;07757 P000.0027;10539 P000.0028;09629 P000.000\
    2;10639 P000.0004;12890 P000.0006;13731 P000.0008;09815 P000.0018;13069 P000.0020;11090 P000.0\
    022;13902 P000.0024;13504 P000.0010;13997 P000.0012;14788 P000.0014;15078 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02644 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (149023) 33554432, degreeTerms% "02644 1;0264\
    5 -1;08255 -1;10299 -1;09999 -1;11221 -1;09815 -1;13504 -1;13069 -1;13997 -1;10367 -1;1466\
    0 -1;13527 -1;14865 -1;11090 -1;14788 -1;13902 -1;15078 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02645 P000.0000;08255 P000.0017;09815 P000.0018;09999 P000.0019;13069 P000.0020;10367 P000.002\
    1;11090 P000.0022;13527 P000.0023;13902 P000.0024;10299 P000.0034;13504 P000.0010;11221 P000.0\
    011;13997 P000.0012;14660 P000.0033;14788 P000.0014;14865 P000.0031;15078 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02644 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (406595) 33554432, degreeTerms% "02644 1;0264\
    9 -1;06370 -1;12552 -1;09716 -1;12969 -1;07757 -1;12890 -1;10539 -1;13731 -1;10367 -1;1466\
    0 -1;13527 -1;14865 -1;11090 -1;14788 -1;13902 -1;15078 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02649 P000.0000;06370 P000.0032;07757 P000.0027;09716 P000.0030;10539 P000.0028;12552 P000.000\
    5;12890 P000.0006;12969 P000.0007;13731 P000.0008;10367 P000.0021;11090 P000.0022;13527 P000.0\
    023;13902 P000.0024;14660 P000.0033;14788 P000.0014;14865 P000.0031;15078 P000.0016"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06249 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-512995) 8388608, degreeTerms% "06249 1;0625\
    5 -1;16556 -1;17327 -1;18638 -1;19614 -1;18713 -1;19734 -1;22962 -1;23337 -1;22197 -1;2433\
    1 -1;25871 -1;26848 -1;26296 -1;27072 -1;30539 -1;31039 -1;25170 -1;25379 -1;28330 -1;2902\
    2 -1;28551 -1;29223 -1;31427 -1;31791 -1;32173 -1;32662 -1;33136 -1;33283 -1;33352 -1;3349\
    6 -1;33640 -1;33809 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06255 R004.1464;16556 R004.1465;17327 R004.1466;18638 R004.1467;19614 R004.1468;18713 R004.152\
    8;19734 R004.1470;22962 R004.1471;23337 R004.1472;22197 R004.1473;24331 R004.1474;25871 R004.1\
    475;26848 R004.1476;26296 R004.1529;27072 R004.1478;30539 R004.1479;31039 R004.1480;25170 R004\
    .1481;25379 R004.1482;28330 R004.1483;29022 R004.1484;28551 R004.1485;29223 R004.1486;31427 R0\
    04.1487;31791 R004.1488;32173 R004.1489;32662 R004.1490;33136 R004.1491;33283 R004.1492;33352 \
    R004.1493;33496 R004.1494;33640 R004.1495;33809 R004.1496"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06249 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (243881) 33554432, degreeTerms% "06249 1;06254 -\
    1;16962 -1;17327 -1;19441 -1;19614 -1;19512 -1;19734 -1;23247 -1;23337 -1;24219 -1;24331 -1;26\
    605 -1;26848 -1;26992 -1;27072 -1;30982 -1;31039 -1;24919 -1;25379 -1;27851 -1;29022 -1;29091 \
    -1;29223 -1;31737 -1;31791 -1;32596 -1;32662 -1;33205 -1;33283 -1;33418 -1;33496 -1;33718 -1;3\
    3809 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06254 R004.1464;16962 R004.1497;17327 R004.1466;19441 R004.1498;19614 R004.1468;19512 R004.149\
    9;19734 R004.1470;23247 R004.1500;23337 R004.1472;24219 R004.1501;24331 R004.1474;26605 R004.1\
    502;26848 R004.1476;26992 R004.1503;27072 R004.1478;30982 R004.1504;31039 R004.1480;24919 R004\
    .1505;25379 R004.1482;27851 R004.1506;29022 R004.1484;29091 R004.1507;29223 R004.1486;31737 R0\
    04.1508;31791 R004.1488;32596 R004.1509;32662 R004.1490;33205 R004.1510;33283 R004.1492;33418 \
    R004.1511;33496 R004.1494;33718 R004.1512;33809 R004.1496"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06249 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (901177) 67108864, degreeTerms% "06249 1;06253 -\
    1;18021 -1;18638 -1;19441 -1;19614 -1;22715 -1;22962 -1;23247 -1;23337 -1;24758 -1;25871 -1;26\
    605 -1;26848 -1;30491 -1;30539 -1;30982 -1;31039 -1;27476 -1;28330 -1;27851 -1;29022 -1;31381 \
    -1;31427 -1;31737 -1;31791 -1;33094 -1;33136 -1;33205 -1;33283 -1;33562 -1;33640 -1;33718 -1;3\
    3809 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06253 R004.1464;18021 R004.1513;18638 R004.1467;19441 R004.1498;19614 R004.1468;22715 R004.151\
    4;22962 R004.1471;23247 R004.1500;23337 R004.1472;24758 R004.1515;25871 R004.1475;26605 R004.1\
    502;26848 R004.1476;30491 R004.1516;30539 R004.1479;30982 R004.1504;31039 R004.1480;27476 R004\
    .1517;28330 R004.1483;27851 R004.1506;29022 R004.1484;31381 R004.1518;31427 R004.1487;31737 R0\
    04.1508;31791 R004.1488;33094 R004.1519;33136 R004.1491;33205 R004.1510;33283 R004.1492;33562 \
    R004.1520;33640 R004.1495;33718 R004.1512;33809 R004.1496"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06249 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1734711) 67108864, degreeTerms% "06249 1;0\
    6252 -1;18435 -1;18713 -1;19512 -1;19734 -1;22715 -1;22962 -1;23247 -1;23337 -1;26074 -1;2\
    6296 -1;26992 -1;27072 -1;30491 -1;30539 -1;30982 -1;31039 -1;28441 -1;28551 -1;29091 -1;2\
    9223 -1;31381 -1;31427 -1;31737 -1;31791 -1;33314 -1;33352 -1;33418 -1;33496 -1;33562 -1;3\
    3640 -1;33718 -1;33809 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06252 R004.1464;18435 R004.1521;18713 R004.1528;19512 R004.1499;19734 R004.1470;22715 R004.151\
    4;22962 R004.1471;23247 R004.1500;23337 R004.1472;26074 R004.1522;26296 R004.1529;26992 R004.1\
    503;27072 R004.1478;30491 R004.1516;30539 R004.1479;30982 R004.1504;31039 R004.1480;28441 R004\
    .1523;28551 R004.1485;29091 R004.1507;29223 R004.1486;31381 R004.1518;31427 R004.1487;31737 R0\
    04.1508;31791 R004.1488;33314 R004.1524;33352 R004.1493;33418 R004.1511;33496 R004.1494;33562 \
    R004.1520;33640 R004.1495;33718 R004.1512;33809 R004.1496"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06249 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (99123) 33554432, degreeTerms% "06249 1;0625\
    1 -1;21812 -1;22197 -1;24219 -1;24331 -1;24758 -1;25871 -1;26605 -1;26848 -1;26074 -1;2629\
    6 -1;26992 -1;27072 -1;30491 -1;30539 -1;30982 -1;31039 -1;32136 -1;32173 -1;32596 -1;3266\
    2 -1;33094 -1;33136 -1;33205 -1;33283 -1;33314 -1;33352 -1;33418 -1;33496 -1;33562 -1;3364\
    0 -1;33718 -1;33809 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06251 R004.1464;21812 R004.1525;22197 R004.1473;24219 R004.1501;24331 R004.1474;24758 R004.151\
    5;25871 R004.1475;26605 R004.1502;26848 R004.1476;26074 R004.1522;26296 R004.1529;26992 R004.1\
    503;27072 R004.1478;30491 R004.1516;30539 R004.1479;30982 R004.1504;31039 R004.1480;32136 R004\
    .1526;32173 R004.1489;32596 R004.1509;32662 R004.1490;33094 R004.1519;33136 R004.1491;33205 R0\
    04.1510;33283 R004.1492;33314 R004.1524;33352 R004.1493;33418 R004.1511;33496 R004.1494;33562 \
    R004.1520;33640 R004.1495;33718 R004.1512;33809 R004.1496"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06249 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-890037) 33554432, degreeTerms% "06249 1;06\
    250 -1;24704 -1;25170 -1;24919 -1;25379 -1;27476 -1;28330 -1;27851 -1;29022 -1;28441 -1;28\
    551 -1;29091 -1;29223 -1;31381 -1;31427 -1;31737 -1;31791 -1;32136 -1;32173 -1;32596 -1;32\
    662 -1;33094 -1;33136 -1;33205 -1;33283 -1;33314 -1;33352 -1;33418 -1;33496 -1;33562 -1;33\
    640 -1;33718 -1;33809 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06250 R004.1464;24704 R004.1527;25170 R004.1481;24919 R004.1505;25379 R004.1482;27476 R004.151\
    7;28330 R004.1483;27851 R004.1506;29022 R004.1484;28441 R004.1523;28551 R004.1485;29091 R004.1\
    507;29223 R004.1486;31381 R004.1518;31427 R004.1487;31737 R004.1508;31791 R004.1488;32136 R004\
    .1526;32173 R004.1489;32596 R004.1509;32662 R004.1490;33094 R004.1519;33136 R004.1491;33205 R0\
    04.1510;33283 R004.1492;33314 R004.1524;33352 R004.1493;33418 R004.1511;33496 R004.1494;33562 \
    R004.1520;33640 R004.1495;33718 R004.1512;33809 R004.1496"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (2, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02775 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-64791) 67108864, degreeTerms% "02775 1;02777 -\
    1;06262 -1;07846 -1;09711 -1;10723 -1;10313 -1;11234 -1;13572 -1;14010 -1;12520 -1;13008 -1;13\
    007 -1;13823 -1;14652 -1;14873 -1;14870 -1;15123 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02777 P000.0000;06262 P000.0001;09711 P000.0002;07846 P000.0003;10723 P000.0004;12520 P000.004\
    6;13007 P000.0006;13008 P000.0007;13823 P000.0008;10313 P000.0034;13572 P000.0010;11234 P000.0\
    011;14010 P000.0012;14652 P000.0047;14870 P000.0014;14873 P000.0015;15123 P000.0016"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07104
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07120


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (2, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02775 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-266427) 16777216, degreeTerms% "02775 1;02781 -\
    1;05683 -1;07846 -1;07709 -1;10723 -1;10048 -1;11234 -1;13128 -1;14010 -1;09709 -1;13008 -1;10\
    721 -1;13823 -1;13567 -1;14873 -1;14007 -1;15123 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02781 P000.0000;05683 P000.0029;07709 P000.0026;09709 P000.0036;10721 P000.0028;07846 P000.000\
    3;10723 P000.0004;13008 P000.0007;13823 P000.0008;10048 P000.0019;13128 P000.0020;13567 P000.0\
    037;14007 P000.0024;11234 P000.0011;14010 P000.0012;14873 P000.0015;15123 P000.0016"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (2, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02775 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (590975) 33554432, degreeTerms% "02775 1;0278\
    2 -1;05682 -1;09711 -1;07709 -1;10723 -1;10046 -1;13572 -1;13128 -1;14010 -1;07843 -1;1300\
    7 -1;10721 -1;13823 -1;11231 -1;14870 -1;14007 -1;15123 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02782 P000.0035;05682 P000.0025;07709 P000.0026;07843 P000.0027;10721 P000.0028;09711 P000.000\
    2;10723 P000.0004;13007 P000.0006;13823 P000.0008;10046 P000.0018;13128 P000.0020;11231 P000.0\
    022;14007 P000.0024;13572 P000.0010;14010 P000.0012;14870 P000.0014;15123 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (2, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02775 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-311311) 67108864, degreeTerms% "02775 1;02776 -\
    1;08334 -1;10313 -1;10048 -1;11234 -1;10046 -1;13572 -1;13128 -1;14010 -1;10309 -1;14652 -1;13\
    567 -1;14873 -1;11231 -1;14870 -1;14007 -1;15123 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02776 P000.0000;08334 P000.0017;10046 P000.0018;10048 P000.0019;13128 P000.0020;10309 P000.004\
    0;11231 P000.0022;13567 P000.0037;14007 P000.0024;10313 P000.0034;13572 P000.0010;11234 P000.0\
    011;14010 P000.0012;14652 P000.0047;14870 P000.0014;14873 P000.0015;15123 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (2, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02775 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (2284443) 67108864, degreeTerms% "02775 1;02778 -\
    1;06258 -1;12520 -1;09709 -1;13008 -1;07843 -1;13007 -1;10721 -1;13823 -1;10309 -1;14652 -1;13\
    567 -1;14873 -1;11231 -1;14870 -1;14007 -1;15123 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02778 P000.0000;06258 P000.0032;07843 P000.0027;09709 P000.0036;10721 P000.0028;12520 P000.004\
    6;13007 P000.0006;13008 P000.0007;13823 P000.0008;10309 P000.0040;11231 P000.0022;13567 P000.0\
    037;14007 P000.0024;14652 P000.0047;14870 P000.0014;14873 P000.0015;15123 P000.0016"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06256 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-331601) 16777216, degreeTerms% "06256 1;06262 -\
    1;16557 -1;17328 -1;18642 -1;19624 -1;18715 -1;19736 -1;22974 -1;23339 -1;22181 -1;24333 -1;25\
    875 -1;26860 -1;26282 -1;27073 -1;30540 -1;31040 -1;25171 -1;25386 -1;28339 -1;29030 -1;28560 \
    -1;29233 -1;31428 -1;31792 -1;32174 -1;32663 -1;33137 -1;33284 -1;33353 -1;33497 -1;33641 -1;3\
    3810 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06262 R004.1464;16557 R004.1465;17328 R004.1466;18642 R004.1467;19624 R004.1468;18715 R004.152\
    8;19736 R004.1470;22974 R004.1471;23339 R004.1472;22181 R004.1473;24333 R004.1474;25875 R004.1\
    475;26860 R004.1476;26282 R004.1529;27073 R004.1478;30540 R004.1479;31040 R004.1480;25171 R004\
    .1481;25386 R004.1482;28339 R004.1483;29030 R004.1484;28560 R004.1485;29233 R004.1486;31428 R0\
    04.1487;31792 R004.1488;32174 R004.1489;32663 R004.1490;33137 R004.1491;33284 R004.1492;33353 \
    R004.1493;33497 R004.1494;33641 R004.1495;33810 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06256 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (1946831) 33554432, degreeTerms% "06256 1;06261 -\
    1;16963 -1;17328 -1;19442 -1;19624 -1;19514 -1;19736 -1;23249 -1;23339 -1;24212 -1;24333 -1;26\
    607 -1;26860 -1;26983 -1;27073 -1;30983 -1;31040 -1;24925 -1;25386 -1;27858 -1;29030 -1;29101 \
    -1;29233 -1;31738 -1;31792 -1;32597 -1;32663 -1;33206 -1;33284 -1;33419 -1;33497 -1;33719 -1;3\
    3810 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06261 R004.1464;16963 R004.1497;17328 R004.1466;19442 R004.1498;19624 R004.1468;19514 R004.149\
    9;19736 R004.1470;23249 R004.1500;23339 R004.1472;24212 R004.1536;24333 R004.1474;26607 R004.1\
    502;26860 R004.1476;26983 R004.1530;27073 R004.1478;30983 R004.1504;31040 R004.1480;24925 R004\
    .1505;25386 R004.1482;27858 R004.1506;29030 R004.1484;29101 R004.1507;29233 R004.1486;31738 R0\
    04.1531;31792 R004.1488;32597 R004.1509;32663 R004.1490;33206 R004.1510;33284 R004.1492;33419 \
    R004.1511;33497 R004.1494;33719 R004.1512;33810 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06256 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1728019) 33554432, degreeTerms% "06256 1;06\
    260 -1;18045 -1;18642 -1;19442 -1;19624 -1;22718 -1;22974 -1;23249 -1;23339 -1;24786 -1;25\
    875 -1;26607 -1;26860 -1;30492 -1;30540 -1;30983 -1;31040 -1;27509 -1;28339 -1;27858 -1;29\
    030 -1;31382 -1;31428 -1;31738 -1;31792 -1;33095 -1;33137 -1;33206 -1;33284 -1;33563 -1;33\
    641 -1;33719 -1;33810 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06260 R004.1464;18045 R004.1513;18642 R004.1467;19442 R004.1498;19624 R004.1468;22718 R004.151\
    4;22974 R004.1471;23249 R004.1500;23339 R004.1472;24786 R004.1515;25875 R004.1475;26607 R004.1\
    502;26860 R004.1476;30492 R004.1516;30540 R004.1479;30983 R004.1504;31040 R004.1480;27509 R004\
    .1517;28339 R004.1483;27858 R004.1506;29030 R004.1484;31382 R004.1532;31428 R004.1487;31738 R0\
    04.1531;31792 R004.1488;33095 R004.1519;33137 R004.1491;33206 R004.1510;33284 R004.1492;33563 \
    R004.1520;33641 R004.1495;33719 R004.1512;33810 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06256 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (1798569) 67108864, degreeTerms% "06256 1;06259 -\
    1;18439 -1;18715 -1;19514 -1;19736 -1;22718 -1;22974 -1;23249 -1;23339 -1;26061 -1;26282 -1;26\
    983 -1;27073 -1;30492 -1;30540 -1;30983 -1;31040 -1;28450 -1;28560 -1;29101 -1;29233 -1;31382 \
    -1;31428 -1;31738 -1;31792 -1;33315 -1;33353 -1;33419 -1;33497 -1;33563 -1;33641 -1;33719 -1;3\
    3810 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06259 R004.1464;18439 R004.1521;18715 R004.1528;19514 R004.1499;19736 R004.1470;22718 R004.151\
    4;22974 R004.1471;23249 R004.1500;23339 R004.1472;26061 R004.1522;26282 R004.1529;26983 R004.1\
    530;27073 R004.1478;30492 R004.1516;30540 R004.1479;30983 R004.1504;31040 R004.1480;28450 R004\
    .1523;28560 R004.1485;29101 R004.1507;29233 R004.1486;31382 R004.1532;31428 R004.1487;31738 R0\
    04.1531;31792 R004.1488;33315 R004.1524;33353 R004.1493;33419 R004.1511;33497 R004.1494;33563 \
    R004.1520;33641 R004.1495;33719 R004.1512;33810 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06256 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-459785) 8388608, degreeTerms% "06256 1;0625\
    8 -1;21801 -1;22181 -1;24212 -1;24333 -1;24786 -1;25875 -1;26607 -1;26860 -1;26061 -1;2628\
    2 -1;26983 -1;27073 -1;30492 -1;30540 -1;30983 -1;31040 -1;32137 -1;32174 -1;32597 -1;3266\
    3 -1;33095 -1;33137 -1;33206 -1;33284 -1;33315 -1;33353 -1;33419 -1;33497 -1;33563 -1;3364\
    1 -1;33719 -1;33810 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06258 R004.1464;21801 R004.1525;22181 R004.1473;24212 R004.1536;24333 R004.1474;24786 R004.151\
    5;25875 R004.1475;26607 R004.1502;26860 R004.1476;26061 R004.1522;26282 R004.1529;26983 R004.1\
    530;27073 R004.1478;30492 R004.1516;30540 R004.1479;30983 R004.1504;31040 R004.1480;32137 R004\
    .1535;32174 R004.1489;32597 R004.1509;32663 R004.1490;33095 R004.1519;33137 R004.1491;33206 R0\
    04.1510;33284 R004.1492;33315 R004.1524;33353 R004.1493;33419 R004.1511;33497 R004.1494;33563 \
    R004.1520;33641 R004.1495;33719 R004.1512;33810 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06256 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-323327) 4194304, degreeTerms% "06256 1;0625\
    7 -1;24705 -1;25171 -1;24925 -1;25386 -1;27509 -1;28339 -1;27858 -1;29030 -1;28450 -1;2856\
    0 -1;29101 -1;29233 -1;31382 -1;31428 -1;31738 -1;31792 -1;32137 -1;32174 -1;32597 -1;3266\
    3 -1;33095 -1;33137 -1;33206 -1;33284 -1;33315 -1;33353 -1;33419 -1;33497 -1;33563 -1;3364\
    1 -1;33719 -1;33810 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06257 R004.1464;24705 R004.1527;25171 R004.1481;24925 R004.1505;25386 R004.1482;27509 R004.151\
    7;28339 R004.1483;27858 R004.1506;29030 R004.1484;28450 R004.1523;28560 R004.1485;29101 R004.1\
    507;29233 R004.1486;31382 R004.1532;31428 R004.1487;31738 R004.1531;31792 R004.1488;32137 R004\
    .1535;32174 R004.1489;32597 R004.1509;32663 R004.1490;33095 R004.1519;33137 R004.1491;33206 R0\
    04.1510;33284 R004.1492;33315 R004.1524;33353 R004.1493;33419 R004.1511;33497 R004.1494;33563 \
    R004.1520;33641 R004.1495;33719 R004.1512;33810 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06263 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-3469295) 67108864, degreeTerms% "06263 1;0\
    6269 -1;16558 -1;17330 -1;18644 -1;19625 -1;18717 -1;19737 -1;22975 -1;23340 -1;22184 -1;2\
    4335 -1;25877 -1;26861 -1;26285 -1;27074 -1;30541 -1;31041 -1;25158 -1;25381 -1;28332 -1;2\
    9024 -1;28553 -1;29225 -1;31429 -1;31793 -1;32175 -1;32664 -1;33138 -1;33285 -1;33354 -1;3\
    3498 -1;33642 -1;33811 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06269 R004.1464;16558 R004.1465;17330 R004.1466;18644 R004.1467;19625 R004.1468;18717 R004.152\
    8;19737 R004.1470;22975 R004.1471;23340 R004.1472;22184 R004.1473;24335 R004.1474;25877 R004.1\
    475;26861 R004.1476;26285 R004.1529;27074 R004.1478;30541 R004.1479;31041 R004.1480;25158 R004\
    .1481;25381 R004.1482;28332 R004.1483;29024 R004.1484;28553 R004.1485;29225 R004.1486;31429 R0\
    04.1487;31793 R004.1488;32175 R004.1489;32664 R004.1490;33138 R004.1491;33285 R004.1492;33354 \
    R004.1493;33498 R004.1494;33642 R004.1495;33811 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06263 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-120509) 67108864, degreeTerms% "06263 1;06\
    268 -1;16964 -1;17330 -1;19443 -1;19625 -1;19515 -1;19737 -1;23250 -1;23340 -1;24214 -1;24\
    335 -1;26608 -1;26861 -1;26985 -1;27074 -1;30984 -1;31041 -1;24922 -1;25381 -1;27854 -1;29\
    024 -1;29093 -1;29225 -1;31739 -1;31793 -1;32598 -1;32664 -1;33207 -1;33285 -1;33420 -1;33\
    498 -1;33720 -1;33811 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06268 R004.1464;16964 R004.1497;17330 R004.1466;19443 R004.1498;19625 R004.1468;19515 R004.149\
    9;19737 R004.1470;23250 R004.1500;23340 R004.1472;24214 R004.1536;24335 R004.1474;26608 R004.1\
    502;26861 R004.1476;26985 R004.1530;27074 R004.1478;30984 R004.1504;31041 R004.1480;24922 R004\
    .1505;25381 R004.1482;27854 R004.1506;29024 R004.1484;29093 R004.1507;29225 R004.1486;31739 R0\
    04.1508;31793 R004.1488;32598 R004.1509;32664 R004.1490;33207 R004.1510;33285 R004.1492;33420 \
    R004.1511;33498 R004.1494;33720 R004.1512;33811 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06263 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-3138617) 67108864, degreeTerms% "06263 1;0\
    6267 -1;18046 -1;18644 -1;19443 -1;19625 -1;22719 -1;22975 -1;23250 -1;23340 -1;24789 -1;2\
    5877 -1;26608 -1;26861 -1;30493 -1;30541 -1;30984 -1;31041 -1;27506 -1;28332 -1;27854 -1;2\
    9024 -1;31383 -1;31429 -1;31739 -1;31793 -1;33096 -1;33138 -1;33207 -1;33285 -1;33564 -1;3\
    3642 -1;33720 -1;33811 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06267 R004.1464;18046 R004.1513;18644 R004.1467;19443 R004.1498;19625 R004.1468;22719 R004.151\
    4;22975 R004.1471;23250 R004.1500;23340 R004.1472;24789 R004.1515;25877 R004.1475;26608 R004.1\
    502;26861 R004.1476;30493 R004.1516;30541 R004.1479;30984 R004.1504;31041 R004.1480;27506 R004\
    .1517;28332 R004.1483;27854 R004.1506;29024 R004.1484;31383 R004.1518;31429 R004.1487;31739 R0\
    04.1508;31793 R004.1488;33096 R004.1519;33138 R004.1491;33207 R004.1510;33285 R004.1492;33564 \
    R004.1520;33642 R004.1495;33720 R004.1512;33811 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06263 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (692109) 67108864, degreeTerms% "06263 1;06266 -\
    1;18440 -1;18717 -1;19515 -1;19737 -1;22719 -1;22975 -1;23250 -1;23340 -1;26063 -1;26285 -1;26\
    985 -1;27074 -1;30493 -1;30541 -1;30984 -1;31041 -1;28443 -1;28553 -1;29093 -1;29225 -1;31383 \
    -1;31429 -1;31739 -1;31793 -1;33316 -1;33354 -1;33420 -1;33498 -1;33564 -1;33642 -1;33720 -1;3\
    3811 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06266 R004.1464;18440 R004.1521;18717 R004.1528;19515 R004.1499;19737 R004.1470;22719 R004.151\
    4;22975 R004.1471;23250 R004.1500;23340 R004.1472;26063 R004.1522;26285 R004.1529;26985 R004.1\
    530;27074 R004.1478;30493 R004.1516;30541 R004.1479;30984 R004.1504;31041 R004.1480;28443 R004\
    .1523;28553 R004.1485;29093 R004.1507;29225 R004.1486;31383 R004.1518;31429 R004.1487;31739 R0\
    04.1508;31793 R004.1488;33316 R004.1524;33354 R004.1493;33420 R004.1511;33498 R004.1494;33564 \
    R004.1520;33642 R004.1495;33720 R004.1512;33811 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06263 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-406209) 8388608, degreeTerms% "06263 1;06265 -\
    1;21803 -1;22184 -1;24214 -1;24335 -1;24789 -1;25877 -1;26608 -1;26861 -1;26063 -1;26285 -1;26\
    985 -1;27074 -1;30493 -1;30541 -1;30984 -1;31041 -1;32138 -1;32175 -1;32598 -1;32664 -1;33096 \
    -1;33138 -1;33207 -1;33285 -1;33316 -1;33354 -1;33420 -1;33498 -1;33564 -1;33642 -1;33720 -1;3\
    3811 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06265 R004.1464;21803 R004.1525;22184 R004.1473;24214 R004.1536;24335 R004.1474;24789 R004.151\
    5;25877 R004.1475;26608 R004.1502;26861 R004.1476;26063 R004.1522;26285 R004.1529;26985 R004.1\
    530;27074 R004.1478;30493 R004.1516;30541 R004.1479;30984 R004.1504;31041 R004.1480;32138 R004\
    .1526;32175 R004.1489;32598 R004.1509;32664 R004.1490;33096 R004.1519;33138 R004.1491;33207 R0\
    04.1510;33285 R004.1492;33316 R004.1524;33354 R004.1493;33420 R004.1511;33498 R004.1494;33564 \
    R004.1520;33642 R004.1495;33720 R004.1512;33811 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06263 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-2863411) 33554432, degreeTerms% "06263 1;0\
    6264 -1;24698 -1;25158 -1;24922 -1;25381 -1;27506 -1;28332 -1;27854 -1;29024 -1;28443 -1;2\
    8553 -1;29093 -1;29225 -1;31383 -1;31429 -1;31739 -1;31793 -1;32138 -1;32175 -1;32598 -1;3\
    2664 -1;33096 -1;33138 -1;33207 -1;33285 -1;33316 -1;33354 -1;33420 -1;33498 -1;33564 -1;3\
    3642 -1;33720 -1;33811 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06264 R004.1464;24698 R004.1527;25158 R004.1481;24922 R004.1505;25381 R004.1482;27506 R004.151\
    7;28332 R004.1483;27854 R004.1506;29024 R004.1484;28443 R004.1523;28553 R004.1485;29093 R004.1\
    507;29225 R004.1486;31383 R004.1518;31429 R004.1487;31739 R004.1508;31793 R004.1488;32138 R004\
    .1526;32175 R004.1489;32598 R004.1509;32664 R004.1490;33096 R004.1519;33138 R004.1491;33207 R0\
    04.1510;33285 R004.1492;33316 R004.1524;33354 R004.1493;33420 R004.1511;33498 R004.1494;33564 \
    R004.1520;33642 R004.1495;33720 R004.1512;33811 R004.1496"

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

end EN.Certificate.ReplayDegreeRows.Rows07120
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07136


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02610 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-3551283) 67108864, degreeTerms% "02610 1;02612 \
    -1;06276 -1;07741 -1;09656 -1;10471 -1;10346 -1;11154 -1;13496 -1;13872 -1;12537 -1;12865 -1;1\
    2864 -1;13658 -1;14676 -1;14770 -1;14767 -1;15066 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02612 P000.0000;06276 P000.0001;09656 P003.1154;07741 P000.0003;10471 P000.0004;12537 P000.000\
    5;12864 P000.0006;12865 P000.0007;13658 P000.0008;10346 P000.0034;13496 P000.0045;11154 P000.0\
    011;13872 P000.0012;14676 P003.1155;14767 P000.0014;14770 P000.0015;15066 P000.0016"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02610 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-516097) 67108864, degreeTerms% "02610 1;02616 -\
    1;05536 -1;07741 -1;07646 -1;10471 -1;09901 -1;11154 -1;13048 -1;13872 -1;09655 -1;12865 -1;10\
    469 -1;13658 -1;13492 -1;14770 -1;13868 -1;15066 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02616 P000.0000;05536 P000.0029;07646 P000.0026;09655 P000.0030;10469 P000.0028;07741 P000.000\
    3;10471 P000.0004;12865 P000.0007;13658 P000.0008;09901 P000.0019;13048 P000.0020;13492 P000.0\
    023;13868 P000.0024;11154 P000.0011;13872 P000.0012;14770 P000.0015;15066 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02610 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (349723) 33554432, degreeTerms% "02610 1;0261\
    7 -1;05535 -1;09656 -1;07646 -1;10471 -1;09899 -1;13496 -1;13048 -1;13872 -1;07738 -1;1286\
    4 -1;10469 -1;13658 -1;11150 -1;14767 -1;13868 -1;15066 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02617 P000.0035;05535 P000.0025;07646 P000.0026;07738 P000.0027;10469 P000.0028;09656 P003.115\
    4;10471 P000.0004;12864 P000.0006;13658 P000.0008;09899 P000.0018;13048 P000.0020;11150 P000.0\
    022;13868 P000.0024;13496 P000.0045;13872 P000.0012;14767 P000.0014;15066 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02610 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-940571) 67108864, degreeTerms% "02610 1;02611 -\
    1;08310 -1;10346 -1;09901 -1;11154 -1;09899 -1;13496 -1;13048 -1;13872 -1;10342 -1;14676 -1;13\
    492 -1;14770 -1;11150 -1;14767 -1;13868 -1;15066 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02611 P000.0000;08310 P000.0017;09899 P000.0018;09901 P000.0019;13048 P000.0020;10342 P000.004\
    0;11150 P000.0022;13492 P000.0023;13868 P000.0024;10346 P000.0034;13496 P000.0045;11154 P000.0\
    011;13872 P000.0012;14676 P003.1155;14767 P000.0014;14770 P000.0015;15066 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02610 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (180033) 67108864, degreeTerms% "02610 1;0261\
    3 -1;06272 -1;12537 -1;09655 -1;12865 -1;07738 -1;12864 -1;10469 -1;13658 -1;10342 -1;1467\
    6 -1;13492 -1;14770 -1;11150 -1;14767 -1;13868 -1;15066 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02613 P000.0000;06272 P000.0032;07738 P000.0027;09655 P000.0030;10469 P000.0028;12537 P000.000\
    5;12864 P000.0006;12865 P000.0007;13658 P000.0008;10342 P000.0040;11150 P000.0022;13492 P000.0\
    023;13868 P000.0024;14676 P003.1155;14767 P000.0014;14770 P000.0015;15066 P000.0016"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06270 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-13126281) 67108864, degreeTerms% "06270 1;0\
    6276 -1;16559 -1;17331 -1;18645 -1;19626 -1;18721 -1;19739 -1;22976 -1;23341 -1;22187 -1;2\
    4336 -1;25878 -1;26862 -1;26290 -1;27077 -1;30545 -1;31046 -1;25172 -1;25369 -1;28340 -1;2\
    9010 -1;28562 -1;29236 -1;31433 -1;31798 -1;32178 -1;32668 -1;33141 -1;33286 -1;33358 -1;3\
    3499 -1;33643 -1;33812 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06276 R004.1464;16559 R004.1465;17331 R004.1466;18645 R004.1467;19626 R004.1468;18721 R004.152\
    8;19739 R004.1470;22976 R004.1471;23341 R004.1472;22187 R004.1473;24336 R004.1474;25878 R004.1\
    475;26862 R004.1476;26290 R004.1529;27077 R004.1478;30545 R004.1479;31046 R004.1480;25172 R004\
    .1481;25369 R004.1533;28340 R004.1483;29010 R004.1534;28562 R004.1485;29236 R004.1486;31433 R0\
    04.1487;31798 R004.1488;32178 R004.1489;32668 R004.1490;33141 R004.1491;33286 R004.1492;33358 \
    R004.1493;33499 R004.1494;33643 R004.1495;33812 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06270 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-153081) 16777216, degreeTerms% "06270 1;06275 -\
    1;16938 -1;17331 -1;19444 -1;19626 -1;19517 -1;19739 -1;23251 -1;23341 -1;24216 -1;24336 -1;26\
    609 -1;26862 -1;26989 -1;27077 -1;30986 -1;31046 -1;24892 -1;25369 -1;27819 -1;29010 -1;29104 \
    -1;29236 -1;31744 -1;31798 -1;32602 -1;32668 -1;33208 -1;33286 -1;33421 -1;33499 -1;33721 -1;3\
    3812 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06275 R004.1464;16938 R004.1497;17331 R004.1466;19444 R004.1498;19626 R004.1468;19517 R004.149\
    9;19739 R004.1470;23251 R004.1500;23341 R004.1472;24216 R004.1536;24336 R004.1474;26609 R004.1\
    502;26862 R004.1476;26989 R004.1530;27077 R004.1478;30986 R004.1504;31046 R004.1480;24892 R004\
    .1505;25369 R004.1533;27819 R004.1506;29010 R004.1534;29104 R004.1507;29236 R004.1486;31744 R0\
    04.1531;31798 R004.1488;32602 R004.1509;32668 R004.1490;33208 R004.1510;33286 R004.1492;33421 \
    R004.1511;33499 R004.1494;33721 R004.1512;33812 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06270 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-3619633) 67108864, degreeTerms% "06270 1;06\
    274 -1;18030 -1;18645 -1;19444 -1;19626 -1;22720 -1;22976 -1;23251 -1;23341 -1;24768 -1;25\
    878 -1;26609 -1;26862 -1;30494 -1;30545 -1;30986 -1;31046 -1;27473 -1;28340 -1;27819 -1;29\
    010 -1;31387 -1;31433 -1;31744 -1;31798 -1;33099 -1;33141 -1;33208 -1;33286 -1;33565 -1;33\
    643 -1;33721 -1;33812 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06274 R004.1464;18030 R004.1513;18645 R004.1467;19444 R004.1498;19626 R004.1468;22720 R004.151\
    4;22976 R004.1471;23251 R004.1500;23341 R004.1472;24768 R004.1515;25878 R004.1475;26609 R004.1\
    502;26862 R004.1476;30494 R004.1516;30545 R004.1479;30986 R004.1504;31046 R004.1480;27473 R004\
    .1517;28340 R004.1483;27819 R004.1506;29010 R004.1534;31387 R004.1532;31433 R004.1487;31744 R0\
    04.1531;31798 R004.1488;33099 R004.1519;33141 R004.1491;33208 R004.1510;33286 R004.1492;33565 \
    R004.1520;33643 R004.1495;33721 R004.1512;33812 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06270 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (2220521) 67108864, degreeTerms% "06270 1;06273 -\
    1;18444 -1;18721 -1;19517 -1;19739 -1;22720 -1;22976 -1;23251 -1;23341 -1;26068 -1;26290 -1;26\
    989 -1;27077 -1;30494 -1;30545 -1;30986 -1;31046 -1;28452 -1;28562 -1;29104 -1;29236 -1;31387 \
    -1;31433 -1;31744 -1;31798 -1;33320 -1;33358 -1;33421 -1;33499 -1;33565 -1;33643 -1;33721 -1;3\
    3812 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06273 R004.1464;18444 R004.1521;18721 R004.1528;19517 R004.1499;19739 R004.1470;22720 R004.151\
    4;22976 R004.1471;23251 R004.1500;23341 R004.1472;26068 R004.1522;26290 R004.1529;26989 R004.1\
    530;27077 R004.1478;30494 R004.1516;30545 R004.1479;30986 R004.1504;31046 R004.1480;28452 R004\
    .1523;28562 R004.1485;29104 R004.1507;29236 R004.1486;31387 R004.1532;31433 R004.1487;31744 R0\
    04.1531;31798 R004.1488;33320 R004.1524;33358 R004.1493;33421 R004.1511;33499 R004.1494;33565 \
    R004.1520;33643 R004.1495;33721 R004.1512;33812 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06270 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-2384415) 33554432, degreeTerms% "06270 1;06\
    272 -1;21804 -1;22187 -1;24216 -1;24336 -1;24768 -1;25878 -1;26609 -1;26862 -1;26068 -1;26\
    290 -1;26989 -1;27077 -1;30494 -1;30545 -1;30986 -1;31046 -1;32140 -1;32178 -1;32602 -1;32\
    668 -1;33099 -1;33141 -1;33208 -1;33286 -1;33320 -1;33358 -1;33421 -1;33499 -1;33565 -1;33\
    643 -1;33721 -1;33812 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06272 R004.1464;21804 R004.1525;22187 R004.1473;24216 R004.1536;24336 R004.1474;24768 R004.151\
    5;25878 R004.1475;26609 R004.1502;26862 R004.1476;26068 R004.1522;26290 R004.1529;26989 R004.1\
    530;27077 R004.1478;30494 R004.1516;30545 R004.1479;30986 R004.1504;31046 R004.1480;32140 R004\
    .1535;32178 R004.1489;32602 R004.1509;32668 R004.1490;33099 R004.1519;33141 R004.1491;33208 R0\
    04.1510;33286 R004.1492;33320 R004.1524;33358 R004.1493;33421 R004.1511;33499 R004.1494;33565 \
    R004.1520;33643 R004.1495;33721 R004.1512;33812 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06270 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-2880359) 67108864, degreeTerms% "06270 1;0\
    6271 -1;24680 -1;25172 -1;24892 -1;25369 -1;27473 -1;28340 -1;27819 -1;29010 -1;28452 -1;2\
    8562 -1;29104 -1;29236 -1;31387 -1;31433 -1;31744 -1;31798 -1;32140 -1;32178 -1;32602 -1;3\
    2668 -1;33099 -1;33141 -1;33208 -1;33286 -1;33320 -1;33358 -1;33421 -1;33499 -1;33565 -1;3\
    3643 -1;33721 -1;33812 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06271 R004.1464;24680 R004.1527;25172 R004.1481;24892 R004.1505;25369 R004.1533;27473 R004.151\
    7;28340 R004.1483;27819 R004.1506;29010 R004.1534;28452 R004.1523;28562 R004.1485;29104 R004.1\
    507;29236 R004.1486;31387 R004.1532;31433 R004.1487;31744 R004.1531;31798 R004.1488;32140 R004\
    .1535;32178 R004.1489;32602 R004.1509;32668 R004.1490;33099 R004.1519;33141 R004.1491;33208 R0\
    04.1510;33286 R004.1492;33320 R004.1524;33358 R004.1493;33421 R004.1511;33499 R004.1494;33565 \
    R004.1520;33643 R004.1495;33721 R004.1512;33812 R004.1496"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02757 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-4649319) 67108864, degreeTerms% "02757 1;0\
    2760 -1;06283 -1;07773 -1;09730 -1;10618 -1;10325 -1;11106 -1;13543 -1;13918 -1;12544 -1;1\
    2951 -1;12994 -1;13798 -1;14669 -1;14816 -1;14877 -1;15117 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02760 P000.0000;06283 P000.0032;07773 P000.0027;09730 P000.0036;10618 P000.0028;12544 P000.004\
    6;12951 P000.0006;12994 P000.0007;13798 P000.0008;10325 P000.0040;11106 P000.0022;13543 P000.0\
    023;13918 P000.0024;14669 P000.0044;14816 P000.0014;14877 P000.0015;15117 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02757 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-965985) 33554432, degreeTerms% "02757 1;02769 \
    -1;05613 -1;07773 -1;07704 -1;10618 -1;09852 -1;11106 -1;13087 -1;13918 -1;09681 -1;12951 -1;1\
    0700 -1;13798 -1;13579 -1;14816 -1;14019 -1;15117 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02769 P000.0000;05613 P000.0025;07704 P000.0026;07773 P000.0027;10618 P000.0028;09681 P000.000\
    2;10700 P000.0004;12951 P000.0006;13798 P000.0008;09852 P000.0018;13087 P000.0020;11106 P000.0\
    022;13918 P000.0024;13579 P000.0010;14019 P000.0012;14816 P000.0014;15117 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02757 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-9909) 262144, degreeTerms% "02757 1;02764 -1;0\
    5675 -1;09730 -1;07704 -1;10618 -1;10004 -1;13543 -1;13087 -1;13918 -1;07856 -1;12994 -1;1070\
    0 -1;13798 -1;11237 -1;14877 -1;14019 -1;15117 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02764 P000.0000;05675 P000.0029;07704 P000.0026;09730 P000.0036;10618 P000.0028;07856 P000.000\
    3;10700 P000.0004;12994 P000.0007;13798 P000.0008;10004 P000.0019;13087 P000.0020;13543 P000.0\
    023;13918 P000.0024;11237 P000.0011;14019 P000.0012;14877 P000.0015;15117 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02757 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (2760269) 67108864, degreeTerms% "02757 1;02758 \
    -1;08271 -1;10325 -1;09852 -1;11106 -1;10004 -1;13543 -1;13087 -1;13918 -1;10328 -1;14669 -1;1\
    3579 -1;14816 -1;11237 -1;14877 -1;14019 -1;15117 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02758 P000.0000;08271 P000.0017;09852 P000.0018;10004 P000.0019;13087 P000.0020;10325 P000.004\
    0;11106 P000.0022;13543 P000.0023;13918 P000.0024;10328 P000.0034;13579 P000.0010;11237 P000.0\
    011;14019 P000.0012;14669 P000.0044;14816 P000.0014;14877 P000.0015;15117 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02757 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1221459) 33554432, degreeTerms% "02757 1;0\
    2759 -1;06293 -1;12544 -1;09681 -1;12951 -1;07856 -1;12994 -1;10700 -1;13798 -1;10328 -1;1\
    4669 -1;13579 -1;14816 -1;11237 -1;14877 -1;14019 -1;15117 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02759 P000.0000;06293 P000.0001;09681 P000.0002;07856 P000.0003;10700 P000.0004;12544 P000.004\
    6;12951 P000.0006;12994 P000.0007;13798 P000.0008;10328 P000.0034;13579 P000.0010;11237 P000.0\
    011;14019 P000.0012;14669 P000.0044;14816 P000.0014;14877 P000.0015;15117 P000.0016"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07136
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07152


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06277 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-6172403) 67108864, degreeTerms% "06277 1;06\
    283 -1;16560 -1;17332 -1;18648 -1;19628 -1;18718 -1;19738 -1;22977 -1;23342 -1;22188 -1;24\
    339 -1;25882 -1;26865 -1;26286 -1;27076 -1;30546 -1;31047 -1;25173 -1;25383 -1;28341 -1;29\
    026 -1;28561 -1;29235 -1;31434 -1;31799 -1;32179 -1;32669 -1;33142 -1;33287 -1;33357 -1;33\
    500 -1;33644 -1;33813 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06283 R004.1464;16560 R004.1465;17332 R004.1466;18648 R004.1467;19628 R004.1468;18718 R004.152\
    8;19738 R004.1470;22977 R004.1471;23342 R004.1472;22188 R004.1473;24339 R004.1474;25882 R004.1\
    475;26865 R004.1476;26286 R004.1529;27076 R004.1478;30546 R004.1479;31047 R004.1480;25173 R004\
    .1481;25383 R004.1533;28341 R004.1483;29026 R004.1534;28561 R004.1485;29235 R004.1486;31434 R0\
    04.1487;31799 R004.1488;32179 R004.1489;32669 R004.1490;33142 R004.1491;33287 R004.1492;33357 \
    R004.1493;33500 R004.1494;33644 R004.1495;33813 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06277 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (171257) 33554432, degreeTerms% "06277 1;0628\
    2 -1;16945 -1;17332 -1;19445 -1;19628 -1;19516 -1;19738 -1;23252 -1;23342 -1;24217 -1;2433\
    9 -1;26612 -1;26865 -1;26986 -1;27076 -1;30987 -1;31047 -1;24907 -1;25383 -1;27836 -1;2902\
    6 -1;29103 -1;29235 -1;31745 -1;31799 -1;32603 -1;32669 -1;33209 -1;33287 -1;33422 -1;3350\
    0 -1;33722 -1;33813 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06282 R004.1464;16945 R004.1497;17332 R004.1466;19445 R004.1498;19628 R004.1468;19516 R004.149\
    9;19738 R004.1470;23252 R004.1500;23342 R004.1472;24217 R004.1536;24339 R004.1474;26612 R004.1\
    502;26865 R004.1476;26986 R004.1530;27076 R004.1478;30987 R004.1504;31047 R004.1480;24907 R004\
    .1505;25383 R004.1533;27836 R004.1506;29026 R004.1534;29103 R004.1507;29235 R004.1486;31745 R0\
    04.1531;31799 R004.1488;32603 R004.1509;32669 R004.1490;33209 R004.1510;33287 R004.1492;33422 \
    R004.1511;33500 R004.1494;33722 R004.1512;33813 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06277 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2976051) 67108864, degreeTerms% "06277 1;06\
    281 -1;18048 -1;18648 -1;19445 -1;19628 -1;22721 -1;22977 -1;23252 -1;23342 -1;24790 -1;25\
    882 -1;26612 -1;26865 -1;30495 -1;30546 -1;30987 -1;31047 -1;27503 -1;28341 -1;27836 -1;29\
    026 -1;31388 -1;31434 -1;31745 -1;31799 -1;33100 -1;33142 -1;33209 -1;33287 -1;33566 -1;33\
    644 -1;33722 -1;33813 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06281 R004.1464;18048 R004.1513;18648 R004.1467;19445 R004.1498;19628 R004.1468;22721 R004.151\
    4;22977 R004.1471;23252 R004.1500;23342 R004.1472;24790 R004.1515;25882 R004.1475;26612 R004.1\
    502;26865 R004.1476;30495 R004.1516;30546 R004.1479;30987 R004.1504;31047 R004.1480;27503 R004\
    .1517;28341 R004.1483;27836 R004.1506;29026 R004.1534;31388 R004.1532;31434 R004.1487;31745 R0\
    04.1531;31799 R004.1488;33100 R004.1519;33142 R004.1491;33209 R004.1510;33287 R004.1492;33566 \
    R004.1520;33644 R004.1495;33722 R004.1512;33813 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06277 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1224365) 16777216, degreeTerms% "06277 1;06\
    280 -1;18441 -1;18718 -1;19516 -1;19738 -1;22721 -1;22977 -1;23252 -1;23342 -1;26064 -1;26\
    286 -1;26986 -1;27076 -1;30495 -1;30546 -1;30987 -1;31047 -1;28451 -1;28561 -1;29103 -1;29\
    235 -1;31388 -1;31434 -1;31745 -1;31799 -1;33319 -1;33357 -1;33422 -1;33500 -1;33566 -1;33\
    644 -1;33722 -1;33813 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06280 R004.1464;18441 R004.1521;18718 R004.1528;19516 R004.1499;19738 R004.1470;22721 R004.151\
    4;22977 R004.1471;23252 R004.1500;23342 R004.1472;26064 R004.1522;26286 R004.1529;26986 R004.1\
    530;27076 R004.1478;30495 R004.1516;30546 R004.1479;30987 R004.1504;31047 R004.1480;28451 R004\
    .1523;28561 R004.1485;29103 R004.1507;29235 R004.1486;31388 R004.1532;31434 R004.1487;31745 R0\
    04.1531;31799 R004.1488;33319 R004.1524;33357 R004.1493;33422 R004.1511;33500 R004.1494;33566 \
    R004.1520;33644 R004.1495;33722 R004.1512;33813 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06277 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-3754001) 67108864, degreeTerms% "06277 1;06\
    279 -1;21805 -1;22188 -1;24217 -1;24339 -1;24790 -1;25882 -1;26612 -1;26865 -1;26064 -1;26\
    286 -1;26986 -1;27076 -1;30495 -1;30546 -1;30987 -1;31047 -1;32141 -1;32179 -1;32603 -1;32\
    669 -1;33100 -1;33142 -1;33209 -1;33287 -1;33319 -1;33357 -1;33422 -1;33500 -1;33566 -1;33\
    644 -1;33722 -1;33813 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06279 R004.1464;21805 R004.1525;22188 R004.1473;24217 R004.1536;24339 R004.1474;24790 R004.151\
    5;25882 R004.1475;26612 R004.1502;26865 R004.1476;26064 R004.1522;26286 R004.1529;26986 R004.1\
    530;27076 R004.1478;30495 R004.1516;30546 R004.1479;30987 R004.1504;31047 R004.1480;32141 R004\
    .1526;32179 R004.1489;32603 R004.1509;32669 R004.1490;33100 R004.1519;33142 R004.1491;33209 R0\
    04.1510;33287 R004.1492;33319 R004.1524;33357 R004.1493;33422 R004.1511;33500 R004.1494;33566 \
    R004.1520;33644 R004.1495;33722 R004.1512;33813 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06277 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-2610595) 67108864, degreeTerms% "06277 1;06\
    278 -1;24687 -1;25173 -1;24907 -1;25383 -1;27503 -1;28341 -1;27836 -1;29026 -1;28451 -1;28\
    561 -1;29103 -1;29235 -1;31388 -1;31434 -1;31745 -1;31799 -1;32141 -1;32179 -1;32603 -1;32\
    669 -1;33100 -1;33142 -1;33209 -1;33287 -1;33319 -1;33357 -1;33422 -1;33500 -1;33566 -1;33\
    644 -1;33722 -1;33813 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06278 R004.1464;24687 R004.1527;25173 R004.1481;24907 R004.1505;25383 R004.1533;27503 R004.151\
    7;28341 R004.1483;27836 R004.1506;29026 R004.1534;28451 R004.1523;28561 R004.1485;29103 R004.1\
    507;29235 R004.1486;31388 R004.1532;31434 R004.1487;31745 R004.1531;31799 R004.1488;32141 R004\
    .1526;32179 R004.1489;32603 R004.1509;32669 R004.1490;33100 R004.1519;33142 R004.1491;33209 R0\
    04.1510;33287 R004.1492;33319 R004.1524;33357 R004.1493;33422 R004.1511;33500 R004.1494;33566 \
    R004.1520;33644 R004.1495;33722 R004.1512;33813 R004.1496"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02702 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-302149) 67108864, degreeTerms% "02702 1;02705 -\
    1;06290 -1;07806 -1;09723 -1;10576 -1;10353 -1;11187 -1;13577 -1;13950 -1;12526 -1;12912 -1;12\
    975 -1;13765 -1;14662 -1;14848 -1;14863 -1;15098 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02705 P000.0000;06290 P000.0032;07806 P000.0027;09723 P000.0030;10576 P000.0028;12526 P000.004\
    3;12912 P000.0006;12975 P000.0007;13765 P000.0008;10353 P000.0040;11187 P000.0022;13577 P000.0\
    023;13950 P000.0024;14662 P000.0013;14848 P000.0014;14863 P000.0015;15098 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02702 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1386047) 33554432, degreeTerms% "02702 1;02714 \
    -1;05578 -1;07806 -1;07675 -1;10576 -1;09943 -1;11187 -1;13119 -1;13950 -1;09641 -1;12912 -1;1\
    0651 -1;13765 -1;13473 -1;14848 -1;13979 -1;15098 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02714 P000.0000;05578 P000.0025;07675 P000.0026;07806 P000.0027;10576 P000.0028;09641 P000.000\
    2;10651 P000.0004;12912 P000.0006;13765 P000.0008;09943 P000.0018;13119 P000.0020;11187 P000.0\
    022;13950 P000.0024;13473 P000.0010;13979 P000.0012;14848 P000.0014;15098 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02702 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (293175) 67108864, degreeTerms% "02702 1;0270\
    9 -1;05661 -1;09723 -1;07675 -1;10576 -1;10039 -1;13577 -1;13119 -1;13950 -1;07830 -1;1297\
    5 -1;10651 -1;13765 -1;11210 -1;14863 -1;13979 -1;15098 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02709 P000.0000;05661 P000.0029;07675 P000.0026;09723 P000.0030;10576 P000.0028;07830 P000.000\
    3;10651 P000.0004;12975 P000.0007;13765 P000.0008;10039 P000.0019;13119 P000.0020;13577 P000.0\
    023;13950 P000.0024;11210 P000.0011;13979 P000.0012;14863 P000.0015;15098 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02702 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-888023) 33554432, degreeTerms% "02702 1;02703 -\
    1;08329 -1;10353 -1;09943 -1;11187 -1;10039 -1;13577 -1;13119 -1;13950 -1;10283 -1;14662 -1;13\
    473 -1;14848 -1;11210 -1;14863 -1;13979 -1;15098 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02703 P000.0000;08329 P000.0017;09943 P000.0018;10039 P000.0019;13119 P000.0020;10353 P000.004\
    0;11187 P000.0022;13577 P000.0023;13950 P000.0024;10283 P000.0034;13473 P000.0010;11210 P000.0\
    011;13979 P000.0012;14662 P000.0013;14848 P000.0014;14863 P000.0015;15098 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02702 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (2371017) 67108864, degreeTerms% "02702 1;02704 \
    -1;06216 -1;12526 -1;09641 -1;12912 -1;07830 -1;12975 -1;10651 -1;13765 -1;10283 -1;14662 -1;1\
    3473 -1;14848 -1;11210 -1;14863 -1;13979 -1;15098 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02704 P000.0000;06216 P000.0001;09641 P000.0002;07830 P000.0003;10651 P000.0004;12526 P000.004\
    3;12912 P000.0006;12975 P000.0007;13765 P000.0008;10283 P000.0034;13473 P000.0010;11210 P000.0\
    011;13979 P000.0012;14662 P000.0013;14848 P000.0014;14863 P000.0015;15098 P000.0016"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06284 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-5270583) 67108864, degreeTerms% "06284 1;0\
    6290 -1;16561 -1;17333 -1;18649 -1;19629 -1;18722 -1;19740 -1;22978 -1;23343 -1;22185 -1;2\
    4337 -1;25881 -1;26864 -1;26289 -1;27078 -1;30547 -1;31048 -1;25174 -1;25387 -1;28342 -1;2\
    9031 -1;28563 -1;29237 -1;31435 -1;31800 -1;32180 -1;32670 -1;33143 -1;33288 -1;33359 -1;3\
    3501 -1;33645 -1;33814 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06290 R004.1464;16561 R004.1465;17333 R004.1466;18649 R004.1467;19629 R004.1468;18722 R004.152\
    8;19740 R004.1470;22978 R004.1471;23343 R004.1472;22185 R004.1473;24337 R004.1474;25881 R004.1\
    475;26864 R004.1476;26289 R004.1529;27078 R004.1478;30547 R004.1479;31048 R004.1480;25174 R004\
    .1481;25387 R004.1482;28342 R004.1483;29031 R004.1484;28563 R004.1485;29237 R004.1486;31435 R0\
    04.1487;31800 R004.1488;32180 R004.1489;32670 R004.1490;33143 R004.1491;33288 R004.1492;33359 \
    R004.1493;33501 R004.1494;33645 R004.1495;33814 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06284 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (1857949) 67108864, degreeTerms% "06284 1;06\
    289 -1;16951 -1;17333 -1;19446 -1;19629 -1;19519 -1;19740 -1;23253 -1;23343 -1;24215 -1;24\
    337 -1;26611 -1;26864 -1;26988 -1;27078 -1;30988 -1;31048 -1;24913 -1;25387 -1;27843 -1;29\
    031 -1;29105 -1;29237 -1;31746 -1;31800 -1;32604 -1;32670 -1;33210 -1;33288 -1;33423 -1;33\
    501 -1;33723 -1;33814 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06289 R004.1464;16951 R004.1497;17333 R004.1466;19446 R004.1498;19629 R004.1468;19519 R004.149\
    9;19740 R004.1470;23253 R004.1500;23343 R004.1472;24215 R004.1536;24337 R004.1474;26611 R004.1\
    502;26864 R004.1476;26988 R004.1530;27078 R004.1478;30988 R004.1504;31048 R004.1480;24913 R004\
    .1505;25387 R004.1482;27843 R004.1506;29031 R004.1484;29105 R004.1507;29237 R004.1486;31746 R0\
    04.1531;31800 R004.1488;32604 R004.1509;32670 R004.1490;33210 R004.1510;33288 R004.1492;33423 \
    R004.1511;33501 R004.1494;33723 R004.1512;33814 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06284 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-519545) 67108864, degreeTerms% "06284 1;06\
    288 -1;18047 -1;18649 -1;19446 -1;19629 -1;22722 -1;22978 -1;23253 -1;23343 -1;24787 -1;25\
    881 -1;26611 -1;26864 -1;30496 -1;30547 -1;30988 -1;31048 -1;27499 -1;28342 -1;27843 -1;29\
    031 -1;31389 -1;31435 -1;31746 -1;31800 -1;33101 -1;33143 -1;33210 -1;33288 -1;33567 -1;33\
    645 -1;33723 -1;33814 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06288 R004.1464;18047 R004.1513;18649 R004.1467;19446 R004.1498;19629 R004.1468;22722 R004.151\
    4;22978 R004.1471;23253 R004.1500;23343 R004.1472;24787 R004.1515;25881 R004.1475;26611 R004.1\
    502;26864 R004.1476;30496 R004.1516;30547 R004.1479;30988 R004.1504;31048 R004.1480;27499 R004\
    .1517;28342 R004.1483;27843 R004.1506;29031 R004.1484;31389 R004.1532;31435 R004.1487;31746 R0\
    04.1531;31800 R004.1488;33101 R004.1519;33143 R004.1491;33210 R004.1510;33288 R004.1492;33567 \
    R004.1520;33645 R004.1495;33723 R004.1512;33814 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06284 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (447575) 67108864, degreeTerms% "06284 1;06287 -\
    1;18445 -1;18722 -1;19519 -1;19740 -1;22722 -1;22978 -1;23253 -1;23343 -1;26067 -1;26289 -1;26\
    988 -1;27078 -1;30496 -1;30547 -1;30988 -1;31048 -1;28453 -1;28563 -1;29105 -1;29237 -1;31389 \
    -1;31435 -1;31746 -1;31800 -1;33321 -1;33359 -1;33423 -1;33501 -1;33567 -1;33645 -1;33723 -1;3\
    3814 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06287 R004.1464;18445 R004.1521;18722 R004.1528;19519 R004.1499;19740 R004.1470;22722 R004.151\
    4;22978 R004.1471;23253 R004.1500;23343 R004.1472;26067 R004.1522;26289 R004.1529;26988 R004.1\
    530;27078 R004.1478;30496 R004.1516;30547 R004.1479;30988 R004.1504;31048 R004.1480;28453 R004\
    .1523;28563 R004.1485;29105 R004.1507;29237 R004.1486;31389 R004.1532;31435 R004.1487;31746 R0\
    04.1531;31800 R004.1488;33321 R004.1524;33359 R004.1493;33423 R004.1511;33501 R004.1494;33567 \
    R004.1520;33645 R004.1495;33723 R004.1512;33814 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06284 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-2049215) 67108864, degreeTerms% "06284 1;0\
    6286 -1;21802 -1;22185 -1;24215 -1;24337 -1;24787 -1;25881 -1;26611 -1;26864 -1;26067 -1;2\
    6289 -1;26988 -1;27078 -1;30496 -1;30547 -1;30988 -1;31048 -1;32129 -1;32180 -1;32604 -1;3\
    2670 -1;33101 -1;33143 -1;33210 -1;33288 -1;33321 -1;33359 -1;33423 -1;33501 -1;33567 -1;3\
    3645 -1;33723 -1;33814 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06286 R004.1464;21802 R004.1537;22185 R004.1473;24215 R004.1536;24337 R004.1474;24787 R004.151\
    5;25881 R004.1475;26611 R004.1502;26864 R004.1476;26067 R004.1522;26289 R004.1529;26988 R004.1\
    530;27078 R004.1478;30496 R004.1516;30547 R004.1479;30988 R004.1504;31048 R004.1480;32129 R004\
    .1535;32180 R004.1489;32604 R004.1509;32670 R004.1490;33101 R004.1519;33143 R004.1491;33210 R0\
    04.1510;33288 R004.1492;33321 R004.1524;33359 R004.1493;33423 R004.1511;33501 R004.1494;33567 \
    R004.1520;33645 R004.1495;33723 R004.1512;33814 R004.1496"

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

end EN.Certificate.ReplayDegreeRows.Rows07152
end
end
