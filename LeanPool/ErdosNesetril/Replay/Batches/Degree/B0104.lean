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
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.R004
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreePattern
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedTerms
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMasks
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part006
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008

public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size6Mask00758
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P032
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
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum3
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum4
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts2Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import LeanPool.ErdosNesetril.Replay.Keys.P001
public import LeanPool.ErdosNesetril.Replay.Keys.P002
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.R000
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Replay.Keys.P003
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P007

public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P054

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section

/- ENReplay.Batches.Degree.B0104 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows06656


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05974 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (1144443) 33554432, degreeTerms% "05974 1;05978 -\
    1;16739 -1;17279 -1;19381 -2;19515 -2;23200 -1;23250 -1;24147 -1;24270 -1;26498 -2;26729 -2;30\
    866 -1;30901 -1;24556 -1;25183 -1;27541 -2;28353 -2;31628 -1;31660 -1;32072 -1;32113 -1;32245 \
    -2;32311 -2;32451 -1;32509 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05978 R004.1301;16739 R004.1334;17279 R004.1303;19381 R004.1335;19515 R004.1305;19381 R004.133\
    6;19515 R004.1307;23200 R004.1337;23250 R004.1309;24147 R004.1338;24270 R004.1311;26498 R004.1\
    339;26729 R004.1313;26498 R004.1340;26729 R004.1315;30866 R004.1341;30901 R004.1317;24556 R004\
    .1342;25183 R004.1319;27541 R004.1343;28353 R004.1321;27541 R004.1344;28353 R004.1323;31628 R0\
    04.1365;31660 R004.1325;32072 R004.1346;32113 R004.1327;32245 R004.1347;32311 R004.1329;32245 \
    R004.1348;32311 R004.1331;32451 R004.1349;32509 R004.1333"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05974 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-175197) 67108864, degreeTerms% "05974 1;05977 -\
    1;18010 -1;18614 -1;19381 -1;19515 -1;22655 -1;22893 -1;23200 -1;23250 -1;24699 -1;25840 -1;26\
    498 -1;26729 -1;30398 -1;30426 -1;30866 -1;30901 -1;27416 -1;28266 -1;27541 -1;28353 -1;31293 \
    -1;31319 -1;31628 -1;31660 -1;32144 -1;32190 -1;32245 -1;32311 -1;32355 -1;32403 -1;32451 -1;3\
    2509 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05977 R004.1350;18010 R004.1351;18614 R004.1304;19381 R004.1335;19515 R004.1305;22655 R004.135\
    2;22893 R004.1308;23200 R004.1337;23250 R004.1309;24699 R004.1353;25840 R004.1312;26498 R004.1\
    339;26729 R004.1313;30398 R004.1354;30426 R004.1316;30866 R004.1341;30901 R004.1317;27416 R004\
    .1355;28266 R004.1320;27541 R004.1343;28353 R004.1321;31293 R004.1366;31319 R004.1324;31628 R0\
    04.1365;31660 R004.1325;32144 R004.1357;32190 R004.1328;32245 R004.1347;32311 R004.1329;32355 \
    R004.1358;32403 R004.1332;32451 R004.1349;32509 R004.1333"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-175197) 67108864, degreeTerms% "05974 1;05977 -\
    1;18010 -1;18614 -1;19381 -1;19515 -1;22655 -1;22893 -1;23200 -1;23250 -1;24699 -1;25840 -1;26\
    498 -1;26729 -1;30398 -1;30426 -1;30866 -1;30901 -1;27416 -1;28266 -1;27541 -1;28353 -1;31293 \
    -1;31319 -1;31628 -1;31660 -1;32144 -1;32190 -1;32245 -1;32311 -1;32355 -1;32403 -1;32451 -1;3\
    2509 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05974 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (252261) 16777216, degreeTerms% "05974 1;0597\
    6 -1;21624 -1;22052 -1;24147 -1;24270 -1;24699 -2;25840 -2;26498 -2;26729 -2;30398 -1;3042\
    6 -1;30866 -1;30901 -1;23489 -1;32039 -1;32072 -1;32113 -1;32144 -2;32190 -2;32245 -2;3231\
    1 -2;32355 -1;32403 -1;32451 -1;32509 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05976 R004.1301;21624 R004.1359;22052 R004.1310;24147 R004.1338;24270 R004.1311;24699 R004.135\
    3;25840 R004.1312;26498 R004.1339;26729 R004.1313;24699 R004.1360;25840 R004.1314;26498 R004.1\
    340;26729 R004.1315;30398 R004.1354;30426 R004.1316;30866 R004.1341;30901 R004.1317;23489 R004\
    .1361;32039 R004.1326;32072 R004.1346;32113 R004.1327;32144 R004.1357;32190 R004.1328;32245 R0\
    04.1347;32311 R004.1329;32144 R004.1362;32190 R004.1330;32245 R004.1348;32311 R004.1331;32355 \
    R004.1358;32403 R004.1332;32451 R004.1349;32509 R004.1333"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05974 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-4323065) 67108864, degreeTerms% "05974 1;05975 \
    -1;22031 -1;25127 -1;24556 -1;25183 -1;27416 -2;28266 -2;27541 -2;28353 -2;31293 -1;31319 -1;3\
    1628 -1;31660 -1;23489 -1;32039 -1;32072 -1;32113 -1;32144 -2;32190 -2;32245 -2;32311 -2;3235\
    5 -1;32403 -1;32451 -1;32509 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05975 R004.1301;22031 R004.1363;25127 R004.1318;24556 R004.1342;25183 R004.1319;27416 R004.135\
    5;28266 R004.1320;27541 R004.1343;28353 R004.1321;27416 R004.1364;28266 R004.1322;27541 R004.1\
    344;28353 R004.1323;31293 R004.1366;31319 R004.1324;31628 R004.1365;31660 R004.1325;23489 R004\
    .1361;32039 R004.1326;32072 R004.1346;32113 R004.1327;32144 R004.1357;32190 R004.1328;32245 R0\
    04.1347;32311 R004.1329;32144 R004.1362;32190 R004.1330;32245 R004.1348;32311 R004.1331;32355 \
    R004.1358;32403 R004.1332;32451 R004.1349;32509 R004.1333"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01918 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-2207265) 16777216, degreeTerms% "01918 1;01919 \
    -1;05986 -1;07238 -1;09531 -1;09852 -1;09597 -1;09978 -1;12778 -1;13087 -1;12311 -1;12367 -1;1\
    2540 -1;12641 -1;12583 -1;12730 -1;12992 -1;13351 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01919 P002.0921;05986 P002.0951;12311 P002.0955;07238 P002.0942;12367 P002.0931;09531 P003.096\
    0;12540 P003.0963;09852 P002.0943;12641 P002.0933;09597 P002.0952;12583 P002.0954;09978 P002.0\
    944;12730 P002.0935;12778 P002.0950;12992 P002.0936;13087 P002.0945;13351 P002.0937"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01918 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1207409) 16777216, degreeTerms% "01918 1;01928 \
    -1;04804 -1;07238 -1;07125 -1;09852 -1;07185 -1;09978 -1;11971 -1;13087 -1;06144 -1;12367 -1;0\
    8769 -1;12641 -1;08783 -1;12730 -1;12073 -1;13351 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01928 P002.0921;04804 P002.0938;06144 P002.0923;07125 P002.0939;08769 P002.0925;07185 P002.094\
    0;08783 P002.0927;11971 P002.0941;12073 P002.0929;07238 P002.0942;12367 P002.0931;09852 P002.0\
    943;12641 P002.0933;09978 P002.0944;12730 P002.0935;13087 P002.0945;13351 P002.0937"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01918 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2790515) 67108864, degreeTerms% "01918 1;01924 \
    -1;05096 -1;09531 -1;07125 -1;09852 -1;08583 -1;12778 -1;11971 -1;13087 -1;06306 -1;12540 -1;0\
    8769 -1;12641 -1;09136 -1;12992 -1;12073 -1;13351 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01924 P002.0921;05096 P002.0947;06306 P002.0924;07125 P002.0939;08769 P002.0925;08583 P002.094\
    8;09136 P002.0928;11971 P002.0941;12073 P002.0929;09531 P003.0960;12540 P003.0963;09852 P002.0\
    943;12641 P002.0933;12778 P002.0950;12992 P002.0936;13087 P002.0945;13351 P002.0937"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01918 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-3997651) 67108864, degreeTerms% "01918 1;01921 \
    -1;05201 -1;09597 -1;07185 -1;09978 -1;08583 -1;12778 -1;11971 -1;13087 -1;06327 -1;12583 -1;0\
    8783 -1;12730 -1;09136 -1;12992 -1;12073 -1;13351 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01921 P002.0921;05201 P002.0956;06327 P002.0926;07185 P002.0940;08783 P002.0927;08583 P002.094\
    8;09136 P002.0928;11971 P002.0941;12073 P002.0929;09597 P002.0952;12583 P002.0954;09978 P002.0\
    944;12730 P002.0935;12778 P002.0950;12992 P002.0936;13087 P002.0945;13351 P002.0937"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01918 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-7078917) 67108864, degreeTerms% "01918 1;01933 \
    -1;04527 -1;12311 -1;06144 -1;12367 -1;06306 -1;12540 -1;08769 -1;12641 -1;06327 -1;12583 -1;0\
    8783 -1;12730 -1;09136 -1;12992 -1;12073 -1;13351 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01933 P002.0921;04527 P002.0922;06144 P002.0923;06306 P002.0924;08769 P002.0925;06327 P002.092\
    6;08783 P002.0927;09136 P002.0928;12073 P002.0929;12311 P002.0955;12367 P002.0931;12540 P003.0\
    963;12641 P002.0933;12583 P002.0954;12730 P002.0935;12992 P002.0936;13351 P002.0937"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05980 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-884611) 67108864, degreeTerms% "05980 1;05\
    986 -1;16512 -1;17280 -1;18615 -1;19516 -1;18618 -1;19518 -1;22894 -1;23252 -1;22055 -1;24\
    271 -1;25841 -1;26730 -1;25845 -1;26733 -1;30429 -1;30905 -1;25129 -1;25161 -1;28261 -1;28\
    318 -1;28268 -1;28335 -1;31322 -1;31664 -1;32042 -1;32114 -1;32191 -1;32312 -1;32192 -1;32\
    313 -1;32404 -1;32510 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05986 R004.1301;16512 R004.1302;17280 R004.1303;18615 R004.1304;19516 R004.1305;18618 R004.130\
    6;19518 R004.1307;22894 R004.1308;23252 R004.1309;22055 R004.1310;24271 R004.1311;25841 R004.1\
    312;26730 R004.1313;25845 R004.1314;26733 R004.1315;30429 R004.1316;30905 R004.1317;25129 R004\
    .1367;25161 R004.1319;28261 R004.1368;28318 R004.1321;28268 R004.1369;28335 R004.1323;31322 R0\
    04.1324;31664 R004.1325;32042 R004.1326;32114 R004.1327;32191 R004.1328;32312 R004.1329;32192 \
    R004.1330;32313 R004.1331;32404 R004.1332;32510 R004.1333"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05980 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-91777) 4194304, degreeTerms% "05980 1;0598\
    5 -1;16726 -1;17280 -1;19382 -1;19516 -1;19383 -1;19518 -1;23201 -1;23252 -1;24149 -1;2427\
    1 -1;26499 -1;26730 -1;26502 -1;26733 -1;30868 -1;30905 -1;24547 -1;25161 -1;27515 -1;2831\
    8 -1;27530 -1;28335 -1;31632 -1;31664 -1;32073 -1;32114 -1;32246 -1;32312 -1;32247 -1;3231\
    3 -1;32452 -1;32510 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05985 R004.1301;16726 R004.1334;17280 R004.1303;19382 R004.1335;19516 R004.1305;19383 R004.133\
    6;19518 R004.1307;23201 R004.1337;23252 R004.1309;24149 R004.1338;24271 R004.1311;26499 R004.1\
    339;26730 R004.1313;26502 R004.1340;26733 R004.1315;30868 R004.1341;30905 R004.1317;24547 R004\
    .1342;25161 R004.1319;27515 R004.1343;28318 R004.1321;27530 R004.1344;28335 R004.1323;31632 R0\
    04.1345;31664 R004.1325;32073 R004.1346;32114 R004.1327;32246 R004.1347;32312 R004.1329;32247 \
    R004.1348;32313 R004.1331;32452 R004.1349;32510 R004.1333"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05980 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-168163) 8388608, degreeTerms% "05980 1;05984 -\
    1;17994 -1;18615 -1;19382 -1;19516 -1;22656 -1;22894 -1;23201 -1;23252 -1;24678 -1;25841 -1;26\
    499 -1;26730 -1;30399 -1;30429 -1;30868 -1;30905 -1;27402 -1;28261 -1;27515 -1;28318 -1;31296 \
    -1;31322 -1;31632 -1;31664 -1;32145 -1;32191 -1;32246 -1;32312 -1;32356 -1;32404 -1;32452 -1;3\
    2510 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05984 R004.1301;17994 R004.1351;18615 R004.1304;19382 R004.1335;19516 R004.1305;22656 R004.135\
    2;22894 R004.1308;23201 R004.1337;23252 R004.1309;24678 R004.1353;25841 R004.1312;26499 R004.1\
    339;26730 R004.1313;30399 R004.1354;30429 R004.1316;30868 R004.1341;30905 R004.1317;27402 R004\
    .1355;28261 R004.1368;27515 R004.1343;28318 R004.1321;31296 R004.1356;31322 R004.1324;31632 R0\
    04.1345;31664 R004.1325;32145 R004.1357;32191 R004.1328;32246 R004.1347;32312 R004.1329;32356 \
    R004.1358;32404 R004.1332;32452 R004.1349;32510 R004.1333"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05980 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1531189) 33554432, degreeTerms% "05980 1;0\
    5983 -1;18012 -1;18618 -1;19383 -1;19518 -1;22656 -1;22894 -1;23201 -1;23252 -1;24700 -1;2\
    5845 -1;26502 -1;26733 -1;30399 -1;30429 -1;30868 -1;30905 -1;27413 -1;28268 -1;27530 -1;2\
    8335 -1;31296 -1;31322 -1;31632 -1;31664 -1;32147 -1;32192 -1;32247 -1;32313 -1;32356 -1;3\
    2404 -1;32452 -1;32510 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05983 R004.1301;18012 R004.1370;18618 R004.1306;19383 R004.1336;19518 R004.1307;22656 R004.135\
    2;22894 R004.1308;23201 R004.1337;23252 R004.1309;24700 R004.1360;25845 R004.1314;26502 R004.1\
    340;26733 R004.1315;30399 R004.1354;30429 R004.1316;30868 R004.1341;30905 R004.1317;27413 R004\
    .1364;28268 R004.1369;27530 R004.1344;28335 R004.1323;31296 R004.1356;31322 R004.1324;31632 R0\
    04.1345;31664 R004.1325;32147 R004.1362;32192 R004.1330;32247 R004.1348;32313 R004.1331;32356 \
    R004.1358;32404 R004.1332;32452 R004.1349;32510 R004.1333"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05980 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (1470885) 67108864, degreeTerms% "05980 1;05\
    982 -1;21625 -1;22055 -1;24149 -1;24271 -1;24678 -1;25841 -1;26499 -1;26730 -1;24700 -1;25\
    845 -1;26502 -1;26733 -1;30399 -1;30429 -1;30868 -1;30905 -1;23491 -1;32042 -1;32073 -1;32\
    114 -1;32145 -1;32191 -1;32246 -1;32312 -1;32147 -1;32192 -1;32247 -1;32313 -1;32356 -1;32\
    404 -1;32452 -1;32510 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05982 R004.1301;21625 R004.1359;22055 R004.1310;24149 R004.1338;24271 R004.1311;24678 R004.135\
    3;25841 R004.1312;26499 R004.1339;26730 R004.1313;24700 R004.1360;25845 R004.1314;26502 R004.1\
    340;26733 R004.1315;30399 R004.1354;30429 R004.1316;30868 R004.1341;30905 R004.1317;23491 R004\
    .1361;32042 R004.1326;32073 R004.1346;32114 R004.1327;32145 R004.1357;32191 R004.1328;32246 R0\
    04.1347;32312 R004.1329;32147 R004.1362;32192 R004.1330;32247 R004.1348;32313 R004.1331;32356 \
    R004.1358;32404 R004.1332;32452 R004.1349;32510 R004.1333"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05980 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-828065) 33554432, degreeTerms% "05980 1;05\
    981 -1;22044 -1;25129 -1;24547 -1;25161 -1;27402 -1;28261 -1;27515 -1;28318 -1;27413 -1;28\
    268 -1;27530 -1;28335 -1;31296 -1;31322 -1;31632 -1;31664 -1;23491 -1;32042 -1;32073 -1;32\
    114 -1;32145 -1;32191 -1;32246 -1;32312 -1;32147 -1;32192 -1;32247 -1;32313 -1;32356 -1;32\
    404 -1;32452 -1;32510 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05981 R004.1301;22044 R004.1363;25129 R004.1367;24547 R004.1342;25161 R004.1319;27402 R004.135\
    5;28261 R004.1368;27515 R004.1343;28318 R004.1321;27413 R004.1364;28268 R004.1369;27530 R004.1\
    344;28335 R004.1323;31296 R004.1356;31322 R004.1324;31632 R004.1345;31664 R004.1325;23491 R004\
    .1361;32042 R004.1326;32073 R004.1346;32114 R004.1327;32145 R004.1357;32191 R004.1328;32246 R0\
    04.1347;32312 R004.1329;32147 R004.1362;32192 R004.1330;32247 R004.1348;32313 R004.1331;32356 \
    R004.1358;32404 R004.1332;32452 R004.1349;32510 R004.1333"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06656
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06672


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01849 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-51879) 1048576, degreeTerms% "01849 1;01850 -1;\
    05992 -1;07261 -1;09571 -2;09943 -2;12810 -1;13119 -1;12296 -1;12397 -1;12550 -2;12705 -2;1296\
    7 -1;13326 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01850 P002.0921;05992 P002.0951;12296 P002.0930;07261 P002.0942;12397 P002.0931;09571 P002.094\
    9;12550 P002.0953;09943 P002.0943;12705 P002.0933;09571 P002.0952;12550 P002.0954;09943 P002.0\
    944;12705 P002.0935;12810 P002.0950;12967 P002.0936;13119 P002.0945;13326 P002.0937"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01849 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-3563663) 67108864, degreeTerms% "01849 1;01856 \
    -1;04772 -1;07261 -1;07151 -2;09943 -2;11949 -1;13119 -1;06082 -1;12397 -1;08671 -2;12705 -2;1\
    2031 -1;13326 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01856 P002.0921;04772 P002.0938;06082 P002.0923;07151 P002.0939;08671 P002.0925;07151 P002.094\
    0;08671 P002.0927;11949 P002.0941;12031 P002.0929;07261 P002.0942;12397 P002.0931;09943 P002.0\
    943;12705 P002.0933;09943 P002.0944;12705 P002.0935;13119 P002.0945;13326 P002.0937"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01849 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (443473) 67108864, degreeTerms% "01849 1;0185\
    2 -1;05180 -1;09571 -1;07151 -1;09943 -1;08545 -1;12810 -1;11949 -1;13119 -1;06222 -1;1255\
    0 -1;08671 -1;12705 -1;09100 -1;12967 -1;12031 -1;13326 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01852 P002.0946;05180 P002.0947;06222 P002.0924;07151 P002.0939;08671 P002.0925;08545 P002.094\
    8;09100 P002.0928;11949 P002.0941;12031 P002.0929;09571 P002.0949;12550 P002.0953;09943 P002.0\
    943;12705 P002.0933;12810 P002.0950;12967 P002.0936;13119 P002.0945;13326 P002.0937"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (443473) 67108864, degreeTerms% "01849 1;0185\
    2 -1;05180 -1;09571 -1;07151 -1;09943 -1;08545 -1;12810 -1;11949 -1;13119 -1;06222 -1;1255\
    0 -1;08671 -1;12705 -1;09100 -1;12967 -1;12031 -1;13326 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01849 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-195873) 67108864, degreeTerms% "01849 1;01860 -\
    1;04499 -1;12296 -1;06082 -1;12397 -1;06222 -2;12550 -2;08671 -2;12705 -2;09100 -1;12967 -1;12\
    031 -1;13326 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01860 P002.0921;04499 P002.0922;06082 P002.0923;06222 P002.0924;08671 P002.0925;06222 P002.092\
    6;08671 P002.0927;09100 P002.0928;12031 P002.0929;12296 P002.0930;12397 P002.0931;12550 P002.0\
    953;12705 P002.0933;12550 P002.0954;12705 P002.0935;12967 P002.0936;13326 P002.0937"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05987 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (640105) 67108864, degreeTerms% "05987 1;0599\
    2 -1;16513 -1;17281 -1;18619 -2;19519 -2;22895 -1;23253 -1;22053 -1;24272 -1;25844 -2;2673\
    2 -2;30430 -1;30906 -1;25133 -1;25174 -1;28273 -2;28342 -2;31323 -1;31665 -1;32043 -1;3211\
    5 -1;32193 -2;32314 -2;32405 -1;32511 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05992 R004.1301;16513 R004.1302;17281 R004.1303;18619 R004.1304;19519 R004.1305;18619 R004.130\
    6;19519 R004.1307;22895 R004.1308;23253 R004.1309;22053 R004.1310;24272 R004.1311;25844 R004.1\
    312;26732 R004.1313;25844 R004.1314;26732 R004.1315;30430 R004.1316;30906 R004.1317;25133 R004\
    .1318;25174 R004.1319;28273 R004.1320;28342 R004.1321;28273 R004.1322;28342 R004.1323;31323 R0\
    04.1324;31665 R004.1325;32043 R004.1326;32115 R004.1327;32193 R004.1328;32314 R004.1329;32193 \
    R004.1330;32314 R004.1331;32405 R004.1332;32511 R004.1333"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05987 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1088001) 33554432, degreeTerms% "05987 1;05991 \
    -1;16731 -1;17281 -1;19384 -2;19519 -2;23202 -1;23253 -1;24148 -1;24272 -1;26501 -2;26732 -2;3\
    0869 -1;30906 -1;24553 -1;25174 -1;27536 -2;28342 -2;31633 -1;31665 -1;32059 -1;32115 -1;3224\
    8 -2;32314 -2;32453 -1;32511 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05991 R004.1301;16731 R004.1334;17281 R004.1303;19384 R004.1335;19519 R004.1305;19384 R004.133\
    6;19519 R004.1307;23202 R004.1337;23253 R004.1309;24148 R004.1338;24272 R004.1311;26501 R004.1\
    339;26732 R004.1313;26501 R004.1340;26732 R004.1315;30869 R004.1341;30906 R004.1317;24553 R004\
    .1371;25174 R004.1319;27536 R004.1343;28342 R004.1321;27536 R004.1344;28342 R004.1323;31633 R0\
    04.1345;31665 R004.1325;32059 R004.1346;32115 R004.1327;32248 R004.1347;32314 R004.1329;32248 \
    R004.1348;32314 R004.1331;32453 R004.1349;32511 R004.1333"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05987 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-190737) 67108864, degreeTerms% "05987 1;05990 -\
    1;18011 -1;18619 -1;19384 -1;19519 -1;22657 -1;22895 -1;23202 -1;23253 -1;24697 -1;25844 -1;26\
    501 -1;26732 -1;30400 -1;30430 -1;30869 -1;30906 -1;27408 -1;28273 -1;27536 -1;28342 -1;31297 \
    -1;31323 -1;31633 -1;31665 -1;32130 -1;32193 -1;32248 -1;32314 -1;32357 -1;32405 -1;32453 -1;3\
    2511 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05990 R004.1350;18011 R004.1351;18619 R004.1304;19384 R004.1335;19519 R004.1305;22657 R004.135\
    2;22895 R004.1308;23202 R004.1337;23253 R004.1309;24697 R004.1353;25844 R004.1312;26501 R004.1\
    339;26732 R004.1313;30400 R004.1354;30430 R004.1316;30869 R004.1341;30906 R004.1317;27408 R004\
    .1355;28273 R004.1320;27536 R004.1343;28342 R004.1321;31297 R004.1356;31323 R004.1324;31633 R0\
    04.1345;31665 R004.1325;32130 R004.1357;32193 R004.1328;32248 R004.1347;32314 R004.1329;32357 \
    R004.1358;32405 R004.1332;32453 R004.1349;32511 R004.1333"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-190737) 67108864, degreeTerms% "05987 1;05990 -\
    1;18011 -1;18619 -1;19384 -1;19519 -1;22657 -1;22895 -1;23202 -1;23253 -1;24697 -1;25844 -1;26\
    501 -1;26732 -1;30400 -1;30430 -1;30869 -1;30906 -1;27408 -1;28273 -1;27536 -1;28342 -1;31297 \
    -1;31323 -1;31633 -1;31665 -1;32130 -1;32193 -1;32248 -1;32314 -1;32357 -1;32405 -1;32453 -1;3\
    2511 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05987 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (404461) 67108864, degreeTerms% "05987 1;0598\
    9 -1;21622 -1;22053 -1;24148 -1;24272 -1;24697 -2;25844 -2;26501 -2;26732 -2;30400 -1;3043\
    0 -1;30869 -1;30906 -1;23483 -1;32043 -1;32059 -1;32115 -1;32130 -2;32193 -2;32248 -2;3231\
    4 -2;32357 -1;32405 -1;32453 -1;32511 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05989 R004.1301;21622 R004.1359;22053 R004.1310;24148 R004.1338;24272 R004.1311;24697 R004.135\
    3;25844 R004.1312;26501 R004.1339;26732 R004.1313;24697 R004.1360;25844 R004.1314;26501 R004.1\
    340;26732 R004.1315;30400 R004.1354;30430 R004.1316;30869 R004.1341;30906 R004.1317;23483 R004\
    .1361;32043 R004.1326;32059 R004.1346;32115 R004.1327;32130 R004.1357;32193 R004.1328;32248 R0\
    04.1347;32314 R004.1329;32130 R004.1362;32193 R004.1330;32248 R004.1348;32314 R004.1331;32357 \
    R004.1358;32405 R004.1332;32453 R004.1349;32511 R004.1333"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05987 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1629127) 67108864, degreeTerms% "05987 1;0\
    5988 -1;22040 -1;25133 -1;24553 -1;25174 -1;27408 -2;28273 -2;27536 -2;28342 -2;31297 -1;3\
    1323 -1;31633 -1;31665 -1;23483 -1;32043 -1;32059 -1;32115 -1;32130 -2;32193 -2;32248 -2;3\
    2314 -2;32357 -1;32405 -1;32453 -1;32511 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05988 R004.1301;22040 R004.1363;25133 R004.1318;24553 R004.1371;25174 R004.1319;27408 R004.135\
    5;28273 R004.1320;27536 R004.1343;28342 R004.1321;27408 R004.1364;28273 R004.1322;27536 R004.1\
    344;28342 R004.1323;31297 R004.1356;31323 R004.1324;31633 R004.1345;31665 R004.1325;23483 R004\
    .1361;32043 R004.1326;32059 R004.1346;32115 R004.1327;32130 R004.1357;32193 R004.1328;32248 R0\
    04.1347;32314 R004.1329;32130 R004.1362;32193 R004.1330;32248 R004.1348;32314 R004.1331;32357 \
    R004.1358;32405 R004.1332;32453 R004.1349;32511 R004.1333"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01939 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-8499365) 67108864, degreeTerms% "01939 1;0\
    1940 -1;05998 -1;07290 -1;09590 -2;10027 -2;12823 -1;13132 -1;12317 -1;12419 -1;12579 -2;1\
    2743 -2;12999 -1;13358 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01940 P002.0921;05998 P002.0951;12317 P002.0930;07290 P002.0942;12419 P002.0931;09590 P003.096\
    0;12579 P002.0953;10027 P002.0943;12743 P002.0957;09590 P003.0962;12579 P002.0954;10027 P002.0\
    944;12743 P002.0958;12823 P003.0961;12999 P002.0936;13132 P002.0959;13358 P002.0937"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01939 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1247377) 33554432, degreeTerms% "01939 1;0\
    1946 -1;04842 -1;07290 -1;07205 -2;10027 -2;11977 -1;13132 -1;06157 -1;12419 -1;08797 -2;1\
    2743 -2;12080 -1;13358 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01946 P002.0921;04842 P002.0938;06157 P002.0923;07205 P002.0939;08797 P002.0925;07205 P002.094\
    0;08797 P002.0927;11977 P002.0941;12080 P002.0929;07290 P002.0942;12419 P002.0931;10027 P002.0\
    943;12743 P002.0957;10027 P002.0944;12743 P002.0958;13132 P002.0959;13358 P002.0937"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01939 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1042597) 33554432, degreeTerms% "01939 1;0\
    1942 -1;05131 -1;09590 -1;07205 -1;10027 -1;08577 -1;12823 -1;11977 -1;13132 -1;06313 -1;1\
    2579 -1;08797 -1;12743 -1;09131 -1;12999 -1;12080 -1;13358 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01942 P002.0946;05131 P002.0947;06313 P002.0924;07205 P002.0939;08797 P002.0925;08577 P002.094\
    8;09131 P002.0928;11977 P002.0941;12080 P002.0929;09590 P003.0960;12579 P002.0953;10027 P002.0\
    943;12743 P002.0957;12823 P003.0961;12999 P002.0936;13132 P002.0959;13358 P002.0937"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1042597) 33554432, degreeTerms% "01939 1;0\
    1942 -1;05131 -1;09590 -1;07205 -1;10027 -1;08577 -1;12823 -1;11977 -1;13132 -1;06313 -1;1\
    2579 -1;08797 -1;12743 -1;09131 -1;12999 -1;12080 -1;13358 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01939 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-3248585) 67108864, degreeTerms% "01939 1;0\
    1950 -1;04534 -1;12317 -1;06157 -1;12419 -1;06313 -2;12579 -2;08797 -2;12743 -2;09131 -1;1\
    2999 -1;12080 -1;13358 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01950 P002.0921;04534 P002.0922;06157 P002.0923;06313 P002.0924;08797 P002.0925;06313 P002.092\
    6;08797 P002.0927;09131 P002.0928;12080 P002.0929;12317 P002.0930;12419 P002.0931;12579 P002.0\
    953;12743 P002.0957;12579 P002.0954;12743 P002.0958;12999 P002.0936;13358 P002.0937"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06672
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06688


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05993 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (236543) 33554432, degreeTerms% "05993 1;0599\
    8 -1;16514 -1;17283 -1;18616 -2;19521 -2;22896 -1;23255 -1;22056 -1;24274 -1;25843 -2;2673\
    5 -2;30431 -1;30907 -1;25135 -1;25187 -1;28276 -2;28359 -2;31324 -1;31666 -1;32044 -1;3211\
    6 -1;32194 -2;32315 -2;32406 -1;32512 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05998 R004.1301;16514 R004.1302;17283 R004.1303;18616 R004.1304;19521 R004.1305;18616 R004.130\
    6;19521 R004.1307;22896 R004.1308;23255 R004.1309;22056 R004.1310;24274 R004.1311;25843 R004.1\
    312;26735 R004.1313;25843 R004.1314;26735 R004.1315;30431 R004.1316;30907 R004.1317;25135 R004\
    .1318;25187 R004.1319;28276 R004.1320;28359 R004.1321;28276 R004.1322;28359 R004.1323;31324 R0\
    04.1324;31666 R004.1325;32044 R004.1326;32116 R004.1327;32194 R004.1328;32315 R004.1329;32194 \
    R004.1330;32315 R004.1331;32406 R004.1332;32512 R004.1333"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05993 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (871155) 67108864, degreeTerms% "05993 1;0599\
    7 -1;16740 -1;17283 -1;19385 -2;19521 -2;23203 -1;23255 -1;24152 -1;24274 -1;26504 -2;2673\
    5 -2;30870 -1;30907 -1;24560 -1;25187 -1;27547 -2;28359 -2;31634 -1;31666 -1;32074 -1;3211\
    6 -1;32249 -2;32315 -2;32454 -1;32512 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05997 R004.1301;16740 R004.1334;17283 R004.1303;19385 R004.1335;19521 R004.1305;19385 R004.133\
    6;19521 R004.1307;23203 R004.1337;23255 R004.1309;24152 R004.1338;24274 R004.1311;26504 R004.1\
    339;26735 R004.1313;26504 R004.1340;26735 R004.1315;30870 R004.1341;30907 R004.1317;24560 R004\
    .1342;25187 R004.1319;27547 R004.1343;28359 R004.1321;27547 R004.1344;28359 R004.1323;31634 R0\
    04.1345;31666 R004.1325;32074 R004.1346;32116 R004.1327;32249 R004.1347;32315 R004.1329;32249 \
    R004.1348;32315 R004.1331;32454 R004.1349;32512 R004.1333"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05993 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-99451) 16777216, degreeTerms% "05993 1;0599\
    6 -1;18000 -1;18616 -1;19385 -1;19521 -1;22658 -1;22896 -1;23203 -1;23255 -1;24685 -1;2584\
    3 -1;26504 -1;26735 -1;30401 -1;30431 -1;30870 -1;30907 -1;27414 -1;28276 -1;27547 -1;2835\
    9 -1;31298 -1;31324 -1;31634 -1;31666 -1;32146 -1;32194 -1;32249 -1;32315 -1;32358 -1;3240\
    6 -1;32454 -1;32512 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05996 R004.1350;18000 R004.1351;18616 R004.1304;19385 R004.1335;19521 R004.1305;22658 R004.135\
    2;22896 R004.1308;23203 R004.1337;23255 R004.1309;24685 R004.1353;25843 R004.1312;26504 R004.1\
    339;26735 R004.1313;30401 R004.1354;30431 R004.1316;30870 R004.1341;30907 R004.1317;27414 R004\
    .1372;28276 R004.1320;27547 R004.1343;28359 R004.1321;31298 R004.1356;31324 R004.1324;31634 R0\
    04.1345;31666 R004.1325;32146 R004.1357;32194 R004.1328;32249 R004.1347;32315 R004.1329;32358 \
    R004.1358;32406 R004.1332;32454 R004.1349;32512 R004.1333"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-99451) 16777216, degreeTerms% "05993 1;0599\
    6 -1;18000 -1;18616 -1;19385 -1;19521 -1;22658 -1;22896 -1;23203 -1;23255 -1;24685 -1;2584\
    3 -1;26504 -1;26735 -1;30401 -1;30431 -1;30870 -1;30907 -1;27414 -1;28276 -1;27547 -1;2835\
    9 -1;31298 -1;31324 -1;31634 -1;31666 -1;32146 -1;32194 -1;32249 -1;32315 -1;32358 -1;3240\
    6 -1;32454 -1;32512 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05993 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-439565) 33554432, degreeTerms% "05993 1;05995 -\
    1;21626 -1;22056 -1;24152 -1;24274 -1;24685 -2;25843 -2;26504 -2;26735 -2;30401 -1;30431 -1;30\
    870 -1;30907 -1;23492 -1;32044 -1;32074 -1;32116 -1;32146 -2;32194 -2;32249 -2;32315 -2;32358 \
    -1;32406 -1;32454 -1;32512 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05995 R004.1301;21626 R004.1359;22056 R004.1310;24152 R004.1338;24274 R004.1311;24685 R004.135\
    3;25843 R004.1312;26504 R004.1339;26735 R004.1313;24685 R004.1360;25843 R004.1314;26504 R004.1\
    340;26735 R004.1315;30401 R004.1354;30431 R004.1316;30870 R004.1341;30907 R004.1317;23492 R004\
    .1361;32044 R004.1326;32074 R004.1346;32116 R004.1327;32146 R004.1357;32194 R004.1328;32249 R0\
    04.1347;32315 R004.1329;32146 R004.1362;32194 R004.1330;32249 R004.1348;32315 R004.1331;32358 \
    R004.1358;32406 R004.1332;32454 R004.1349;32512 R004.1333"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05993 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-138943) 16777216, degreeTerms% "05993 1;05994 -\
    1;22045 -1;25135 -1;24560 -1;25187 -1;27414 -2;28276 -2;27547 -2;28359 -2;31298 -1;31324 -1;31\
    634 -1;31666 -1;23492 -1;32044 -1;32074 -1;32116 -1;32146 -2;32194 -2;32249 -2;32315 -2;32358 \
    -1;32406 -1;32454 -1;32512 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05994 R004.1301;22045 R004.1363;25135 R004.1318;24560 R004.1342;25187 R004.1319;27414 R004.137\
    2;28276 R004.1320;27547 R004.1343;28359 R004.1321;27414 R004.1373;28276 R004.1322;27547 R004.1\
    344;28359 R004.1323;31298 R004.1356;31324 R004.1324;31634 R004.1345;31666 R004.1325;23492 R004\
    .1361;32044 R004.1326;32074 R004.1346;32116 R004.1327;32146 R004.1357;32194 R004.1328;32249 R0\
    04.1347;32315 R004.1329;32146 R004.1362;32194 R004.1330;32249 R004.1348;32315 R004.1331;32358 \
    R004.1358;32406 R004.1332;32454 R004.1349;32512 R004.1333"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05999 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (249961) 8388608, degreeTerms% "05999 1;0600\
    4 -1;16515 -1;17284 -1;18620 -2;19522 -2;22898 -1;23256 -1;22063 -1;24276 -1;25847 -2;2673\
    7 -2;30432 -1;30908 -1;25125 -1;25182 -1;28265 -2;28352 -2;31325 -1;31667 -1;32045 -1;3211\
    7 -1;32195 -2;32316 -2;32407 -1;32513 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06004 R004.1301;16515 R004.1302;17284 R004.1303;18620 R004.1374;19522 R004.1305;18620 R004.137\
    5;19522 R004.1307;22898 R004.1308;23256 R004.1309;22063 R004.1310;24276 R004.1311;25847 R004.1\
    376;26737 R004.1313;25847 R004.1377;26737 R004.1315;30432 R004.1316;30908 R004.1317;25125 R004\
    .1318;25182 R004.1319;28265 R004.1320;28352 R004.1321;28265 R004.1322;28352 R004.1323;31325 R0\
    04.1324;31667 R004.1325;32045 R004.1326;32117 R004.1327;32195 R004.1328;32316 R004.1329;32195 \
    R004.1330;32316 R004.1331;32407 R004.1332;32513 R004.1333"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05999 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-392507) 4194304, degreeTerms% "05999 1;0600\
    3 -1;16741 -1;17284 -1;19386 -2;19522 -2;23204 -1;23256 -1;24153 -1;24276 -1;26506 -2;2673\
    7 -2;30871 -1;30908 -1;24555 -1;25182 -1;27540 -2;28352 -2;31627 -1;31667 -1;32075 -1;3211\
    7 -1;32250 -2;32316 -2;32455 -1;32513 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06003 R004.1301;16741 R004.1334;17284 R004.1303;19386 R004.1335;19522 R004.1305;19386 R004.133\
    6;19522 R004.1307;23204 R004.1337;23256 R004.1309;24153 R004.1338;24276 R004.1311;26506 R004.1\
    339;26737 R004.1313;26506 R004.1340;26737 R004.1315;30871 R004.1341;30908 R004.1317;24555 R004\
    .1342;25182 R004.1319;27540 R004.1343;28352 R004.1321;27540 R004.1344;28352 R004.1323;31627 R0\
    04.1365;31667 R004.1325;32075 R004.1378;32117 R004.1327;32250 R004.1347;32316 R004.1329;32250 \
    R004.1348;32316 R004.1331;32455 R004.1349;32513 R004.1333"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05999 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-19997) 33554432, degreeTerms% "05999 1;0600\
    2 -1;18013 -1;18620 -1;19386 -1;19522 -1;22660 -1;22898 -1;23204 -1;23256 -1;24708 -1;2584\
    7 -1;26506 -1;26737 -1;30402 -1;30432 -1;30871 -1;30908 -1;27415 -1;28265 -1;27540 -1;2835\
    2 -1;31292 -1;31325 -1;31627 -1;31667 -1;32148 -1;32195 -1;32250 -1;32316 -1;32359 -1;3240\
    7 -1;32455 -1;32513 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06002 R004.1350;18013 R004.1351;18620 R004.1374;19386 R004.1335;19522 R004.1305;22660 R004.135\
    2;22898 R004.1308;23204 R004.1337;23256 R004.1309;24708 R004.1353;25847 R004.1376;26506 R004.1\
    339;26737 R004.1313;30402 R004.1354;30432 R004.1316;30871 R004.1341;30908 R004.1317;27415 R004\
    .1355;28265 R004.1320;27540 R004.1343;28352 R004.1321;31292 R004.1366;31325 R004.1324;31627 R0\
    04.1365;31667 R004.1325;32148 R004.1379;32195 R004.1328;32250 R004.1347;32316 R004.1329;32359 \
    R004.1358;32407 R004.1332;32455 R004.1349;32513 R004.1333"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-19997) 33554432, degreeTerms% "05999 1;0600\
    2 -1;18013 -1;18620 -1;19386 -1;19522 -1;22660 -1;22898 -1;23204 -1;23256 -1;24708 -1;2584\
    7 -1;26506 -1;26737 -1;30402 -1;30432 -1;30871 -1;30908 -1;27415 -1;28265 -1;27540 -1;2835\
    2 -1;31292 -1;31325 -1;31627 -1;31667 -1;32148 -1;32195 -1;32250 -1;32316 -1;32359 -1;3240\
    7 -1;32455 -1;32513 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05999 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-2589273) 67108864, degreeTerms% "05999 1;0\
    6001 -1;21636 -1;22063 -1;24153 -1;24276 -1;24708 -2;25847 -2;26506 -2;26737 -2;30402 -1;3\
    0432 -1;30871 -1;30908 -1;23493 -1;32045 -1;32075 -1;32117 -1;32148 -2;32195 -2;32250 -2;3\
    2316 -2;32359 -1;32407 -1;32455 -1;32513 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06001 R004.1301;21636 R004.1359;22063 R004.1310;24153 R004.1338;24276 R004.1311;24708 R004.135\
    3;25847 R004.1376;26506 R004.1339;26737 R004.1313;24708 R004.1360;25847 R004.1377;26506 R004.1\
    340;26737 R004.1315;30402 R004.1354;30432 R004.1316;30871 R004.1341;30908 R004.1317;23493 R004\
    .1361;32045 R004.1326;32075 R004.1378;32117 R004.1327;32148 R004.1379;32195 R004.1328;32250 R0\
    04.1347;32316 R004.1329;32148 R004.1380;32195 R004.1330;32250 R004.1348;32316 R004.1331;32359 \
    R004.1358;32407 R004.1332;32455 R004.1349;32513 R004.1333"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05999 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2344799) 33554432, degreeTerms% "05999 1;0\
    6000 -1;22028 -1;25125 -1;24555 -1;25182 -1;27415 -2;28265 -2;27540 -2;28352 -2;31292 -1;3\
    1325 -1;31627 -1;31667 -1;23493 -1;32045 -1;32075 -1;32117 -1;32148 -2;32195 -2;32250 -2;3\
    2316 -2;32359 -1;32407 -1;32455 -1;32513 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06000 R004.1301;22028 R004.1363;25125 R004.1318;24555 R004.1342;25182 R004.1319;27415 R004.135\
    5;28265 R004.1320;27540 R004.1343;28352 R004.1321;27415 R004.1364;28265 R004.1322;27540 R004.1\
    344;28352 R004.1323;31292 R004.1366;31325 R004.1324;31627 R004.1365;31667 R004.1325;23493 R004\
    .1361;32045 R004.1326;32075 R004.1378;32117 R004.1327;32148 R004.1379;32195 R004.1328;32250 R0\
    04.1347;32316 R004.1329;32148 R004.1380;32195 R004.1330;32250 R004.1348;32316 R004.1331;32359 \
    R004.1358;32407 R004.1332;32455 R004.1349;32513 R004.1333"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06005 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (127061) 1048576, degreeTerms% "06005 1;0601\
    1 -1;16517 -1;17285 -1;18621 -1;19523 -1;18622 -1;19525 -1;22899 -1;23258 -1;22066 -1;2427\
    7 -1;25848 -1;26738 -1;25850 -1;26741 -1;30435 -1;30912 -1;25128 -1;25160 -1;28260 -1;2831\
    7 -1;28267 -1;28334 -1;31328 -1;31671 -1;32047 -1;32118 -1;32196 -1;32317 -1;32197 -1;3231\
    8 -1;32408 -1;32514 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06011 R004.1301;16517 R004.1302;17285 R004.1303;18621 R004.1374;19523 R004.1305;18622 R004.137\
    5;19525 R004.1307;22899 R004.1308;23258 R004.1309;22066 R004.1310;24277 R004.1311;25848 R004.1\
    376;26738 R004.1313;25850 R004.1377;26741 R004.1315;30435 R004.1316;30912 R004.1317;25128 R004\
    .1318;25160 R004.1319;28260 R004.1368;28317 R004.1321;28267 R004.1322;28334 R004.1323;31328 R0\
    04.1324;31671 R004.1325;32047 R004.1326;32118 R004.1327;32196 R004.1328;32317 R004.1329;32197 \
    R004.1330;32318 R004.1331;32408 R004.1332;32514 R004.1333"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06005 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (2652255) 16777216, degreeTerms% "06005 1;06\
    010 -1;16727 -1;17285 -1;19387 -1;19523 -1;19388 -1;19525 -1;23205 -1;23258 -1;24155 -1;24\
    277 -1;26507 -1;26738 -1;26510 -1;26741 -1;30873 -1;30912 -1;24546 -1;25160 -1;27514 -1;28\
    317 -1;27529 -1;28334 -1;31630 -1;31671 -1;32076 -1;32118 -1;32251 -1;32317 -1;32252 -1;32\
    318 -1;32456 -1;32514 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06010 R004.1301;16727 R004.1334;17285 R004.1303;19387 R004.1335;19523 R004.1305;19388 R004.133\
    6;19525 R004.1307;23205 R004.1337;23258 R004.1309;24155 R004.1338;24277 R004.1311;26507 R004.1\
    339;26738 R004.1313;26510 R004.1340;26741 R004.1315;30873 R004.1341;30912 R004.1317;24546 R004\
    .1342;25160 R004.1319;27514 R004.1343;28317 R004.1321;27529 R004.1344;28334 R004.1323;31630 R0\
    04.1365;31671 R004.1325;32076 R004.1378;32118 R004.1327;32251 R004.1347;32317 R004.1329;32252 \
    R004.1348;32318 R004.1331;32456 R004.1349;32514 R004.1333"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06005 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-2439807) 67108864, degreeTerms% "06005 1;0\
    6009 -1;17995 -1;18621 -1;19387 -1;19523 -1;22661 -1;22899 -1;23205 -1;23258 -1;24681 -1;2\
    5848 -1;26507 -1;26738 -1;30403 -1;30435 -1;30873 -1;30912 -1;27401 -1;28260 -1;27514 -1;2\
    8317 -1;31294 -1;31328 -1;31630 -1;31671 -1;32149 -1;32196 -1;32251 -1;32317 -1;32360 -1;3\
    2408 -1;32456 -1;32514 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06009 R004.1301;17995 R004.1351;18621 R004.1374;19387 R004.1335;19523 R004.1305;22661 R004.135\
    2;22899 R004.1308;23205 R004.1337;23258 R004.1309;24681 R004.1353;25848 R004.1376;26507 R004.1\
    339;26738 R004.1313;30403 R004.1354;30435 R004.1316;30873 R004.1341;30912 R004.1317;27401 R004\
    .1355;28260 R004.1368;27514 R004.1343;28317 R004.1321;31294 R004.1366;31328 R004.1324;31630 R0\
    04.1365;31671 R004.1325;32149 R004.1379;32196 R004.1328;32251 R004.1347;32317 R004.1329;32360 \
    R004.1358;32408 R004.1332;32456 R004.1349;32514 R004.1333"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06005 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (201517) 33554432, degreeTerms% "06005 1;06008 -\
    1;18015 -1;18622 -1;19388 -1;19525 -1;22661 -1;22899 -1;23205 -1;23258 -1;24709 -1;25850 -1;26\
    510 -1;26741 -1;30403 -1;30435 -1;30873 -1;30912 -1;27412 -1;28267 -1;27529 -1;28334 -1;31294 \
    -1;31328 -1;31630 -1;31671 -1;32150 -1;32197 -1;32252 -1;32318 -1;32360 -1;32408 -1;32456 -1;3\
    2514 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06008 R004.1301;18015 R004.1370;18622 R004.1375;19388 R004.1336;19525 R004.1307;22661 R004.135\
    2;22899 R004.1308;23205 R004.1337;23258 R004.1309;24709 R004.1360;25850 R004.1377;26510 R004.1\
    340;26741 R004.1315;30403 R004.1354;30435 R004.1316;30873 R004.1341;30912 R004.1317;27412 R004\
    .1364;28267 R004.1322;27529 R004.1344;28334 R004.1323;31294 R004.1366;31328 R004.1324;31630 R0\
    04.1365;31671 R004.1325;32150 R004.1380;32197 R004.1330;32252 R004.1348;32318 R004.1331;32360 \
    R004.1358;32408 R004.1332;32456 R004.1349;32514 R004.1333"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06688
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06704


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06005 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-457899) 33554432, degreeTerms% "06005 1;06007 -\
    1;21637 -1;22066 -1;24155 -1;24277 -1;24681 -1;25848 -1;26507 -1;26738 -1;24709 -1;25850 -1;26\
    510 -1;26741 -1;30403 -1;30435 -1;30873 -1;30912 -1;23495 -1;32047 -1;32076 -1;32118 -1;32149 \
    -1;32196 -1;32251 -1;32317 -1;32150 -1;32197 -1;32252 -1;32318 -1;32360 -1;32408 -1;32456 -1;3\
    2514 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06007 R004.1301;21637 R004.1359;22066 R004.1310;24155 R004.1338;24277 R004.1311;24681 R004.135\
    3;25848 R004.1376;26507 R004.1339;26738 R004.1313;24709 R004.1360;25850 R004.1377;26510 R004.1\
    340;26741 R004.1315;30403 R004.1354;30435 R004.1316;30873 R004.1341;30912 R004.1317;23495 R004\
    .1361;32047 R004.1326;32076 R004.1378;32118 R004.1327;32149 R004.1379;32196 R004.1328;32251 R0\
    04.1347;32317 R004.1329;32150 R004.1380;32197 R004.1330;32252 R004.1348;32318 R004.1331;32360 \
    R004.1358;32408 R004.1332;32456 R004.1349;32514 R004.1333"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06005 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (5335135) 67108864, degreeTerms% "06005 1;06006 -\
    1;22032 -1;25128 -1;24546 -1;25160 -1;27401 -1;28260 -1;27514 -1;28317 -1;27412 -1;28267 -1;27\
    529 -1;28334 -1;31294 -1;31328 -1;31630 -1;31671 -1;23495 -1;32047 -1;32076 -1;32118 -1;32149 \
    -1;32196 -1;32251 -1;32317 -1;32150 -1;32197 -1;32252 -1;32318 -1;32360 -1;32408 -1;32456 -1;3\
    2514 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06006 R004.1301;22032 R004.1363;25128 R004.1318;24546 R004.1342;25160 R004.1319;27401 R004.135\
    5;28260 R004.1368;27514 R004.1343;28317 R004.1321;27412 R004.1364;28267 R004.1322;27529 R004.1\
    344;28334 R004.1323;31294 R004.1366;31328 R004.1324;31630 R004.1365;31671 R004.1325;23495 R004\
    .1361;32047 R004.1326;32076 R004.1378;32118 R004.1327;32149 R004.1379;32196 R004.1328;32251 R0\
    04.1347;32317 R004.1329;32150 R004.1380;32197 R004.1330;32252 R004.1348;32318 R004.1331;32360 \
    R004.1358;32408 R004.1332;32456 R004.1349;32514 R004.1333"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06012 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (3216303) 33554432, degreeTerms% "06012 1;06017 -\
    1;16518 -1;17286 -1;18623 -2;19526 -2;22900 -1;23259 -1;22064 -1;24278 -1;25849 -2;26740 -2;30\
    436 -1;30913 -1;25129 -1;25173 -1;28268 -2;28341 -2;31329 -1;31672 -1;32048 -1;32119 -1;32198 \
    -2;32319 -2;32409 -1;32515 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06017 R004.1301;16518 R004.1302;17286 R004.1303;18623 R004.1374;19526 R004.1305;18623 R004.137\
    5;19526 R004.1307;22900 R004.1308;23259 R004.1309;22064 R004.1310;24278 R004.1311;25849 R004.1\
    376;26740 R004.1313;25849 R004.1377;26740 R004.1315;30436 R004.1316;30913 R004.1317;25129 R004\
    .1318;25173 R004.1319;28268 R004.1320;28341 R004.1321;28268 R004.1322;28341 R004.1323;31329 R0\
    04.1324;31672 R004.1325;32048 R004.1326;32119 R004.1327;32198 R004.1328;32319 R004.1329;32198 \
    R004.1330;32319 R004.1331;32409 R004.1332;32515 R004.1333"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06012 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (2741669) 67108864, degreeTerms% "06012 1;06016 -\
    1;16732 -1;17286 -1;19389 -2;19526 -2;23206 -1;23259 -1;24154 -1;24278 -1;26509 -2;26740 -2;30\
    874 -1;30913 -1;24551 -1;25173 -1;27535 -2;28341 -2;31631 -1;31672 -1;32061 -1;32119 -1;32253 \
    -2;32319 -2;32457 -1;32515 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06016 R004.1301;16732 R004.1334;17286 R004.1303;19389 R004.1335;19526 R004.1305;19389 R004.133\
    6;19526 R004.1307;23206 R004.1337;23259 R004.1309;24154 R004.1338;24278 R004.1311;26509 R004.1\
    339;26740 R004.1313;26509 R004.1340;26740 R004.1315;30874 R004.1341;30913 R004.1317;24551 R004\
    .1371;25173 R004.1319;27535 R004.1343;28341 R004.1321;27535 R004.1344;28341 R004.1323;31631 R0\
    04.1365;31672 R004.1325;32061 R004.1346;32119 R004.1327;32253 R004.1347;32319 R004.1329;32253 \
    R004.1348;32319 R004.1331;32457 R004.1349;32515 R004.1333"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06012 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (537339) 67108864, degreeTerms% "06012 1;0601\
    5 -1;18014 -1;18623 -1;19389 -1;19526 -1;22662 -1;22900 -1;23206 -1;23259 -1;24703 -1;2584\
    9 -1;26509 -1;26740 -1;30404 -1;30436 -1;30874 -1;30913 -1;27407 -1;28268 -1;27535 -1;2834\
    1 -1;31295 -1;31329 -1;31631 -1;31672 -1;32132 -1;32198 -1;32253 -1;32319 -1;32361 -1;3240\
    9 -1;32457 -1;32515 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06015 R004.1350;18014 R004.1351;18623 R004.1374;19389 R004.1335;19526 R004.1305;22662 R004.135\
    2;22900 R004.1308;23206 R004.1337;23259 R004.1309;24703 R004.1353;25849 R004.1376;26509 R004.1\
    339;26740 R004.1313;30404 R004.1354;30436 R004.1316;30874 R004.1341;30913 R004.1317;27407 R004\
    .1355;28268 R004.1320;27535 R004.1343;28341 R004.1321;31295 R004.1366;31329 R004.1324;31631 R0\
    04.1365;31672 R004.1325;32132 R004.1357;32198 R004.1328;32253 R004.1347;32319 R004.1329;32361 \
    R004.1358;32409 R004.1332;32457 R004.1349;32515 R004.1333"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (537339) 67108864, degreeTerms% "06012 1;0601\
    5 -1;18014 -1;18623 -1;19389 -1;19526 -1;22662 -1;22900 -1;23206 -1;23259 -1;24703 -1;2584\
    9 -1;26509 -1;26740 -1;30404 -1;30436 -1;30874 -1;30913 -1;27407 -1;28268 -1;27535 -1;2834\
    1 -1;31295 -1;31329 -1;31631 -1;31672 -1;32132 -1;32198 -1;32253 -1;32319 -1;32361 -1;3240\
    9 -1;32457 -1;32515 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06012 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-274361) 33554432, degreeTerms% "06012 1;06014 -\
    1;21629 -1;22064 -1;24154 -1;24278 -1;24703 -2;25849 -2;26509 -2;26740 -2;30404 -1;30436 -1;30\
    874 -1;30913 -1;23484 -1;32048 -1;32061 -1;32119 -1;32132 -2;32198 -2;32253 -2;32319 -2;32361 \
    -1;32409 -1;32457 -1;32515 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06014 R004.1301;21629 R004.1359;22064 R004.1310;24154 R004.1338;24278 R004.1311;24703 R004.135\
    3;25849 R004.1376;26509 R004.1339;26740 R004.1313;24703 R004.1360;25849 R004.1377;26509 R004.1\
    340;26740 R004.1315;30404 R004.1354;30436 R004.1316;30874 R004.1341;30913 R004.1317;23484 R004\
    .1361;32048 R004.1326;32061 R004.1346;32119 R004.1327;32132 R004.1357;32198 R004.1328;32253 R0\
    04.1347;32319 R004.1329;32132 R004.1362;32198 R004.1330;32253 R004.1348;32319 R004.1331;32361 \
    R004.1358;32409 R004.1332;32457 R004.1349;32515 R004.1333"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06012 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-825749) 8388608, degreeTerms% "06012 1;0601\
    3 -1;22030 -1;25129 -1;24551 -1;25173 -1;27407 -2;28268 -2;27535 -2;28341 -2;31295 -1;3132\
    9 -1;31631 -1;31672 -1;23484 -1;32048 -1;32061 -1;32119 -1;32132 -2;32198 -2;32253 -2;3231\
    9 -2;32361 -1;32409 -1;32457 -1;32515 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06013 R004.1301;22030 R004.1363;25129 R004.1318;24551 R004.1371;25173 R004.1319;27407 R004.135\
    5;28268 R004.1320;27535 R004.1343;28341 R004.1321;27407 R004.1364;28268 R004.1322;27535 R004.1\
    344;28341 R004.1323;31295 R004.1366;31329 R004.1324;31631 R004.1365;31672 R004.1325;23484 R004\
    .1361;32048 R004.1326;32061 R004.1346;32119 R004.1327;32132 R004.1357;32198 R004.1328;32253 R0\
    04.1347;32319 R004.1329;32132 R004.1362;32198 R004.1330;32253 R004.1348;32319 R004.1331;32361 \
    R004.1358;32409 R004.1332;32457 R004.1349;32515 R004.1333"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06018 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-577499) 16777216, degreeTerms% "06018 1;06023 -\
    1;16519 -1;17287 -1;18622 -2;19528 -2;22901 -1;23261 -1;22067 -1;24279 -1;25850 -2;26743 -2;30\
    437 -1;30914 -1;25131 -1;25184 -1;28271 -2;28355 -2;31330 -1;31673 -1;32049 -1;32120 -1;32199 \
    -2;32320 -2;32410 -1;32516 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06023 R004.1301;16519 R004.1302;17287 R004.1303;18622 R004.1304;19528 R004.1305;18622 R004.130\
    6;19528 R004.1307;22901 R004.1308;23261 R004.1309;22067 R004.1310;24279 R004.1311;25850 R004.1\
    312;26743 R004.1313;25850 R004.1314;26743 R004.1315;30437 R004.1316;30914 R004.1317;25131 R004\
    .1318;25184 R004.1319;28271 R004.1320;28355 R004.1321;28271 R004.1322;28355 R004.1323;31330 R0\
    04.1324;31673 R004.1325;32049 R004.1326;32120 R004.1327;32199 R004.1328;32320 R004.1329;32199 \
    R004.1330;32320 R004.1331;32410 R004.1332;32516 R004.1333"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06018 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (393971) 33554432, degreeTerms% "06018 1;0602\
    2 -1;16742 -1;17287 -1;19390 -2;19528 -2;23207 -1;23261 -1;24158 -1;24279 -1;26512 -2;2674\
    3 -2;30875 -1;30914 -1;24557 -1;25184 -1;27543 -2;28355 -2;31634 -1;31673 -1;32077 -1;3212\
    0 -1;32254 -2;32320 -2;32458 -1;32516 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06022 R004.1301;16742 R004.1334;17287 R004.1303;19390 R004.1335;19528 R004.1305;19390 R004.133\
    6;19528 R004.1307;23207 R004.1337;23261 R004.1309;24158 R004.1338;24279 R004.1311;26512 R004.1\
    339;26743 R004.1313;26512 R004.1340;26743 R004.1315;30875 R004.1341;30914 R004.1317;24557 R004\
    .1342;25184 R004.1319;27543 R004.1343;28355 R004.1321;27543 R004.1344;28355 R004.1323;31634 R0\
    04.1365;31673 R004.1325;32077 R004.1378;32120 R004.1327;32254 R004.1347;32320 R004.1329;32254 \
    R004.1348;32320 R004.1331;32458 R004.1349;32516 R004.1333"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06018 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-820341) 33554432, degreeTerms% "06018 1;06\
    021 -1;18001 -1;18622 -1;19390 -1;19528 -1;22663 -1;22901 -1;23207 -1;23261 -1;24688 -1;25\
    850 -1;26512 -1;26743 -1;30405 -1;30437 -1;30875 -1;30914 -1;27412 -1;28271 -1;27543 -1;28\
    355 -1;31298 -1;31330 -1;31634 -1;31673 -1;32150 -1;32199 -1;32254 -1;32320 -1;32362 -1;32\
    410 -1;32458 -1;32516 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06021 R004.1350;18001 R004.1351;18622 R004.1304;19390 R004.1335;19528 R004.1305;22663 R004.135\
    2;22901 R004.1308;23207 R004.1337;23261 R004.1309;24688 R004.1353;25850 R004.1312;26512 R004.1\
    339;26743 R004.1313;30405 R004.1354;30437 R004.1316;30875 R004.1341;30914 R004.1317;27412 R004\
    .1372;28271 R004.1320;27543 R004.1343;28355 R004.1321;31298 R004.1366;31330 R004.1324;31634 R0\
    04.1365;31673 R004.1325;32150 R004.1357;32199 R004.1328;32254 R004.1347;32320 R004.1329;32362 \
    R004.1358;32410 R004.1332;32458 R004.1349;32516 R004.1333"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-820341) 33554432, degreeTerms% "06018 1;06\
    021 -1;18001 -1;18622 -1;19390 -1;19528 -1;22663 -1;22901 -1;23207 -1;23261 -1;24688 -1;25\
    850 -1;26512 -1;26743 -1;30405 -1;30437 -1;30875 -1;30914 -1;27412 -1;28271 -1;27543 -1;28\
    355 -1;31298 -1;31330 -1;31634 -1;31673 -1;32150 -1;32199 -1;32254 -1;32320 -1;32362 -1;32\
    410 -1;32458 -1;32516 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06018 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-7179) 8388608, degreeTerms% "06018 1;0602\
    0 -1;21638 -1;22067 -1;24158 -1;24279 -1;24688 -2;25850 -2;26512 -2;26743 -2;30405 -1;3043\
    7 -1;30875 -1;30914 -1;23496 -1;32049 -1;32077 -1;32120 -1;32150 -2;32199 -2;32254 -2;3232\
    0 -2;32362 -1;32410 -1;32458 -1;32516 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06020 R004.1301;21638 R004.1359;22067 R004.1310;24158 R004.1338;24279 R004.1311;24688 R004.135\
    3;25850 R004.1312;26512 R004.1339;26743 R004.1313;24688 R004.1360;25850 R004.1314;26512 R004.1\
    340;26743 R004.1315;30405 R004.1354;30437 R004.1316;30875 R004.1341;30914 R004.1317;23496 R004\
    .1361;32049 R004.1326;32077 R004.1378;32120 R004.1327;32150 R004.1357;32199 R004.1328;32254 R0\
    04.1347;32320 R004.1329;32150 R004.1362;32199 R004.1330;32254 R004.1348;32320 R004.1331;32362 \
    R004.1358;32410 R004.1332;32458 R004.1349;32516 R004.1333"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06018 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-62205) 16777216, degreeTerms% "06018 1;06019 -\
    1;22033 -1;25131 -1;24557 -1;25184 -1;27412 -2;28271 -2;27543 -2;28355 -2;31298 -1;31330 -1;31\
    634 -1;31673 -1;23496 -1;32049 -1;32077 -1;32120 -1;32150 -2;32199 -2;32254 -2;32320 -2;32362 \
    -1;32410 -1;32458 -1;32516 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06019 R004.1301;22033 R004.1363;25131 R004.1318;24557 R004.1342;25184 R004.1319;27412 R004.137\
    2;28271 R004.1320;27543 R004.1343;28355 R004.1321;27412 R004.1373;28271 R004.1322;27543 R004.1\
    344;28355 R004.1323;31298 R004.1366;31330 R004.1324;31634 R004.1365;31673 R004.1325;23496 R004\
    .1361;32049 R004.1326;32077 R004.1378;32120 R004.1327;32150 R004.1357;32199 R004.1328;32254 R0\
    04.1347;32320 R004.1329;32150 R004.1362;32199 R004.1330;32254 R004.1348;32320 R004.1331;32362 \
    R004.1358;32410 R004.1332;32458 R004.1349;32516 R004.1333"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00074 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-8362567) 67108864, degreeTerms% "00074 1;0007\
    8 -1;00289 -1;00530 -1;00595 -1;00683 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00078 P001.0443;00289 P001.0477;00530 P001.0478;00595 P001.0479;00683 P001.0480"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00074 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-4861317) 67108864, degreeTerms% "00074 1;0008\
    4 -1;00279 -1;00530 -1;00579 -1;00683 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00084 P001.0443;00279 P001.0481;00530 P001.0478;00579 P001.0482;00683 P001.0480"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06704
end
end

/- ENReplay.Batches.Degree.B0105 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows06720


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00074 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-3084933) 67108864, degreeTerms% "00074 1;00075 \
    -1;00450 -1;00595 -1;00579 -1;00683 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00075 P001.0443;00450 P001.0483;00579 P001.0482;00595 P001.0479;00683 P001.0480"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00270 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-259685) 33554432, degreeTerms% "00270 1;00290 -\
    1;00877 -1;01447 -1;01521 -1;02277 -1;02423 -1;02788 -1;02925 -1;03336 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00290 P001.0481;00877 P001.0566;01447 P001.0524;01521 P001.0525;02277 P001.0526;02423 P003.096\
    5;02788 P001.0528;02925 P001.0529;03336 P001.0530"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00270 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-296853) 33554432, degreeTerms% "00270 1;00280 -\
    1;01108 -1;01447 -1;02029 -1;02277 -1;02555 -1;02788 -1;03090 -1;03336 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00280 P001.0481;01108 P001.0572;01447 P001.0524;02029 P001.0532;02277 P001.0526;02555 P001.057\
    3;02788 P001.0528;03090 P001.0534;03336 P001.0530"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00270 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (979249) 67108864, degreeTerms% "00270 1;0027\
    4 -1;01163 -1;01521 -1;02029 -1;02277 -1;02720 -1;02925 -1;03090 -1;03336 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00274 P001.0481;01163 P001.0535;01521 P001.0525;02029 P001.0532;02277 P001.0526;02720 P001.053\
    6;02925 P001.0529;03090 P001.0534;03336 P001.0530"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00270 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1266981) 33554432, degreeTerms% "00270 1;00271 \
    -1;01969 -1;02423 -1;02555 -1;02788 -1;02720 -1;02925 -1;03090 -1;03336 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00271 P001.0481;01969 P001.0537;02423 P003.0965;02555 P001.0573;02788 P001.0528;02720 P001.053\
    6;02925 P001.0529;03090 P001.0534;03336 P001.0530"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01955 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-3304253) 67108864, degreeTerms% "01955 1;01956 \
    -1;06030 -1;07219 -1;09511 -1;09803 -1;09578 -1;09950 -1;12751 -1;13060 -1;12288 -1;12337 -1;1\
    2518 -1;12588 -1;12568 -1;12712 -1;13005 -1;13364 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01956 P002.0921;06030 P002.0951;12288 R004.1381;07219 P002.0942;12337 P002.0931;09511 P002.094\
    9;12518 P003.0963;09803 P002.0943;12588 P002.0933;09578 P002.0952;12568 P002.0934;09950 P002.0\
    944;12712 P002.0935;12751 P002.0950;13005 P002.0936;13060 P002.0945;13364 P002.0937"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01955 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1226603) 33554432, degreeTerms% "01955 1;01965 \
    -1;04784 -1;07219 -1;07099 -1;09803 -1;07158 -1;09950 -1;11983 -1;13060 -1;06163 -1;12337 -1;0\
    8804 -1;12588 -1;08867 -1;12712 -1;12102 -1;13364 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01965 P002.0921;04784 P002.0938;06163 P002.0923;07099 P002.0939;08804 P002.0925;07158 P002.094\
    0;08867 P002.0927;11983 P002.0941;12102 P002.0929;07219 P002.0942;12337 P002.0931;09803 P002.0\
    943;12588 P002.0933;09950 P002.0944;12712 P002.0935;13060 P002.0945;13364 P002.0937"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01955 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (1080197) 67108864, degreeTerms% "01955 1;01961 -\
    1;05068 -1;09511 -1;07099 -1;09803 -1;08617 -1;12751 -1;11983 -1;13060 -1;06334 -1;12518 -1;08\
    804 -1;12588 -1;09155 -1;13005 -1;12102 -1;13364 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01961 P002.0921;05068 P002.0947;06334 P002.0924;07099 P002.0939;08804 P002.0925;08617 P002.094\
    8;09155 P002.0928;11983 P002.0941;12102 P002.0929;09511 P002.0949;12518 P003.0963;09803 P002.0\
    943;12588 P002.0933;12751 P002.0950;13005 P002.0936;13060 P002.0945;13364 P002.0937"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01955 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (8119) 33554432, degreeTerms% "01955 1;01958 -1;0\
    5208 -1;09578 -1;07158 -1;09950 -1;08617 -1;12751 -1;11983 -1;13060 -1;06397 -1;12568 -1;0886\
    7 -1;12712 -1;09155 -1;13005 -1;12102 -1;13364 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01958 P002.0921;05208 P002.0956;06397 P002.0926;07158 P002.0940;08867 P002.0927;08617 P002.094\
    8;09155 P002.0928;11983 P002.0941;12102 P002.0929;09578 P002.0952;12568 P002.0934;09950 P002.0\
    944;12712 P002.0935;12751 P002.0950;13005 P002.0936;13060 P002.0945;13364 P002.0937"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01955 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1311119) 67108864, degreeTerms% "01955 1;01970 \
    -1;04539 -1;12288 -1;06163 -1;12337 -1;06334 -1;12518 -1;08804 -1;12588 -1;06397 -1;12568 -1;0\
    8867 -1;12712 -1;09155 -1;13005 -1;12102 -1;13364 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01970 P002.0921;04539 R000.0223;06163 P002.0923;06334 P002.0924;08804 P002.0925;06397 P002.092\
    6;08867 P002.0927;09155 P002.0928;12102 P002.0929;12288 R004.1381;12337 P002.0931;12518 P003.0\
    963;12588 P002.0933;12568 P002.0934;12712 P002.0935;13005 P002.0936;13364 P002.0937"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06024 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-2189621) 67108864, degreeTerms% "06024 1;0\
    6030 -1;16520 -1;17288 -1;18624 -1;19529 -1;18627 -1;19540 -1;22903 -1;23267 -1;22075 -1;2\
    4281 -1;25852 -1;26745 -1;25861 -1;26763 -1;30449 -1;30932 -1;25125 -1;25155 -1;28256 -1;2\
    8312 -1;28265 -1;28331 -1;31342 -1;31691 -1;32050 -1;32121 -1;32200 -1;32321 -1;32204 -1;3\
    2325 -1;32411 -1;32517 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06030 R004.1301;16520 R004.1302;17288 R004.1303;18624 R004.1374;19529 R004.1305;18627 R004.137\
    5;19540 R004.1307;22903 R004.1308;23267 R004.1309;22075 R004.1310;24281 R004.1311;25852 R004.1\
    376;26745 R004.1313;25861 R004.1377;26763 R004.1315;30449 R004.1316;30932 R004.1317;25125 R004\
    .1367;25155 R004.1319;28256 R004.1368;28312 R004.1321;28265 R004.1369;28331 R004.1323;31342 R0\
    04.1324;31691 R004.1325;32050 R004.1326;32121 R004.1327;32200 R004.1328;32321 R004.1329;32204 \
    R004.1330;32325 R004.1331;32411 R004.1332;32517 R004.1333"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06024 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (2797081) 33554432, degreeTerms% "06024 1;06\
    029 -1;16722 -1;17288 -1;19391 -1;19529 -1;19395 -1;19540 -1;23208 -1;23267 -1;24164 -1;24\
    281 -1;26514 -1;26745 -1;26532 -1;26763 -1;30880 -1;30932 -1;24543 -1;25155 -1;27510 -1;28\
    312 -1;27527 -1;28331 -1;31639 -1;31691 -1;32078 -1;32121 -1;32255 -1;32321 -1;32259 -1;32\
    325 -1;32459 -1;32517 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06029 R004.1301;16722 R004.1334;17288 R004.1303;19391 R004.1335;19529 R004.1305;19395 R004.133\
    6;19540 R004.1307;23208 R004.1337;23267 R004.1309;24164 R004.1338;24281 R004.1311;26514 R004.1\
    339;26745 R004.1313;26532 R004.1340;26763 R004.1315;30880 R004.1341;30932 R004.1317;24543 R004\
    .1342;25155 R004.1319;27510 R004.1343;28312 R004.1321;27527 R004.1344;28331 R004.1323;31639 R0\
    04.1365;31691 R004.1325;32078 R004.1378;32121 R004.1327;32255 R004.1347;32321 R004.1329;32259 \
    R004.1348;32325 R004.1331;32459 R004.1349;32517 R004.1333"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06024 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-9073693) 67108864, degreeTerms% "06024 1;0\
    6028 -1;17991 -1;18624 -1;19391 -1;19529 -1;22665 -1;22903 -1;23208 -1;23267 -1;24675 -1;2\
    5852 -1;26514 -1;26745 -1;30406 -1;30449 -1;30880 -1;30932 -1;27398 -1;28256 -1;27510 -1;2\
    8312 -1;31299 -1;31342 -1;31639 -1;31691 -1;32151 -1;32200 -1;32255 -1;32321 -1;32363 -1;3\
    2411 -1;32459 -1;32517 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06028 R004.1301;17991 R004.1351;18624 R004.1374;19391 R004.1335;19529 R004.1305;22665 R004.135\
    2;22903 R004.1308;23208 R004.1337;23267 R004.1309;24675 R004.1353;25852 R004.1376;26514 R004.1\
    339;26745 R004.1313;30406 R004.1354;30449 R004.1316;30880 R004.1341;30932 R004.1317;27398 R004\
    .1355;28256 R004.1368;27510 R004.1343;28312 R004.1321;31299 R004.1366;31342 R004.1324;31639 R0\
    04.1365;31691 R004.1325;32151 R004.1379;32200 R004.1328;32255 R004.1347;32321 R004.1329;32363 \
    R004.1358;32411 R004.1332;32459 R004.1349;32517 R004.1333"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06024 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (107761) 67108864, degreeTerms% "06024 1;06027 -\
    1;18018 -1;18627 -1;19395 -1;19540 -1;22665 -1;22903 -1;23208 -1;23267 -1;24710 -1;25861 -1;26\
    532 -1;26763 -1;30406 -1;30449 -1;30880 -1;30932 -1;27410 -1;28265 -1;27527 -1;28331 -1;31299 \
    -1;31342 -1;31639 -1;31691 -1;32153 -1;32204 -1;32259 -1;32325 -1;32363 -1;32411 -1;32459 -1;3\
    2517 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06027 R004.1301;18018 R004.1370;18627 R004.1375;19395 R004.1336;19540 R004.1307;22665 R004.135\
    2;22903 R004.1308;23208 R004.1337;23267 R004.1309;24710 R004.1360;25861 R004.1377;26532 R004.1\
    340;26763 R004.1315;30406 R004.1354;30449 R004.1316;30880 R004.1341;30932 R004.1317;27410 R004\
    .1364;28265 R004.1369;27527 R004.1344;28331 R004.1323;31299 R004.1366;31342 R004.1324;31639 R0\
    04.1365;31691 R004.1325;32153 R004.1380;32204 R004.1330;32259 R004.1348;32325 R004.1331;32363 \
    R004.1358;32411 R004.1332;32459 R004.1349;32517 R004.1333"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06024 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-2584123) 33554432, degreeTerms% "06024 1;0\
    6026 -1;21639 -1;22075 -1;24164 -1;24281 -1;24675 -1;25852 -1;26514 -1;26745 -1;24710 -1;2\
    5861 -1;26532 -1;26763 -1;30406 -1;30449 -1;30880 -1;30932 -1;23497 -1;32050 -1;32078 -1;3\
    2121 -1;32151 -1;32200 -1;32255 -1;32321 -1;32153 -1;32204 -1;32259 -1;32325 -1;32363 -1;3\
    2411 -1;32459 -1;32517 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06026 R004.1301;21639 R004.1359;22075 R004.1310;24164 R004.1338;24281 R004.1311;24675 R004.135\
    3;25852 R004.1376;26514 R004.1339;26745 R004.1313;24710 R004.1360;25861 R004.1377;26532 R004.1\
    340;26763 R004.1315;30406 R004.1354;30449 R004.1316;30880 R004.1341;30932 R004.1317;23497 R004\
    .1361;32050 R004.1326;32078 R004.1378;32121 R004.1327;32151 R004.1379;32200 R004.1328;32255 R0\
    04.1347;32321 R004.1329;32153 R004.1380;32204 R004.1330;32259 R004.1348;32325 R004.1331;32363 \
    R004.1358;32411 R004.1332;32459 R004.1349;32517 R004.1333"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06024 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-2796577) 67108864, degreeTerms% "06024 1;0\
    6025 -1;22046 -1;25125 -1;24543 -1;25155 -1;27398 -1;28256 -1;27510 -1;28312 -1;27410 -1;2\
    8265 -1;27527 -1;28331 -1;31299 -1;31342 -1;31639 -1;31691 -1;23497 -1;32050 -1;32078 -1;3\
    2121 -1;32151 -1;32200 -1;32255 -1;32321 -1;32153 -1;32204 -1;32259 -1;32325 -1;32363 -1;3\
    2411 -1;32459 -1;32517 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06025 R004.1301;22046 R004.1363;25125 R004.1367;24543 R004.1342;25155 R004.1319;27398 R004.135\
    5;28256 R004.1368;27510 R004.1343;28312 R004.1321;27410 R004.1364;28265 R004.1369;27527 R004.1\
    344;28331 R004.1323;31299 R004.1366;31342 R004.1324;31639 R004.1365;31691 R004.1325;23497 R004\
    .1361;32050 R004.1326;32078 R004.1378;32121 R004.1327;32151 R004.1379;32200 R004.1328;32255 R0\
    04.1347;32321 R004.1329;32153 R004.1380;32204 R004.1330;32259 R004.1348;32325 R004.1331;32363 \
    R004.1358;32411 R004.1332;32459 R004.1349;32517 R004.1333"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06720
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06736


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00100 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-11029667) 67108864, degreeTerms% "00100 1;0010\
    6 -1;00317 -1;00560 -2;00706 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00106 P001.0443;00317 P001.0481;00560 P001.0478;00560 P001.0482;00706 P001.0480"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00100 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-5548107) 67108864, degreeTerms% "00100 1;00101 \
    -1;00373 -1;00560 -1;00638 -1;00706 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00101 P001.0569;00373 P001.0477;00560 P001.0478;00638 P001.0479;00706 P001.0480"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-5548107) 67108864, degreeTerms% "00100 1;00101 \
    -1;00373 -1;00560 -1;00638 -1;00706 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00305 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (21955) 4194304, degreeTerms% "00305 1;00318 -1;0\
    0893 -1;01463 -2;02293 -1;02452 -1;02843 -2;03357 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00318 P001.0481;00893 P001.0566;01463 P001.0524;01463 P001.0525;02293 P001.0526;02452 P003.096\
    5;02843 P001.0528;02843 P001.0570;03357 P001.0530"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00305 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (392119) 67108864, degreeTerms% "00305 1;0030\
    9 -1;01121 -1;01463 -1;02050 -1;02293 -1;02589 -1;02843 -1;03111 -1;03357 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00309 P001.0571;01121 P001.0572;01463 P001.0524;02050 P001.0532;02293 P001.0526;02589 P001.057\
    3;02843 P001.0528;03111 P001.0534;03357 P001.0530"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (392119) 67108864, degreeTerms% "00305 1;0030\
    9 -1;01121 -1;01463 -1;02050 -1;02293 -1;02589 -1;02843 -1;03111 -1;03357 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00305 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-4197693) 33554432, degreeTerms% "00305 1;00306 \
    -1;01986 -1;02452 -1;02589 -2;02843 -2;03111 -1;03357 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00306 P001.0481;01986 P001.0537;02452 P003.0965;02589 P001.0573;02843 P001.0528;02589 P001.053\
    6;02843 P001.0570;03111 P001.0534;03357 P001.0530"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01976 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2284495) 67108864, degreeTerms% "01976 1;01977 \
    -1;06036 -1;07224 -1;09524 -2;09824 -2;12757 -1;13066 -1;12300 -1;12350 -1;12530 -2;12609 -2;1\
    3012 -1;13371 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01977 P002.0921;06036 P002.0951;12300 R004.1381;07224 P002.0942;12350 P002.0931;09524 P002.094\
    9;12530 P002.0932;09824 P002.0943;12609 P002.0933;09524 P002.0952;12530 P002.0934;09824 P002.0\
    944;12609 P002.0935;12757 P002.0950;13012 P002.0936;13066 P002.0945;13371 P002.0937"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01976 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-579895) 33554432, degreeTerms% "01976 1;01983 -\
    1;04791 -1;07224 -1;07112 -2;09824 -2;11989 -1;13066 -1;06170 -1;12350 -1;08818 -2;12609 -2;12\
    109 -1;13371 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01983 P002.0921;04791 P002.0938;06170 P002.0923;07112 P002.0939;08818 P002.0925;07112 P002.094\
    0;08818 P002.0927;11989 P002.0941;12109 P002.0929;07224 P002.0942;12350 P002.0931;09824 P002.0\
    943;12609 P002.0933;09824 P002.0944;12609 P002.0935;13066 P002.0945;13371 P002.0937"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01976 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (207111) 67108864, degreeTerms% "01976 1;0197\
    9 -1;05103 -1;09524 -1;07112 -1;09824 -1;08631 -1;12757 -1;11989 -1;13066 -1;06355 -1;1253\
    0 -1;08818 -1;12609 -1;09168 -1;13012 -1;12109 -1;13371 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01979 P002.0946;05103 P002.0947;06355 P002.0924;07112 P002.0939;08818 P002.0925;08631 P002.094\
    8;09168 P002.0928;11989 P002.0941;12109 P002.0929;09524 P002.0949;12530 P002.0932;09824 P002.0\
    943;12609 P002.0933;12757 P002.0950;13012 P002.0936;13066 P002.0945;13371 P002.0937"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (207111) 67108864, degreeTerms% "01976 1;01979 -\
    1;05103 -1;09524 -1;07112 -1;09824 -1;08631 -1;12757 -1;11989 -1;13066 -1;06355 -1;12530 -1;08\
    818 -1;12609 -1;09168 -1;13012 -1;12109 -1;13371 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01976 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-534037) 16777216, degreeTerms% "01976 1;01987 \
    -1;04545 -1;12300 -1;06170 -1;12350 -1;06355 -2;12530 -2;08818 -2;12609 -2;09168 -1;13012 -1;1\
    2109 -1;13371 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01987 P002.0921;04545 R000.0223;06170 P002.0923;06355 P002.0924;08818 P002.0925;06355 P002.092\
    6;08818 P002.0927;09168 P002.0928;12109 P002.0929;12300 R004.1381;12350 P002.0931;12530 P002.0\
    932;12609 P002.0933;12530 P002.0934;12609 P002.0935;13012 P002.0936;13371 P002.0937"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06031 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-13465045) 67108864, degreeTerms% "06031 1;\
    06036 -1;16521 -1;17289 -1;18625 -2;19531 -2;22904 -1;23268 -1;22076 -1;24283 -1;25854 -2;\
    26748 -2;30450 -1;30933 -1;25126 -1;25157 -1;28257 -2;28314 -2;31343 -1;31692 -1;32051 -1;\
    32122 -1;32201 -2;32322 -2;32412 -1;32518 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06036 R004.1301;16521 R004.1302;17289 R004.1303;18625 R004.1374;19531 R004.1305;18625 R004.137\
    5;19531 R004.1307;22904 R004.1308;23268 R004.1309;22076 R004.1310;24283 R004.1311;25854 R004.1\
    376;26748 R004.1313;25854 R004.1377;26748 R004.1315;30450 R004.1316;30933 R004.1317;25126 R004\
    .1367;25157 R004.1319;28257 R004.1368;28314 R004.1321;28257 R004.1369;28314 R004.1323;31343 R0\
    04.1324;31692 R004.1325;32051 R004.1326;32122 R004.1327;32201 R004.1328;32322 R004.1329;32201 \
    R004.1330;32322 R004.1331;32412 R004.1332;32518 R004.1333"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06031 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-14203939) 67108864, degreeTerms% "06031 1;\
    06035 -1;16723 -1;17289 -1;19392 -2;19531 -2;23209 -1;23268 -1;24165 -1;24283 -1;26517 -2;\
    26748 -2;30881 -1;30933 -1;24544 -1;25157 -1;27512 -2;28314 -2;31640 -1;31692 -1;32079 -1;\
    32122 -1;32256 -2;32322 -2;32460 -1;32518 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06035 R004.1301;16723 R004.1334;17289 R004.1303;19392 R004.1335;19531 R004.1305;19392 R004.133\
    6;19531 R004.1307;23209 R004.1337;23268 R004.1309;24165 R004.1338;24283 R004.1311;26517 R004.1\
    339;26748 R004.1313;26517 R004.1340;26748 R004.1315;30881 R004.1341;30933 R004.1317;24544 R004\
    .1342;25157 R004.1319;27512 R004.1343;28314 R004.1321;27512 R004.1344;28314 R004.1323;31640 R0\
    04.1365;31692 R004.1325;32079 R004.1378;32122 R004.1327;32256 R004.1347;32322 R004.1329;32256 \
    R004.1348;32322 R004.1331;32460 R004.1349;32518 R004.1333"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06031 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1596775) 33554432, degreeTerms% "06031 1;0\
    6034 -1;17997 -1;18625 -1;19392 -1;19531 -1;22666 -1;22904 -1;23209 -1;23268 -1;24682 -1;2\
    5854 -1;26517 -1;26748 -1;30407 -1;30450 -1;30881 -1;30933 -1;27400 -1;28257 -1;27512 -1;2\
    8314 -1;31300 -1;31343 -1;31640 -1;31692 -1;32152 -1;32201 -1;32256 -1;32322 -1;32364 -1;3\
    2412 -1;32460 -1;32518 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06034 R004.1350;17997 R004.1351;18625 R004.1374;19392 R004.1335;19531 R004.1305;22666 R004.135\
    2;22904 R004.1308;23209 R004.1337;23268 R004.1309;24682 R004.1353;25854 R004.1376;26517 R004.1\
    339;26748 R004.1313;30407 R004.1354;30450 R004.1316;30881 R004.1341;30933 R004.1317;27400 R004\
    .1355;28257 R004.1368;27512 R004.1343;28314 R004.1321;31300 R004.1366;31343 R004.1324;31640 R0\
    04.1365;31692 R004.1325;32152 R004.1379;32201 R004.1328;32256 R004.1347;32322 R004.1329;32364 \
    R004.1358;32412 R004.1332;32460 R004.1349;32518 R004.1333"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1596775) 33554432, degreeTerms% "06031 1;0\
    6034 -1;17997 -1;18625 -1;19392 -1;19531 -1;22666 -1;22904 -1;23209 -1;23268 -1;24682 -1;2\
    5854 -1;26517 -1;26748 -1;30407 -1;30450 -1;30881 -1;30933 -1;27400 -1;28257 -1;27512 -1;2\
    8314 -1;31300 -1;31343 -1;31640 -1;31692 -1;32152 -1;32201 -1;32256 -1;32322 -1;32364 -1;3\
    2412 -1;32460 -1;32518 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows06736
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06752


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06031 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1283369) 67108864, degreeTerms% "06031 1;06033 \
    -1;21640 -1;22076 -1;24165 -1;24283 -1;24682 -2;25854 -2;26517 -2;26748 -2;30407 -1;30450 -1;3\
    0881 -1;30933 -1;23498 -1;32051 -1;32079 -1;32122 -1;32152 -2;32201 -2;32256 -2;32322 -2;3236\
    4 -1;32412 -1;32460 -1;32518 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06033 R004.1301;21640 R004.1359;22076 R004.1310;24165 R004.1338;24283 R004.1311;24682 R004.135\
    3;25854 R004.1376;26517 R004.1339;26748 R004.1313;24682 R004.1360;25854 R004.1377;26517 R004.1\
    340;26748 R004.1315;30407 R004.1354;30450 R004.1316;30881 R004.1341;30933 R004.1317;23498 R004\
    .1361;32051 R004.1326;32079 R004.1378;32122 R004.1327;32152 R004.1379;32201 R004.1328;32256 R0\
    04.1347;32322 R004.1329;32152 R004.1380;32201 R004.1330;32256 R004.1348;32322 R004.1331;32364 \
    R004.1358;32412 R004.1332;32460 R004.1349;32518 R004.1333"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06031 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-14055167) 67108864, degreeTerms% "06031 1;0\
    6032 -1;22047 -1;25126 -1;24544 -1;25157 -1;27400 -2;28257 -2;27512 -2;28314 -2;31300 -1;3\
    1343 -1;31640 -1;31692 -1;23498 -1;32051 -1;32079 -1;32122 -1;32152 -2;32201 -2;32256 -2;3\
    2322 -2;32364 -1;32412 -1;32460 -1;32518 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06032 R004.1301;22047 R004.1363;25126 R004.1367;24544 R004.1342;25157 R004.1319;27400 R004.135\
    5;28257 R004.1368;27512 R004.1343;28314 R004.1321;27400 R004.1364;28257 R004.1369;27512 R004.1\
    344;28314 R004.1323;31300 R004.1366;31343 R004.1324;31640 R004.1365;31692 R004.1325;23498 R004\
    .1361;32051 R004.1326;32079 R004.1378;32122 R004.1327;32152 R004.1379;32201 R004.1328;32256 R0\
    04.1347;32322 R004.1329;32152 R004.1380;32201 R004.1330;32256 R004.1348;32322 R004.1331;32364 \
    R004.1358;32412 R004.1332;32460 R004.1349;32518 R004.1333"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00329 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-487107) 16777216, degreeTerms% "00329 1;00349 -\
    1;00907 -1;01484 -1;01558 -1;02309 -1;02440 -1;02822 -1;02946 -1;03373 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00349 P001.0481;00907 P001.0523;01484 P001.0524;01558 P001.0525;02309 P001.0526;02440 P001.052\
    7;02822 P001.0528;02946 P001.0529;03373 P001.0530"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00329 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-529029) 16777216, degreeTerms% "00329 1;00339 -\
    1;01142 -1;01484 -1;02066 -1;02309 -1;02568 -1;02822 -1;03127 -1;03373 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00339 P001.0481;01142 P001.0572;01484 P001.0524;02066 P001.0532;02309 P001.0526;02568 P001.057\
    3;02822 P001.0528;03127 P001.0534;03373 P001.0530"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00329 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-2122719) 33554432, degreeTerms% "00329 1;00333 \
    -1;01184 -1;01558 -1;02066 -1;02309 -1;02644 -1;02946 -1;03127 -1;03373 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00333 P001.0481;01184 P001.0535;01558 P001.0525;02066 P001.0532;02309 P001.0526;02644 P001.053\
    6;02946 P001.0529;03127 P001.0534;03373 P001.0530"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00329 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-310227) 67108864, degreeTerms% "00329 1;00330 -\
    1;01879 -1;02440 -1;02568 -1;02822 -1;02644 -1;02946 -1;03127 -1;03373 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00330 P001.0481;01879 P001.0537;02440 P001.0527;02568 P001.0573;02822 P001.0528;02644 P001.053\
    6;02946 P001.0529;03127 P001.0534;03373 P001.0530"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01865 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (190879) 67108864, degreeTerms% "01865 1;0186\
    6 -1;06043 -1;07231 -1;09517 -1;09817 -1;09545 -1;09915 -1;12764 -1;13073 -1;12294 -1;1234\
    3 -1;12523 -1;12602 -1;12551 -1;12680 -1;12973 -1;13332 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01866 P002.0921;06043 P002.0951;12294 R004.1381;07231 P002.0942;12343 P002.0931;09517 P002.094\
    9;12523 P002.0932;09817 P002.0943;12602 P002.0933;09545 P002.0952;12551 P002.0934;09915 P002.0\
    944;12680 P002.0935;12764 P002.0950;12973 P002.0936;13073 P002.0945;13332 P002.0937"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01865 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-4795829) 67108864, degreeTerms% "01865 1;01875 \
    -1;04759 -1;07231 -1;07105 -1;09817 -1;07138 -1;09915 -1;11954 -1;13073 -1;06088 -1;12343 -1;0\
    8678 -1;12602 -1;08692 -1;12680 -1;12043 -1;13332 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01875 P002.0921;04759 P002.0938;06088 P002.0923;07105 P002.0939;08678 P002.0925;07138 P002.094\
    0;08692 P002.0927;11954 P002.0941;12043 P002.0929;07231 P002.0942;12343 P002.0931;09817 P002.0\
    943;12602 P002.0933;09915 P002.0944;12680 P002.0935;13073 P002.0945;13332 P002.0937"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01865 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-677319) 67108864, degreeTerms% "01865 1;01871 -\
    1;05089 -1;09517 -1;07105 -1;09817 -1;08557 -1;12764 -1;11954 -1;13073 -1;06229 -1;12523 -1;08\
    678 -1;12602 -1;09112 -1;12973 -1;12043 -1;13332 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01871 P002.0921;05089 P002.0947;06229 P002.0924;07105 P002.0939;08678 P002.0925;08557 P002.094\
    8;09112 P002.0928;11954 P002.0941;12043 P002.0929;09517 P002.0949;12523 P002.0932;09817 P002.0\
    943;12602 P002.0933;12764 P002.0950;12973 P002.0936;13073 P002.0945;13332 P002.0937"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01865 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-914043) 33554432, degreeTerms% "01865 1;01868 -\
    1;05187 -1;09545 -1;07138 -1;09915 -1;08557 -1;12764 -1;11954 -1;13073 -1;06250 -1;12551 -1;08\
    692 -1;12680 -1;09112 -1;12973 -1;12043 -1;13332 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01868 P002.0921;05187 P002.0956;06250 P002.0926;07138 P002.0940;08692 P002.0927;08557 P002.094\
    8;09112 P002.0928;11954 P002.0941;12043 P002.0929;09545 P002.0952;12551 P002.0934;09915 P002.0\
    944;12680 P002.0935;12764 P002.0950;12973 P002.0936;13073 P002.0945;13332 P002.0937"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01865 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (38169) 8388608, degreeTerms% "01865 1;01880 -1;\
    04504 -1;12294 -1;06088 -1;12343 -1;06229 -1;12523 -1;08678 -1;12602 -1;06250 -1;12551 -1;0869\
    2 -1;12680 -1;09112 -1;12973 -1;12043 -1;13332 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01880 P002.0921;04504 R000.0223;06088 P002.0923;06229 P002.0924;08678 P002.0925;06250 P002.092\
    6;08692 P002.0927;09112 P002.0928;12043 P002.0929;12294 R004.1381;12343 P002.0931;12523 P002.0\
    932;12602 P002.0933;12551 P002.0934;12680 P002.0935;12973 P002.0936;13332 P002.0937"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06037 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-18531) 524288, degreeTerms% "06037 1;0604\
    3 -1;16522 -1;17290 -1;18626 -1;19532 -1;18628 -1;19541 -1;22905 -1;23269 -1;22070 -1;2428\
    2 -1;25853 -1;26747 -1;25857 -1;26759 -1;30451 -1;30934 -1;25127 -1;25158 -1;28258 -1;2831\
    5 -1;28266 -1;28332 -1;31344 -1;31693 -1;32052 -1;32123 -1;32202 -1;32323 -1;32205 -1;3232\
    6 -1;32413 -1;32519 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06043 R004.1301;16522 R004.1302;17290 R004.1303;18626 R004.1374;19532 R004.1305;18628 R004.137\
    5;19541 R004.1307;22905 R004.1308;23269 R004.1309;22070 R004.1310;24282 R004.1311;25853 R004.1\
    376;26747 R004.1313;25857 R004.1377;26759 R004.1315;30451 R004.1316;30934 R004.1317;25127 R004\
    .1367;25158 R004.1319;28258 R004.1368;28315 R004.1321;28266 R004.1369;28332 R004.1323;31344 R0\
    04.1324;31693 R004.1325;32052 R004.1326;32123 R004.1327;32202 R004.1328;32323 R004.1329;32205 \
    R004.1330;32326 R004.1331;32413 R004.1332;32519 R004.1333"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06037 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-2187359) 33554432, degreeTerms% "06037 1;0\
    6042 -1;16724 -1;17290 -1;19393 -1;19532 -1;19397 -1;19541 -1;23210 -1;23269 -1;24160 -1;2\
    4282 -1;26516 -1;26747 -1;26528 -1;26759 -1;30882 -1;30934 -1;24545 -1;25158 -1;27513 -1;2\
    8315 -1;27528 -1;28332 -1;31641 -1;31693 -1;32062 -1;32123 -1;32257 -1;32323 -1;32260 -1;3\
    2326 -1;32461 -1;32519 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06042 R004.1301;16724 R004.1334;17290 R004.1303;19393 R004.1335;19532 R004.1305;19397 R004.133\
    6;19541 R004.1307;23210 R004.1337;23269 R004.1309;24160 R004.1338;24282 R004.1311;26516 R004.1\
    339;26747 R004.1313;26528 R004.1340;26759 R004.1315;30882 R004.1341;30934 R004.1317;24545 R004\
    .1371;25158 R004.1319;27513 R004.1343;28315 R004.1321;27528 R004.1344;28332 R004.1323;31641 R0\
    04.1365;31693 R004.1325;32062 R004.1346;32123 R004.1327;32257 R004.1347;32323 R004.1329;32260 \
    R004.1348;32326 R004.1331;32461 R004.1349;32519 R004.1333"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06037 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-3047421) 67108864, degreeTerms% "06037 1;0\
    6041 -1;17996 -1;18626 -1;19393 -1;19532 -1;22667 -1;22905 -1;23210 -1;23269 -1;24679 -1;2\
    5853 -1;26516 -1;26747 -1;30408 -1;30451 -1;30882 -1;30934 -1;27399 -1;28258 -1;27513 -1;2\
    8315 -1;31301 -1;31344 -1;31641 -1;31693 -1;32133 -1;32202 -1;32257 -1;32323 -1;32365 -1;3\
    2413 -1;32461 -1;32519 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06041 R004.1301;17996 R004.1351;18626 R004.1374;19393 R004.1335;19532 R004.1305;22667 R004.135\
    2;22905 R004.1308;23210 R004.1337;23269 R004.1309;24679 R004.1353;25853 R004.1376;26516 R004.1\
    339;26747 R004.1313;30408 R004.1354;30451 R004.1316;30882 R004.1341;30934 R004.1317;27399 R004\
    .1355;28258 R004.1368;27513 R004.1343;28315 R004.1321;31301 R004.1366;31344 R004.1324;31641 R0\
    04.1365;31693 R004.1325;32133 R004.1357;32202 R004.1328;32257 R004.1347;32323 R004.1329;32365 \
    R004.1358;32413 R004.1332;32461 R004.1349;32519 R004.1333"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06037 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (501529) 33554432, degreeTerms% "06037 1;06040 -\
    1;18017 -1;18628 -1;19397 -1;19541 -1;22667 -1;22905 -1;23210 -1;23269 -1;24704 -1;25857 -1;26\
    528 -1;26759 -1;30408 -1;30451 -1;30882 -1;30934 -1;27404 -1;28266 -1;27528 -1;28332 -1;31301 \
    -1;31344 -1;31641 -1;31693 -1;32136 -1;32205 -1;32260 -1;32326 -1;32365 -1;32413 -1;32461 -1;3\
    2519 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06040 R004.1301;18017 R004.1370;18628 R004.1375;19397 R004.1336;19541 R004.1307;22667 R004.135\
    2;22905 R004.1308;23210 R004.1337;23269 R004.1309;24704 R004.1360;25857 R004.1377;26528 R004.1\
    340;26759 R004.1315;30408 R004.1354;30451 R004.1316;30882 R004.1341;30934 R004.1317;27404 R004\
    .1364;28266 R004.1369;27528 R004.1344;28332 R004.1323;31301 R004.1366;31344 R004.1324;31641 R0\
    04.1365;31693 R004.1325;32136 R004.1362;32205 R004.1330;32260 R004.1348;32326 R004.1331;32365 \
    R004.1358;32413 R004.1332;32461 R004.1349;32519 R004.1333"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06037 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (562215) 67108864, degreeTerms% "06037 1;06039 -\
    1;21630 -1;22070 -1;24160 -1;24282 -1;24679 -1;25853 -1;26516 -1;26747 -1;24704 -1;25857 -1;26\
    528 -1;26759 -1;30408 -1;30451 -1;30882 -1;30934 -1;23485 -1;32052 -1;32062 -1;32123 -1;32133 \
    -1;32202 -1;32257 -1;32323 -1;32136 -1;32205 -1;32260 -1;32326 -1;32365 -1;32413 -1;32461 -1;3\
    2519 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06039 R004.1301;21630 R004.1359;22070 R004.1310;24160 R004.1338;24282 R004.1311;24679 R004.135\
    3;25853 R004.1376;26516 R004.1339;26747 R004.1313;24704 R004.1360;25857 R004.1377;26528 R004.1\
    340;26759 R004.1315;30408 R004.1354;30451 R004.1316;30882 R004.1341;30934 R004.1317;23485 R004\
    .1361;32052 R004.1326;32062 R004.1346;32123 R004.1327;32133 R004.1357;32202 R004.1328;32257 R0\
    04.1347;32323 R004.1329;32136 R004.1362;32205 R004.1330;32260 R004.1348;32326 R004.1331;32365 \
    R004.1358;32413 R004.1332;32461 R004.1349;32519 R004.1333"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06752
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06768


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06037 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-165615) 16777216, degreeTerms% "06037 1;06038 -\
    1;22041 -1;25127 -1;24545 -1;25158 -1;27399 -1;28258 -1;27513 -1;28315 -1;27404 -1;28266 -1;27\
    528 -1;28332 -1;31301 -1;31344 -1;31641 -1;31693 -1;23485 -1;32052 -1;32062 -1;32123 -1;32133 \
    -1;32202 -1;32257 -1;32323 -1;32136 -1;32205 -1;32260 -1;32326 -1;32365 -1;32413 -1;32461 -1;3\
    2519 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06038 R004.1301;22041 R004.1363;25127 R004.1367;24545 R004.1371;25158 R004.1319;27399 R004.135\
    5;28258 R004.1368;27513 R004.1343;28315 R004.1321;27404 R004.1364;28266 R004.1369;27528 R004.1\
    344;28332 R004.1323;31301 R004.1366;31344 R004.1324;31641 R004.1365;31693 R004.1325;23485 R004\
    .1361;32052 R004.1326;32062 R004.1346;32123 R004.1327;32133 R004.1357;32202 R004.1328;32257 R0\
    04.1347;32323 R004.1329;32136 R004.1362;32205 R004.1330;32260 R004.1348;32326 R004.1331;32365 \
    R004.1358;32413 R004.1332;32461 R004.1349;32519 R004.1333"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00092 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2726735) 33554432, degreeTerms% "00092 1;00093 \
    -1;00383 -1;00550 -1;00644 -1;00697 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00093 P001.0443;00383 P001.0483;00550 P001.0482;00644 P001.0479;00697 P001.0480"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00092 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-11259031) 67108864, degreeTerms% "00092 1;0010\
    1 -1;00308 -1;00550 -1;00544 -1;00697 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00101 P001.0443;00308 P001.0481;00544 P001.0478;00550 P001.0482;00697 P001.0480"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00092 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-4269325) 67108864, degreeTerms% "00092 1;00096 \
    -1;00367 -1;00644 -1;00544 -1;00697 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00096 P001.0443;00367 P001.0477;00544 P001.0478;00644 P001.0479;00697 P001.0480"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00364 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1142585) 33554432, degreeTerms% "00364 1;00384 \
    -1;00926 -1;01500 -1;01579 -1;02325 -1;02464 -1;02885 -1;03001 -1;03444 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00384 P001.0481;00926 P001.0566;01500 P001.0524;01579 P001.0525;02325 P001.0526;02464 P003.096\
    5;02885 P001.0528;03001 P001.0529;03444 P001.0530"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00364 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-154301) 4194304, degreeTerms% "00364 1;0037\
    4 -1;01123 -1;01500 -1;02087 -1;02325 -1;02592 -1;02885 -1;03198 -1;03444 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00374 P001.0481;01123 P001.0531;01500 P001.0524;02087 P001.0532;02325 P001.0526;02592 P001.053\
    3;02885 P001.0528;03198 P001.0534;03444 P001.0530"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00364 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-32445) 16777216, degreeTerms% "00364 1;0036\
    8 -1;01205 -1;01579 -1;02087 -1;02325 -1;02741 -1;03001 -1;03198 -1;03444 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00368 P001.0481;01205 P001.0535;01579 P001.0525;02087 P001.0532;02325 P001.0526;02741 P001.053\
    6;03001 P001.0529;03198 P001.0534;03444 P001.0530"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00364 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-669075) 16777216, degreeTerms% "00364 1;00365 -\
    1;02006 -1;02464 -1;02592 -1;02885 -1;02741 -1;03001 -1;03198 -1;03444 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00365 P001.0481;02006 P001.0537;02464 P003.0965;02592 P001.0533;02885 P001.0528;02741 P001.053\
    6;03001 P001.0529;03198 P001.0534;03444 P001.0530"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01992 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1377269) 67108864, degreeTerms% "01992 1;01993 \
    -1;06050 -1;07244 -1;09524 -1;09838 -1;09584 -1;09964 -1;12794 -1;13103 -1;12305 -1;12355 -1;1\
    2530 -1;12623 -1;12575 -1;12719 -1;13018 -1;13377 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01993 P002.0921;06050 P002.0951;12305 R004.1381;07244 P002.0942;12355 P002.0931;09524 P003.096\
    0;12530 P003.0963;09838 P002.0943;12623 P002.0933;09584 P002.0952;12575 P003.0964;09964 P002.0\
    944;12719 P002.0935;12794 P002.0950;13018 P002.0936;13103 P002.0945;13377 P002.0937"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01992 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-54975) 8388608, degreeTerms% "01992 1;02002 -1;\
    04811 -1;07244 -1;07119 -1;09838 -1;07171 -1;09964 -1;11995 -1;13103 -1;06183 -1;12355 -1;0883\
    2 -1;12623 -1;08881 -1;12719 -1;12126 -1;13377 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02002 P002.0921;04811 P002.0938;06183 P002.0923;07119 P002.0939;08832 P002.0925;07171 P002.094\
    0;08881 P002.0927;11995 P002.0941;12126 P002.0929;07244 P002.0942;12355 P002.0931;09838 P002.0\
    943;12623 P002.0933;09964 P002.0944;12719 P002.0935;13103 P002.0945;13377 P002.0937"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01992 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (119989) 16777216, degreeTerms% "01992 1;01998 -\
    1;05075 -1;09524 -1;07119 -1;09838 -1;08603 -1;12794 -1;11995 -1;13103 -1;06341 -1;12530 -1;08\
    832 -1;12623 -1;09148 -1;13018 -1;12126 -1;13377 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01998 P002.0921;05075 P002.0947;06341 P002.0924;07119 P002.0939;08832 P002.0925;08603 P002.094\
    8;09148 P002.0928;11995 P002.0941;12126 P002.0929;09524 P003.0960;12530 P003.0963;09838 P002.0\
    943;12623 P002.0933;12794 P002.0950;13018 P002.0936;13103 P002.0945;13377 P002.0937"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01992 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1226041) 67108864, degreeTerms% "01992 1;0\
    1995 -1;05138 -1;09584 -1;07171 -1;09964 -1;08603 -1;12794 -1;11995 -1;13103 -1;06376 -1;1\
    2575 -1;08881 -1;12719 -1;09148 -1;13018 -1;12126 -1;13377 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01995 P002.0921;05138 P002.0956;06376 P002.0926;07171 P002.0940;08881 P002.0927;08603 P002.094\
    8;09148 P002.0928;11995 P002.0941;12126 P002.0929;09584 P002.0952;12575 P003.0964;09964 P002.0\
    944;12719 P002.0935;12794 P002.0950;13018 P002.0936;13103 P002.0945;13377 P002.0937"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01992 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1342803) 33554432, degreeTerms% "01992 1;0\
    2007 -1;04550 -1;12305 -1;06183 -1;12355 -1;06341 -1;12530 -1;08832 -1;12623 -1;06376 -1;1\
    2575 -1;08881 -1;12719 -1;09148 -1;13018 -1;12126 -1;13377 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02007 P002.0921;04550 R000.0223;06183 P002.0923;06341 P002.0924;08832 P002.0925;06376 P002.092\
    6;08881 P002.0927;09148 P002.0928;12126 P002.0929;12305 R004.1381;12355 P002.0931;12530 P003.0\
    963;12623 P002.0933;12575 P003.0964;12719 P002.0935;13018 P002.0936;13377 P002.0937"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06044 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-444457) 67108864, degreeTerms% "06044 1;06\
    050 -1;16523 -1;17291 -1;18625 -1;19534 -1;18629 -1;19543 -1;22906 -1;23272 -1;22077 -1;24\
    284 -1;25854 -1;26750 -1;25862 -1;26765 -1;30452 -1;30935 -1;25130 -1;25162 -1;28263 -1;28\
    320 -1;28270 -1;28337 -1;31345 -1;31694 -1;32053 -1;32124 -1;32203 -1;32324 -1;32206 -1;32\
    327 -1;32414 -1;32520 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06050 R004.1301;16523 R004.1302;17291 R004.1303;18625 R004.1304;19534 R004.1305;18629 R004.137\
    5;19543 R004.1307;22906 R004.1308;23272 R004.1309;22077 R004.1310;24284 R004.1311;25854 R004.1\
    312;26750 R004.1313;25862 R004.1377;26765 R004.1315;30452 R004.1316;30935 R004.1317;25130 R004\
    .1367;25162 R004.1319;28263 R004.1368;28320 R004.1321;28270 R004.1369;28337 R004.1323;31345 R0\
    04.1324;31694 R004.1325;32053 R004.1326;32124 R004.1327;32203 R004.1328;32324 R004.1329;32206 \
    R004.1330;32327 R004.1331;32414 R004.1332;32520 R004.1333"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06044 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (522455) 67108864, degreeTerms% "06044 1;06049 -\
    1;16728 -1;17291 -1;19394 -1;19534 -1;19398 -1;19543 -1;23211 -1;23272 -1;24168 -1;24284 -1;26\
    519 -1;26750 -1;26534 -1;26765 -1;30886 -1;30935 -1;24548 -1;25162 -1;27517 -1;28320 -1;27532 \
    -1;28337 -1;31645 -1;31694 -1;32080 -1;32124 -1;32258 -1;32324 -1;32261 -1;32327 -1;32462 -1;3\
    2520 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06049 R004.1301;16728 R004.1334;17291 R004.1303;19394 R004.1335;19534 R004.1305;19398 R004.133\
    6;19543 R004.1307;23211 R004.1337;23272 R004.1309;24168 R004.1338;24284 R004.1311;26519 R004.1\
    339;26750 R004.1313;26534 R004.1340;26765 R004.1315;30886 R004.1341;30935 R004.1317;24548 R004\
    .1342;25162 R004.1319;27517 R004.1343;28320 R004.1321;27532 R004.1344;28337 R004.1323;31645 R0\
    04.1365;31694 R004.1325;32080 R004.1378;32124 R004.1327;32258 R004.1347;32324 R004.1329;32261 \
    R004.1348;32327 R004.1331;32462 R004.1349;32520 R004.1333"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06044 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (3515) 2097152, degreeTerms% "06044 1;06048 \
    -1;17992 -1;18625 -1;19394 -1;19534 -1;22668 -1;22906 -1;23211 -1;23272 -1;24676 -1;25854 \
    -1;26519 -1;26750 -1;30412 -1;30452 -1;30886 -1;30935 -1;27400 -1;28263 -1;27517 -1;28320 \
    -1;31305 -1;31345 -1;31645 -1;31694 -1;32152 -1;32203 -1;32258 -1;32324 -1;32366 -1;32414 \
    -1;32462 -1;32520 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06048 R004.1301;17992 R004.1351;18625 R004.1304;19394 R004.1335;19534 R004.1305;22668 R004.135\
    2;22906 R004.1308;23211 R004.1337;23272 R004.1309;24676 R004.1353;25854 R004.1312;26519 R004.1\
    339;26750 R004.1313;30412 R004.1354;30452 R004.1316;30886 R004.1341;30935 R004.1317;27400 R004\
    .1372;28263 R004.1368;27517 R004.1343;28320 R004.1321;31305 R004.1366;31345 R004.1324;31645 R0\
    04.1365;31694 R004.1325;32152 R004.1357;32203 R004.1328;32258 R004.1347;32324 R004.1329;32366 \
    R004.1358;32414 R004.1332;32462 R004.1349;32520 R004.1333"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06768
end
end

/- ENReplay.Batches.Degree.B0106 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows06784


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06044 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-527209) 16777216, degreeTerms% "06044 1;06047 -\
    1;18003 -1;18629 -1;19398 -1;19543 -1;22668 -1;22906 -1;23211 -1;23272 -1;24689 -1;25862 -1;26\
    534 -1;26765 -1;30412 -1;30452 -1;30886 -1;30935 -1;27411 -1;28270 -1;27532 -1;28337 -1;31305 \
    -1;31345 -1;31645 -1;31694 -1;32154 -1;32206 -1;32261 -1;32327 -1;32366 -1;32414 -1;32462 -1;3\
    2520 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06047 R004.1301;18003 R004.1370;18629 R004.1375;19398 R004.1336;19543 R004.1307;22668 R004.135\
    2;22906 R004.1308;23211 R004.1337;23272 R004.1309;24689 R004.1360;25862 R004.1377;26534 R004.1\
    340;26765 R004.1315;30412 R004.1354;30452 R004.1316;30886 R004.1341;30935 R004.1317;27411 R004\
    .1364;28270 R004.1369;27532 R004.1344;28337 R004.1323;31305 R004.1366;31345 R004.1324;31645 R0\
    04.1365;31694 R004.1325;32154 R004.1380;32206 R004.1330;32261 R004.1348;32327 R004.1331;32366 \
    R004.1358;32414 R004.1332;32462 R004.1349;32520 R004.1333"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06044 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1216291) 67108864, degreeTerms% "06044 1;06\
    046 -1;21641 -1;22077 -1;24168 -1;24284 -1;24676 -1;25854 -1;26519 -1;26750 -1;24689 -1;25\
    862 -1;26534 -1;26765 -1;30412 -1;30452 -1;30886 -1;30935 -1;23499 -1;32053 -1;32080 -1;32\
    124 -1;32152 -1;32203 -1;32258 -1;32324 -1;32154 -1;32206 -1;32261 -1;32327 -1;32366 -1;32\
    414 -1;32462 -1;32520 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06046 R004.1301;21641 R004.1359;22077 R004.1310;24168 R004.1338;24284 R004.1311;24676 R004.135\
    3;25854 R004.1312;26519 R004.1339;26750 R004.1313;24689 R004.1360;25862 R004.1377;26534 R004.1\
    340;26765 R004.1315;30412 R004.1354;30452 R004.1316;30886 R004.1341;30935 R004.1317;23499 R004\
    .1361;32053 R004.1326;32080 R004.1378;32124 R004.1327;32152 R004.1357;32203 R004.1328;32258 R0\
    04.1347;32324 R004.1329;32154 R004.1380;32206 R004.1330;32261 R004.1348;32327 R004.1331;32366 \
    R004.1358;32414 R004.1332;32462 R004.1349;32520 R004.1333"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06044 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-103529) 8388608, degreeTerms% "06044 1;0604\
    5 -1;22048 -1;25130 -1;24548 -1;25162 -1;27400 -1;28263 -1;27517 -1;28320 -1;27411 -1;2827\
    0 -1;27532 -1;28337 -1;31305 -1;31345 -1;31645 -1;31694 -1;23499 -1;32053 -1;32080 -1;3212\
    4 -1;32152 -1;32203 -1;32258 -1;32324 -1;32154 -1;32206 -1;32261 -1;32327 -1;32366 -1;3241\
    4 -1;32462 -1;32520 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06045 R004.1301;22048 R004.1363;25130 R004.1367;24548 R004.1342;25162 R004.1319;27400 R004.137\
    2;28263 R004.1368;27517 R004.1343;28320 R004.1321;27411 R004.1364;28270 R004.1369;27532 R004.1\
    344;28337 R004.1323;31305 R004.1366;31345 R004.1324;31645 R004.1365;31694 R004.1325;23499 R004\
    .1361;32053 R004.1326;32080 R004.1378;32124 R004.1327;32152 R004.1357;32203 R004.1328;32258 R0\
    04.1347;32324 R004.1329;32154 R004.1380;32206 R004.1330;32261 R004.1348;32327 R004.1331;32366 \
    R004.1358;32414 R004.1332;32462 R004.1349;32520 R004.1333"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00399 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-2160269) 67108864, degreeTerms% "00399 1;00412 \
    -1;00944 -1;01621 -2;02362 -1;02427 -1;02927 -2;03465 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00412 P001.0481;00944 P001.0523;01621 P001.0524;01621 P001.0525;02362 P001.0526;02427 P001.057\
    7;02927 P001.0528;02927 P001.0570;03465 P001.0530"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00399 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-593889) 16777216, degreeTerms% "00399 1;00403 -\
    1;01239 -1;01621 -1;02150 -1;02362 -1;02623 -1;02927 -1;03219 -1;03465 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00403 P001.0571;01239 P001.0572;01621 P001.0524;02150 P001.0532;02362 P001.0526;02623 P001.057\
    3;02927 P001.0528;03219 P001.0534;03465 P001.0530"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-593889) 16777216, degreeTerms% "00399 1;00403 -\
    1;01239 -1;01621 -1;02150 -1;02362 -1;02623 -1;02927 -1;03219 -1;03465 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00399 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-83707) 4194304, degreeTerms% "00399 1;00400 -1;\
    01843 -1;02427 -1;02623 -2;02927 -2;03219 -1;03465 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00400 P001.0481;01843 P001.0537;02427 P001.0577;02623 P001.0573;02927 P001.0528;02623 P001.053\
    6;02927 P001.0570;03219 P001.0534;03465 P001.0530"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01833 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-946657) 67108864, degreeTerms% "01833 1;01834 -\
    1;06056 -1;07250 -1;09538 -2;09908 -2;12800 -1;13109 -1;12320 -1;12374 -1;12546 -2;12673 -2;12\
    961 -1;13320 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01834 P002.0921;06056 P002.0951;12320 R004.1382;07250 P002.0942;12374 P002.0931;09538 P002.094\
    9;12546 P002.0953;09908 P002.0943;12673 P002.0933;09538 P002.0952;12546 P002.0954;09908 P002.0\
    944;12673 P002.0935;12800 P002.0950;12961 P002.0936;13109 P002.0945;13320 P002.0937"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01833 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1654853) 67108864, degreeTerms% "01833 1;01840 \
    -1;04753 -1;07250 -1;07131 -2;09908 -2;11944 -1;13109 -1;06070 -1;12374 -1;08657 -2;12673 -2;1\
    2020 -1;13320 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01840 P002.0921;04753 P002.0938;06070 P002.0923;07131 P002.0939;08657 P002.0925;07131 P002.094\
    0;08657 P002.0927;11944 P002.0941;12020 P002.0929;07250 P002.0942;12374 P002.0931;09908 P002.0\
    943;12673 P002.0933;09908 P002.0944;12673 P002.0935;13109 P002.0945;13320 P002.0937"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01833 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-208917) 33554432, degreeTerms% "01833 1;01836 -\
    1;05173 -1;09538 -1;07131 -1;09908 -1;08539 -1;12800 -1;11944 -1;13109 -1;06208 -1;12546 -1;08\
    657 -1;12673 -1;09089 -1;12961 -1;12020 -1;13320 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01836 P002.0946;05173 P002.0947;06208 P002.0924;07131 P002.0939;08657 P002.0925;08539 P002.094\
    8;09089 P002.0928;11944 P002.0941;12020 P002.0929;09538 P002.0949;12546 P002.0953;09908 P002.0\
    943;12673 P002.0933;12800 P002.0950;12961 P002.0936;13109 P002.0945;13320 P002.0937"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-208917) 33554432, degreeTerms% "01833 1;01836 \
    -1;05173 -1;09538 -1;07131 -1;09908 -1;08539 -1;12800 -1;11944 -1;13109 -1;06208 -1;12546 -1;0\
    8657 -1;12673 -1;09089 -1;12961 -1;12020 -1;13320 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01833 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1085071) 67108864, degreeTerms% "01833 1;0\
    1844 -1;04493 -1;12320 -1;06070 -1;12374 -1;06208 -2;12546 -2;08657 -2;12673 -2;09089 -1;1\
    2961 -1;12020 -1;13320 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01844 P002.0921;04493 R000.0223;06070 P002.0923;06208 P002.0924;08657 P002.0925;06208 P002.092\
    6;08657 P002.0927;09089 P002.0928;12020 P002.0929;12320 R004.1382;12374 P002.0931;12546 P002.0\
    953;12673 P002.0933;12546 P002.0954;12673 P002.0935;12961 P002.0936;13320 P002.0937"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06051 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1626631) 67108864, degreeTerms% "06051 1;0\
    6056 -1;16524 -1;17292 -1;18631 -2;19544 -2;22909 -1;23273 -1;22068 -1;24286 -1;25856 -2;2\
    6758 -2;30453 -1;30936 -1;25132 -1;25171 -1;28272 -2;28339 -2;31346 -1;31695 -1;32054 -1;3\
    2125 -1;32207 -2;32328 -2;32415 -1;32521 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06056 R004.1301;16524 R004.1302;17292 R004.1303;18631 R004.1374;19544 R004.1305;18631 R004.137\
    5;19544 R004.1307;22909 R004.1308;23273 R004.1309;22068 R004.1310;24286 R004.1311;25856 R004.1\
    376;26758 R004.1313;25856 R004.1377;26758 R004.1315;30453 R004.1316;30936 R004.1317;25132 R004\
    .1367;25171 R004.1319;28272 R004.1368;28339 R004.1321;28272 R004.1369;28339 R004.1323;31346 R0\
    04.1324;31695 R004.1325;32054 R004.1326;32125 R004.1327;32207 R004.1328;32328 R004.1329;32207 \
    R004.1330;32328 R004.1331;32415 R004.1332;32521 R004.1333"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06051 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-132595) 16777216, degreeTerms% "06051 1;06055 \
    -1;16729 -1;17292 -1;19400 -2;19544 -2;23213 -1;23273 -1;24159 -1;24286 -1;26527 -2;26758 -2;3\
    0887 -1;30936 -1;24549 -1;25171 -1;27534 -2;28339 -2;31646 -1;31695 -1;32057 -1;32125 -1;3226\
    2 -2;32328 -2;32463 -1;32521 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06055 R004.1301;16729 R004.1334;17292 R004.1303;19400 R004.1335;19544 R004.1305;19400 R004.133\
    6;19544 R004.1307;23213 R004.1337;23273 R004.1309;24159 R004.1338;24286 R004.1311;26527 R004.1\
    339;26758 R004.1313;26527 R004.1340;26758 R004.1315;30887 R004.1341;30936 R004.1317;24549 R004\
    .1371;25171 R004.1319;27534 R004.1343;28339 R004.1321;27534 R004.1344;28339 R004.1323;31646 R0\
    04.1365;31695 R004.1325;32057 R004.1346;32125 R004.1327;32262 R004.1347;32328 R004.1329;32262 \
    R004.1348;32328 R004.1331;32463 R004.1349;32521 R004.1333"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06051 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-96491) 4194304, degreeTerms% "06051 1;0605\
    4 -1;18016 -1;18631 -1;19400 -1;19544 -1;22671 -1;22909 -1;23213 -1;23273 -1;24701 -1;2585\
    6 -1;26527 -1;26758 -1;30413 -1;30453 -1;30887 -1;30936 -1;27403 -1;28272 -1;27534 -1;2833\
    9 -1;31306 -1;31346 -1;31646 -1;31695 -1;32128 -1;32207 -1;32262 -1;32328 -1;32367 -1;3241\
    5 -1;32463 -1;32521 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06054 R004.1350;18016 R004.1351;18631 R004.1374;19400 R004.1335;19544 R004.1305;22671 R004.135\
    2;22909 R004.1308;23213 R004.1337;23273 R004.1309;24701 R004.1353;25856 R004.1376;26527 R004.1\
    339;26758 R004.1313;30413 R004.1354;30453 R004.1316;30887 R004.1341;30936 R004.1317;27403 R004\
    .1355;28272 R004.1368;27534 R004.1343;28339 R004.1321;31306 R004.1366;31346 R004.1324;31646 R0\
    04.1365;31695 R004.1325;32128 R004.1357;32207 R004.1328;32262 R004.1347;32328 R004.1329;32367 \
    R004.1358;32415 R004.1332;32463 R004.1349;32521 R004.1333"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-96491) 4194304, degreeTerms% "06051 1;0605\
    4 -1;18016 -1;18631 -1;19400 -1;19544 -1;22671 -1;22909 -1;23213 -1;23273 -1;24701 -1;2585\
    6 -1;26527 -1;26758 -1;30413 -1;30453 -1;30887 -1;30936 -1;27403 -1;28272 -1;27534 -1;2833\
    9 -1;31306 -1;31346 -1;31646 -1;31695 -1;32128 -1;32207 -1;32262 -1;32328 -1;32367 -1;3241\
    5 -1;32463 -1;32521 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows06784
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06800


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06051 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1912447) 33554432, degreeTerms% "06051 1;06053 \
    -1;21627 -1;22068 -1;24159 -1;24286 -1;24701 -2;25856 -2;26527 -2;26758 -2;30413 -1;30453 -1;3\
    0887 -1;30936 -1;23482 -1;32054 -1;32057 -1;32125 -1;32128 -2;32207 -2;32262 -2;32328 -2;3236\
    7 -1;32415 -1;32463 -1;32521 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06053 R004.1301;21627 R004.1359;22068 R004.1310;24159 R004.1338;24286 R004.1311;24701 R004.135\
    3;25856 R004.1376;26527 R004.1339;26758 R004.1313;24701 R004.1360;25856 R004.1377;26527 R004.1\
    340;26758 R004.1315;30413 R004.1354;30453 R004.1316;30887 R004.1341;30936 R004.1317;23482 R004\
    .1361;32054 R004.1326;32057 R004.1346;32125 R004.1327;32128 R004.1357;32207 R004.1328;32262 R0\
    04.1347;32328 R004.1329;32128 R004.1362;32207 R004.1330;32262 R004.1348;32328 R004.1331;32367 \
    R004.1358;32415 R004.1332;32463 R004.1349;32521 R004.1333"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06051 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-43237) 524288, degreeTerms% "06051 1;06052 \
    -1;22039 -1;25132 -1;24549 -1;25171 -1;27403 -2;28272 -2;27534 -2;28339 -2;31306 -1;31346 \
    -1;31646 -1;31695 -1;23482 -1;32054 -1;32057 -1;32125 -1;32128 -2;32207 -2;32262 -2;32328 \
    -2;32367 -1;32415 -1;32463 -1;32521 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06052 R004.1301;22039 R004.1363;25132 R004.1367;24549 R004.1371;25171 R004.1319;27403 R004.135\
    5;28272 R004.1368;27534 R004.1343;28339 R004.1321;27403 R004.1364;28272 R004.1369;27534 R004.1\
    344;28339 R004.1323;31306 R004.1366;31346 R004.1324;31646 R004.1365;31695 R004.1325;23482 R004\
    .1361;32054 R004.1326;32057 R004.1346;32125 R004.1327;32128 R004.1357;32207 R004.1328;32262 R0\
    04.1347;32328 R004.1329;32128 R004.1362;32207 R004.1330;32262 R004.1348;32328 R004.1331;32367 \
    R004.1358;32415 R004.1332;32463 R004.1349;32521 R004.1333"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00423 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2799209) 16777216, degreeTerms% "00423 1;00436 \
    -1;00972 -1;01637 -2;02373 -1;02484 -1;02982 -2;03493 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00436 P001.0481;00972 P001.0523;01637 P001.0524;01637 P001.0525;02373 P001.0526;02484 P001.057\
    7;02982 P001.0528;02982 P001.0570;03493 P001.0530"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00423 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (4332101) 67108864, degreeTerms% "00423 1;00427 -\
    1;01220 -1;01637 -1;02166 -1;02373 -1;02678 -1;02982 -1;03247 -1;03493 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00427 P001.0571;01220 P001.0531;01637 P001.0524;02166 P001.0532;02373 P001.0526;02678 P001.057\
    3;02982 P001.0528;03247 P001.0534;03493 P001.0530"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (4332101) 67108864, degreeTerms% "00423 1;00427 -\
    1;01220 -1;01637 -1;02166 -1;02373 -1;02678 -1;02982 -1;03247 -1;03493 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00423 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-2911557) 8388608, degreeTerms% "00423 1;00424 -\
    1;01896 -1;02484 -1;02678 -2;02982 -2;03247 -1;03493 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00424 P001.0481;01896 P001.0537;02484 P001.0577;02678 P001.0573;02982 P001.0528;02678 P001.053\
    6;02982 P001.0570;03247 P001.0534;03493 P001.0530"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01886 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1039965) 33554432, degreeTerms% "01886 1;01887 \
    -1;06062 -1;07273 -1;09557 -2;09929 -2;12816 -1;13125 -1;12324 -1;12385 -1;12561 -2;12691 -2;1\
    2980 -1;13339 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01887 P002.0921;06062 P002.0951;12324 R004.1381;07273 P002.0942;12385 P002.0931;09557 P002.094\
    9;12561 P002.0932;09929 P002.0943;12691 P002.0933;09557 P002.0952;12561 P002.0934;09929 P002.0\
    944;12691 P002.0935;12816 P002.0950;12980 P002.0936;13125 P002.0945;13339 P002.0937"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01886 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-458423) 33554432, degreeTerms% "01886 1;01893 -\
    1;04778 -1;07273 -1;07145 -2;09929 -2;11960 -1;13125 -1;06101 -1;12385 -1;08706 -2;12691 -2;12\
    057 -1;13339 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01893 P002.0921;04778 P002.0938;06101 P002.0923;07145 P002.0939;08706 P002.0925;07145 P002.094\
    0;08706 P002.0927;11960 P002.0941;12057 P002.0929;07273 P002.0942;12385 P002.0931;09929 P002.0\
    943;12691 P002.0933;09929 P002.0944;12691 P002.0935;13125 P002.0945;13339 P002.0937"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01886 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-785215) 67108864, degreeTerms% "01886 1;01889 -\
    1;05124 -1;09557 -1;07145 -1;09929 -1;08551 -1;12816 -1;11960 -1;13125 -1;06236 -1;12561 -1;08\
    706 -1;12691 -1;09106 -1;12980 -1;12057 -1;13339 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01889 P002.0946;05124 P002.0947;06236 P002.0924;07145 P002.0939;08706 P002.0925;08551 P002.094\
    8;09106 P002.0928;11960 P002.0941;12057 P002.0929;09557 P002.0949;12561 P002.0932;09929 P002.0\
    943;12691 P002.0933;12816 P002.0950;12980 P002.0936;13125 P002.0945;13339 P002.0937"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-785215) 67108864, degreeTerms% "01886 1;01889 -\
    1;05124 -1;09557 -1;07145 -1;09929 -1;08551 -1;12816 -1;11960 -1;13125 -1;06236 -1;12561 -1;08\
    706 -1;12691 -1;09106 -1;12980 -1;12057 -1;13339 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01886 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-216727) 67108864, degreeTerms% "01886 1;01897 \
    -1;04510 -1;12324 -1;06101 -1;12385 -1;06236 -2;12561 -2;08706 -2;12691 -2;09106 -1;12980 -1;1\
    2057 -1;13339 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01897 P002.0921;04510 R000.0223;06101 P002.0923;06236 P002.0924;08706 P002.0925;06236 P002.092\
    6;08706 P002.0927;09106 P002.0928;12057 P002.0929;12324 R004.1381;12385 P002.0931;12561 P002.0\
    932;12691 P002.0933;12561 P002.0934;12691 P002.0935;12980 P002.0936;13339 P002.0937"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06057 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-135449) 33554432, degreeTerms% "06057 1;06062 \
    -1;16525 -1;17294 -1;18630 -2;19546 -2;22910 -1;23275 -1;22071 -1;24288 -1;25859 -2;26761 -2;3\
    0454 -1;30937 -1;25134 -1;25175 -1;28275 -2;28344 -2;31347 -1;31696 -1;32055 -1;32126 -1;3220\
    8 -2;32329 -2;32416 -1;32522 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06062 R004.1301;16525 R004.1302;17294 R004.1303;18630 R004.1304;19546 R004.1305;18630 R004.130\
    6;19546 R004.1307;22910 R004.1308;23275 R004.1309;22071 R004.1310;24288 R004.1311;25859 R004.1\
    376;26761 R004.1313;25859 R004.1377;26761 R004.1315;30454 R004.1316;30937 R004.1317;25134 R004\
    .1367;25175 R004.1319;28275 R004.1368;28344 R004.1321;28275 R004.1369;28344 R004.1323;31347 R0\
    04.1324;31696 R004.1325;32055 R004.1326;32126 R004.1327;32208 R004.1328;32329 R004.1329;32208 \
    R004.1330;32329 R004.1331;32416 R004.1332;32522 R004.1333"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06057 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1102741) 67108864, degreeTerms% "06057 1;0\
    6061 -1;16733 -1;17294 -1;19401 -2;19546 -2;23214 -1;23275 -1;24163 -1;24288 -1;26530 -2;2\
    6761 -2;30889 -1;30937 -1;24554 -1;25175 -1;27538 -2;28344 -2;31648 -1;31696 -1;32064 -1;3\
    2126 -1;32263 -2;32329 -2;32464 -1;32522 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06061 R004.1301;16733 R004.1334;17294 R004.1303;19401 R004.1335;19546 R004.1305;19401 R004.133\
    6;19546 R004.1307;23214 R004.1337;23275 R004.1309;24163 R004.1338;24288 R004.1311;26530 R004.1\
    339;26761 R004.1313;26530 R004.1340;26761 R004.1315;30889 R004.1341;30937 R004.1317;24554 R004\
    .1371;25175 R004.1319;27538 R004.1343;28344 R004.1321;27538 R004.1344;28344 R004.1323;31648 R0\
    04.1365;31696 R004.1325;32064 R004.1346;32126 R004.1327;32263 R004.1347;32329 R004.1329;32263 \
    R004.1348;32329 R004.1331;32464 R004.1349;32522 R004.1333"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06057 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (19565) 33554432, degreeTerms% "06057 1;0606\
    0 -1;18002 -1;18630 -1;19401 -1;19546 -1;22672 -1;22910 -1;23214 -1;23275 -1;24686 -1;2585\
    9 -1;26530 -1;26761 -1;30415 -1;30454 -1;30889 -1;30937 -1;27406 -1;28275 -1;27538 -1;2834\
    4 -1;31308 -1;31347 -1;31648 -1;31696 -1;32134 -1;32208 -1;32263 -1;32329 -1;32368 -1;3241\
    6 -1;32464 -1;32522 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06060 R004.1350;18002 R004.1351;18630 R004.1304;19401 R004.1335;19546 R004.1305;22672 R004.135\
    2;22910 R004.1308;23214 R004.1337;23275 R004.1309;24686 R004.1353;25859 R004.1376;26530 R004.1\
    339;26761 R004.1313;30415 R004.1354;30454 R004.1316;30889 R004.1341;30937 R004.1317;27406 R004\
    .1355;28275 R004.1368;27538 R004.1343;28344 R004.1321;31308 R004.1366;31347 R004.1324;31648 R0\
    04.1365;31696 R004.1325;32134 R004.1357;32208 R004.1328;32263 R004.1347;32329 R004.1329;32368 \
    R004.1358;32416 R004.1332;32464 R004.1349;32522 R004.1333"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (19565) 33554432, degreeTerms% "06057 1;0606\
    0 -1;18002 -1;18630 -1;19401 -1;19546 -1;22672 -1;22910 -1;23214 -1;23275 -1;24686 -1;2585\
    9 -1;26530 -1;26761 -1;30415 -1;30454 -1;30889 -1;30937 -1;27406 -1;28275 -1;27538 -1;2834\
    4 -1;31308 -1;31347 -1;31648 -1;31696 -1;32134 -1;32208 -1;32263 -1;32329 -1;32368 -1;3241\
    6 -1;32464 -1;32522 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06057 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (502997) 67108864, degreeTerms% "06057 1;06059 -\
    1;21631 -1;22071 -1;24163 -1;24288 -1;24686 -2;25859 -2;26530 -2;26761 -2;30415 -1;30454 -1;30\
    889 -1;30937 -1;23486 -1;32055 -1;32064 -1;32126 -1;32134 -2;32208 -2;32263 -2;32329 -2;32368 \
    -1;32416 -1;32464 -1;32522 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06059 R004.1301;21631 R004.1359;22071 R004.1310;24163 R004.1338;24288 R004.1311;24686 R004.135\
    3;25859 R004.1376;26530 R004.1339;26761 R004.1313;24686 R004.1360;25859 R004.1377;26530 R004.1\
    340;26761 R004.1315;30415 R004.1354;30454 R004.1316;30889 R004.1341;30937 R004.1317;23486 R004\
    .1361;32055 R004.1326;32064 R004.1346;32126 R004.1327;32134 R004.1357;32208 R004.1328;32263 R0\
    04.1347;32329 R004.1329;32134 R004.1362;32208 R004.1330;32263 R004.1348;32329 R004.1331;32368 \
    R004.1358;32416 R004.1332;32464 R004.1349;32522 R004.1333"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06800
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06816


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06057 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1618173) 67108864, degreeTerms% "06057 1;06058 \
    -1;22042 -1;25134 -1;24554 -1;25175 -1;27406 -2;28275 -2;27538 -2;28344 -2;31308 -1;31347 -1;3\
    1648 -1;31696 -1;23486 -1;32055 -1;32064 -1;32126 -1;32134 -2;32208 -2;32263 -2;32329 -2;3236\
    8 -1;32416 -1;32464 -1;32522 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06058 R004.1301;22042 R004.1363;25134 R004.1367;24554 R004.1371;25175 R004.1319;27406 R004.135\
    5;28275 R004.1368;27538 R004.1343;28344 R004.1321;27406 R004.1364;28275 R004.1369;27538 R004.1\
    344;28344 R004.1323;31308 R004.1366;31347 R004.1324;31648 R004.1365;31696 R004.1325;23486 R004\
    .1361;32055 R004.1326;32064 R004.1346;32126 R004.1327;32134 R004.1357;32208 R004.1328;32263 R0\
    04.1347;32329 R004.1329;32134 R004.1362;32208 R004.1330;32263 R004.1348;32329 R004.1331;32368 \
    R004.1358;32416 R004.1332;32464 R004.1349;32522 R004.1333"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00070 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-827149) 8388608, degreeTerms% "00070 1;0007\
    1 -1;00459 -1;00585 -2;00678 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00071 P001.0443;00459 P001.0483;00585 P001.0482;00585 P001.0479;00678 P001.0602"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00070 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-136007) 33554432, degreeTerms% "00070 1;00075 -\
    1;00273 -1;00585 -1;00525 -1;00678 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00075 P001.0603;00273 P001.0481;00525 P001.0604;00585 P001.0482;00678 P001.0602"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-136007) 33554432, degreeTerms% "00070 1;00075 -\
    1;00273 -1;00585 -1;00525 -1;00678 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00447 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-135169) 8388608, degreeTerms% "00447 1;0046\
    0 -1;00986 -1;01658 -2;02389 -1;02496 -1;03058 -2;03509 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00460 P001.0481;00986 P001.0566;01658 P001.0524;01658 P001.0525;02389 P001.0526;02496 P003.096\
    5;03058 P001.0528;03058 P001.0570;03509 P001.0530"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00447 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (457529) 33554432, degreeTerms% "00447 1;0045\
    1 -1;01165 -1;01658 -1;02203 -1;02389 -1;02723 -1;03058 -1;03263 -1;03509 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00451 P001.0571;01165 P001.0531;01658 P001.0524;02203 P001.0532;02389 P001.0526;02723 P001.053\
    3;03058 P001.0528;03263 P001.0534;03509 P001.0530"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (457529) 33554432, degreeTerms% "00447 1;0045\
    1 -1;01165 -1;01658 -1;02203 -1;02389 -1;02723 -1;03058 -1;03263 -1;03509 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00447 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2205109) 33554432, degreeTerms% "00447 1;00448 \
    -1;02023 -1;02496 -1;02723 -2;03058 -2;03263 -1;03509 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00448 P001.0481;02023 P001.0537;02496 P003.0965;02723 P001.0533;03058 P001.0528;02723 P001.058\
    1;03058 P001.0570;03263 P001.0534;03509 P001.0530"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (2, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02013 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-56857) 8388608, degreeTerms% "02013 1;02014 -1;\
    06068 -1;07295 -1;09578 -2;10013 -2;12827 -1;13136 -1;12329 -1;12409 -1;12568 -2;12737 -2;1302\
    5 -1;13384 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02014 P002.0921;06068 P002.0951;12329 R004.1381;07295 P002.0942;12409 P002.0931;09578 P003.096\
    0;12568 P003.0963;10013 P002.0943;12737 P002.0933;09578 P003.0962;12568 P003.0964;10013 P002.0\
    944;12737 P002.0935;12827 P003.0961;13025 P002.0936;13136 P002.0959;13384 P002.0937"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (2, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02013 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (126767) 33554432, degreeTerms% "02013 1;0202\
    0 -1;04848 -1;07295 -1;07192 -2;10013 -2;12008 -1;13136 -1;06202 -1;12409 -1;08902 -2;1273\
    7 -2;12133 -1;13384 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02020 P002.0921;04848 P002.0938;06202 P002.0923;07192 P002.0939;08902 P002.0925;07192 P002.094\
    0;08902 P002.0927;12008 P002.0941;12133 P002.0929;07295 P002.0942;12409 P002.0931;10013 P002.0\
    943;12737 P002.0933;10013 P002.0944;12737 P002.0935;13136 P002.0959;13384 P002.0937"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (2, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02013 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-16863) 4194304, degreeTerms% "02013 1;0201\
    6 -1;05110 -1;09578 -1;07192 -1;10013 -1;08597 -1;12827 -1;12008 -1;13136 -1;06362 -1;1256\
    8 -1;08902 -1;12737 -1;09143 -1;13025 -1;12133 -1;13384 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02016 P002.0946;05110 P002.0947;06362 P002.0924;07192 P002.0939;08902 P002.0925;08597 P002.094\
    8;09143 P002.0928;12008 P002.0941;12133 P002.0929;09578 P003.0960;12568 P003.0963;10013 P002.0\
    943;12737 P002.0933;12827 P003.0961;13025 P002.0936;13136 P002.0959;13384 P002.0937"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-16863) 4194304, degreeTerms% "02013 1;0201\
    6 -1;05110 -1;09578 -1;07192 -1;10013 -1;08597 -1;12827 -1;12008 -1;13136 -1;06362 -1;1256\
    8 -1;08902 -1;12737 -1;09143 -1;13025 -1;12133 -1;13384 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (2, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02013 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-312853) 16777216, degreeTerms% "02013 1;02024 \
    -1;04556 -1;12329 -1;06202 -1;12409 -1;06362 -2;12568 -2;08902 -2;12737 -2;09143 -1;13025 -1;1\
    2133 -1;13384 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02024 P002.0921;04556 R000.0223;06202 P002.0923;06362 P002.0924;08902 P002.0925;06362 P002.092\
    6;08902 P002.0927;09143 P002.0928;12133 P002.0929;12329 R004.1381;12409 P002.0931;12568 P003.0\
    963;12737 P002.0933;12568 P003.0964;12737 P002.0935;13025 P002.0936;13384 P002.0937"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06063 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-656525) 67108864, degreeTerms% "06063 1;06068 \
    -1;16526 -1;17295 -1;18627 -2;19549 -2;22912 -1;23279 -1;22078 -1;24290 -1;25861 -2;26770 -2;3\
    0455 -1;30938 -1;25136 -1;25189 -1;28279 -2;28364 -2;31348 -1;31697 -1;32056 -1;32127 -1;3220\
    9 -2;32330 -2;32417 -1;32523 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06068 R004.1301;16526 R004.1302;17295 R004.1303;18627 R004.1304;19549 R004.1305;18627 R004.130\
    6;19549 R004.1307;22912 R004.1308;23279 R004.1309;22078 R004.1310;24290 R004.1311;25861 R004.1\
    312;26770 R004.1313;25861 R004.1314;26770 R004.1315;30455 R004.1316;30938 R004.1317;25136 R004\
    .1367;25189 R004.1319;28279 R004.1368;28364 R004.1321;28279 R004.1369;28364 R004.1323;31348 R0\
    04.1324;31697 R004.1325;32056 R004.1326;32127 R004.1327;32209 R004.1328;32330 R004.1329;32209 \
    R004.1330;32330 R004.1331;32417 R004.1332;32523 R004.1333"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06063 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (53085) 33554432, degreeTerms% "06063 1;0606\
    7 -1;16743 -1;17295 -1;19402 -2;19549 -2;23215 -1;23279 -1;24174 -1;24290 -1;26539 -2;2677\
    0 -2;30890 -1;30938 -1;24561 -1;25189 -1;27552 -2;28364 -2;31649 -1;31697 -1;32081 -1;3212\
    7 -1;32264 -2;32330 -2;32465 -1;32523 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06067 R004.1301;16743 R004.1334;17295 R004.1303;19402 R004.1335;19549 R004.1305;19402 R004.133\
    6;19549 R004.1307;23215 R004.1337;23279 R004.1309;24174 R004.1338;24290 R004.1311;26539 R004.1\
    339;26770 R004.1313;26539 R004.1340;26770 R004.1315;30890 R004.1341;30938 R004.1317;24561 R004\
    .1342;25189 R004.1319;27552 R004.1343;28364 R004.1321;27552 R004.1344;28364 R004.1323;31649 R0\
    04.1365;31697 R004.1325;32081 R004.1378;32127 R004.1327;32264 R004.1347;32330 R004.1329;32264 \
    R004.1348;32330 R004.1331;32465 R004.1349;32523 R004.1333"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06063 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-322661) 67108864, degreeTerms% "06063 1;06\
    066 -1;17998 -1;18627 -1;19402 -1;19549 -1;22674 -1;22912 -1;23215 -1;23279 -1;24683 -1;25\
    861 -1;26539 -1;26770 -1;30416 -1;30455 -1;30890 -1;30938 -1;27410 -1;28279 -1;27552 -1;28\
    364 -1;31309 -1;31348 -1;31649 -1;31697 -1;32153 -1;32209 -1;32264 -1;32330 -1;32369 -1;32\
    417 -1;32465 -1;32523 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06066 R004.1350;17998 R004.1351;18627 R004.1304;19402 R004.1335;19549 R004.1305;22674 R004.135\
    2;22912 R004.1308;23215 R004.1337;23279 R004.1309;24683 R004.1353;25861 R004.1312;26539 R004.1\
    339;26770 R004.1313;30416 R004.1354;30455 R004.1316;30890 R004.1341;30938 R004.1317;27410 R004\
    .1372;28279 R004.1368;27552 R004.1343;28364 R004.1321;31309 R004.1366;31348 R004.1324;31649 R0\
    04.1365;31697 R004.1325;32153 R004.1357;32209 R004.1328;32264 R004.1347;32330 R004.1329;32369 \
    R004.1358;32417 R004.1332;32465 R004.1349;32523 R004.1333"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06816
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06832


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06063 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-322661) 67108864, degreeTerms% "06063 1;06066 -\
    1;17998 -1;18627 -1;19402 -1;19549 -1;22674 -1;22912 -1;23215 -1;23279 -1;24683 -1;25861 -1;26\
    539 -1;26770 -1;30416 -1;30455 -1;30890 -1;30938 -1;27410 -1;28279 -1;27552 -1;28364 -1;31309 \
    -1;31348 -1;31649 -1;31697 -1;32153 -1;32209 -1;32264 -1;32330 -1;32369 -1;32417 -1;32465 -1;3\
    2523 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06066 R004.1350;17998 R004.1351;18627 R004.1304;19402 R004.1335;19549 R004.1305;22674 R004.135\
    2;22912 R004.1308;23215 R004.1337;23279 R004.1309;24683 R004.1353;25861 R004.1312;26539 R004.1\
    339;26770 R004.1313;30416 R004.1354;30455 R004.1316;30890 R004.1341;30938 R004.1317;27410 R004\
    .1372;28279 R004.1368;27552 R004.1343;28364 R004.1321;31309 R004.1366;31348 R004.1324;31649 R0\
    04.1365;31697 R004.1325;32153 R004.1357;32209 R004.1328;32264 R004.1347;32330 R004.1329;32369 \
    R004.1358;32417 R004.1332;32465 R004.1349;32523 R004.1333"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06063 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-632541) 33554432, degreeTerms% "06063 1;06065 -\
    1;21642 -1;22078 -1;24174 -1;24290 -1;24683 -2;25861 -2;26539 -2;26770 -2;30416 -1;30455 -1;30\
    890 -1;30938 -1;23500 -1;32056 -1;32081 -1;32127 -1;32153 -2;32209 -2;32264 -2;32330 -2;32369 \
    -1;32417 -1;32465 -1;32523 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06065 R004.1301;21642 R004.1359;22078 R004.1310;24174 R004.1338;24290 R004.1311;24683 R004.135\
    3;25861 R004.1312;26539 R004.1339;26770 R004.1313;24683 R004.1360;25861 R004.1314;26539 R004.1\
    340;26770 R004.1315;30416 R004.1354;30455 R004.1316;30890 R004.1341;30938 R004.1317;23500 R004\
    .1361;32056 R004.1326;32081 R004.1378;32127 R004.1327;32153 R004.1357;32209 R004.1328;32264 R0\
    04.1347;32330 R004.1329;32153 R004.1362;32209 R004.1330;32264 R004.1348;32330 R004.1331;32369 \
    R004.1358;32417 R004.1332;32465 R004.1349;32523 R004.1333"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06063 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-20737) 67108864, degreeTerms% "06063 1;0606\
    4 -1;22049 -1;25136 -1;24561 -1;25189 -1;27410 -2;28279 -2;27552 -2;28364 -2;31309 -1;3134\
    8 -1;31649 -1;31697 -1;23500 -1;32056 -1;32081 -1;32127 -1;32153 -2;32209 -2;32264 -2;3233\
    0 -2;32369 -1;32417 -1;32465 -1;32523 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06064 R004.1301;22049 R004.1363;25136 R004.1367;24561 R004.1342;25189 R004.1319;27410 R004.137\
    2;28279 R004.1368;27552 R004.1343;28364 R004.1321;27410 R004.1373;28279 R004.1369;27552 R004.1\
    344;28364 R004.1323;31309 R004.1366;31348 R004.1324;31649 R004.1365;31697 R004.1325;23500 R004\
    .1361;32056 R004.1326;32081 R004.1378;32127 R004.1327;32153 R004.1357;32209 R004.1328;32264 R0\
    04.1347;32330 R004.1329;32153 R004.1362;32209 R004.1330;32264 R004.1348;32330 R004.1331;32369 \
    R004.1358;32417 R004.1332;32465 R004.1349;32523 R004.1333"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02427 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-849389) 33554432, degreeTerms% "02427 1;02430 -\
    1;06074 -1;07300 -1;09617 -2;10056 -2;12834 -1;13143 -1;12376 -1;12474 -1;12877 -2;13236 -2;14\
    494 -1;14555 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02430 P003.1073;06074 P003.1090;07300 P003.1075;09617 P003.1091;10056 P003.1077;09617 P003.109\
    2;10056 P003.1079;12834 P003.1093;13143 P003.1081;12376 P003.1094;12474 P003.1083;12877 P003.1\
    095;13236 P003.1085;12877 P003.1096;13236 P003.1087;14494 P003.1097;14555 P003.1089"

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
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02427 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-33223) 33554432, degreeTerms% "02427 1;0243\
    4 -1;04856 -1;07300 -1;07328 -2;10056 -2;12448 -1;13143 -1;07358 -1;12474 -1;10140 -2;1323\
    6 -2;13289 -1;14555 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02434 P003.1073;04856 P003.1074;07300 P003.1075;07328 P003.1076;10056 P003.1077;07328 P003.107\
    8;10056 P003.1079;12448 P003.1080;13143 P003.1081;07358 P003.1082;12474 P003.1083;10140 P003.1\
    084;13236 P003.1085;10140 P003.1086;13236 P003.1087;13289 P003.1088;14555 P003.1089"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02427 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-22405) 33554432, degreeTerms% "02427 1;0242\
    9 -1;06166 -1;09617 -1;07328 -1;10056 -1;12339 -1;12834 -1;12448 -1;13143 -1;09668 -1;1287\
    7 -1;10140 -1;13236 -1;12930 -1;14494 -1;13289 -1;14555 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02429 P003.1098;06166 P003.1099;07328 P003.1076;09617 P003.1091;10056 P003.1077;12339 P003.110\
    0;12448 P003.1080;12834 P003.1093;13143 P003.1081;09668 P003.1101;10140 P003.1084;12877 P003.1\
    095;13236 P003.1085;12930 P003.1102;13289 P003.1088;14494 P003.1097;14555 P003.1089"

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

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-22405) 33554432, degreeTerms% "02427 1;0242\
    9 -1;06166 -1;09617 -1;07328 -1;10056 -1;12339 -1;12834 -1;12448 -1;13143 -1;09668 -1;1287\
    7 -1;10140 -1;13236 -1;12930 -1;14494 -1;13289 -1;14555 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02427 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-118093) 16777216, degreeTerms% "02427 1;02428 -\
    1;06191 -1;12376 -1;07358 -1;12474 -1;09668 -2;12877 -2;10140 -2;13236 -2;12930 -1;14494 -1;13\
    289 -1;14555 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02428 P003.1073;06191 P003.1103;07358 P003.1082;12376 P003.1094;12474 P003.1083;09668 P003.110\
    1;10140 P003.1084;12877 P003.1095;13236 P003.1085;09668 P003.1104;10140 P003.1086;12877 P003.1\
    096;13236 P003.1087;12930 P003.1102;13289 P003.1088;14494 P003.1097;14555 P003.1089"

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
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06069 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-536213) 16777216, degreeTerms% "06069 1;06074 -\
    1;16527 -1;17296 -1;18633 -2;19550 -2;22916 -1;23280 -1;22116 -1;24293 -1;25865 -2;26773 -2;30\
    456 -1;30939 -1;25138 -1;25192 -1;28281 -2;28367 -2;31349 -1;31698 -1;32091 -1;32559 -1;32680 \
    -2;32824 -2;32936 -1;33063 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06074 R004.1383;16527 R004.1384;17296 R004.1385;18633 R004.1386;19550 R004.1387;18633 R004.138\
    8;19550 R004.1389;22916 R004.1390;23280 R004.1391;22116 R004.1392;24293 R004.1393;25865 R004.1\
    394;26773 R004.1395;25865 R004.1396;26773 R004.1397;30456 R004.1398;30939 R004.1399;25138 R004\
    .1400;25192 R004.1401;28281 R004.1402;28367 R004.1403;28281 R004.1404;28367 R004.1405;31349 R0\
    04.1406;31698 R004.1407;32091 R004.1408;32559 R004.1409;32680 R004.1410;32824 R004.1411;32680 \
    R004.1412;32824 R004.1413;32936 R004.1414;33063 R004.1415"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06069 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (509281) 67108864, degreeTerms% "06069 1;0607\
    3 -1;16744 -1;17296 -1;19404 -2;19550 -2;23217 -1;23280 -1;24175 -1;24293 -1;26542 -2;2677\
    3 -2;30891 -1;30939 -1;24562 -1;25192 -1;27555 -2;28367 -2;31650 -1;31698 -1;32524 -1;3255\
    9 -1;32746 -2;32824 -2;32994 -1;33063 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06073 R004.1383;16744 R004.1416;17296 R004.1385;19404 R004.1417;19550 R004.1387;19404 R004.141\
    8;19550 R004.1389;23217 R004.1419;23280 R004.1391;24175 R004.1420;24293 R004.1393;26542 R004.1\
    421;26773 R004.1395;26542 R004.1422;26773 R004.1397;30891 R004.1423;30939 R004.1399;24562 R004\
    .1424;25192 R004.1401;27555 R004.1425;28367 R004.1403;27555 R004.1426;28367 R004.1405;31650 R0\
    04.1427;31698 R004.1407;32524 R004.1428;32559 R004.1409;32746 R004.1429;32824 R004.1411;32746 \
    R004.1430;32824 R004.1413;32994 R004.1431;33063 R004.1415"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06069 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (12787) 67108864, degreeTerms% "06069 1;0607\
    2 -1;18386 -1;18633 -1;19404 -1;19550 -1;22678 -1;22916 -1;23217 -1;23280 -1;25738 -1;2586\
    5 -1;26542 -1;26773 -1;30417 -1;30456 -1;30891 -1;30939 -1;27419 -1;28281 -1;27555 -1;2836\
    7 -1;31310 -1;31349 -1;31650 -1;31698 -1;32614 -1;32680 -1;32746 -1;32824 -1;32878 -1;3293\
    6 -1;32994 -1;33063 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06072 R004.1432;18386 R004.1433;18633 R004.1386;19404 R004.1417;19550 R004.1387;22678 R004.143\
    4;22916 R004.1390;23217 R004.1419;23280 R004.1391;25738 R004.1435;25865 R004.1394;26542 R004.1\
    421;26773 R004.1395;30417 R004.1436;30456 R004.1398;30891 R004.1423;30939 R004.1399;27419 R004\
    .1437;28281 R004.1402;27555 R004.1425;28367 R004.1403;31310 R004.1438;31349 R004.1406;31650 R0\
    04.1427;31698 R004.1407;32614 R004.1439;32680 R004.1410;32746 R004.1429;32824 R004.1411;32878 \
    R004.1440;32936 R004.1414;32994 R004.1431;33063 R004.1415"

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

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (12787) 67108864, degreeTerms% "06069 1;0607\
    2 -1;18386 -1;18633 -1;19404 -1;19550 -1;22678 -1;22916 -1;23217 -1;23280 -1;25738 -1;2586\
    5 -1;26542 -1;26773 -1;30417 -1;30456 -1;30891 -1;30939 -1;27419 -1;28281 -1;27555 -1;2836\
    7 -1;31310 -1;31349 -1;31650 -1;31698 -1;32614 -1;32680 -1;32746 -1;32824 -1;32878 -1;3293\
    6 -1;32994 -1;33063 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06069 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-237893) 16777216, degreeTerms% "06069 1;06071 \
    -1;21771 -1;22116 -1;24175 -1;24293 -1;25738 -2;25865 -2;26542 -2;26773 -2;30417 -1;30456 -1;3\
    0891 -1;30939 -1;32057 -1;32091 -1;32524 -1;32559 -1;32614 -2;32680 -2;32746 -2;32824 -2;3287\
    8 -1;32936 -1;32994 -1;33063 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06071 R004.1383;21771 R004.1441;22116 R004.1392;24175 R004.1420;24293 R004.1393;25738 R004.143\
    5;25865 R004.1394;26542 R004.1421;26773 R004.1395;25738 R004.1442;25865 R004.1396;26542 R004.1\
    422;26773 R004.1397;30417 R004.1436;30456 R004.1398;30891 R004.1423;30939 R004.1399;32057 R004\
    .1443;32091 R004.1408;32524 R004.1428;32559 R004.1409;32614 R004.1439;32680 R004.1410;32746 R0\
    04.1429;32824 R004.1411;32614 R004.1444;32680 R004.1412;32746 R004.1430;32824 R004.1413;32878 \
    R004.1440;32936 R004.1414;32994 R004.1431;33063 R004.1415"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06069 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (7143) 33554432, degreeTerms% "06069 1;0607\
    0 -1;24159 -1;25138 -1;24562 -1;25192 -1;27419 -2;28281 -2;27555 -2;28367 -2;31310 -1;3134\
    9 -1;31650 -1;31698 -1;32057 -1;32091 -1;32524 -1;32559 -1;32614 -2;32680 -2;32746 -2;3282\
    4 -2;32878 -1;32936 -1;32994 -1;33063 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06070 R004.1383;24159 R004.1445;25138 R004.1400;24562 R004.1424;25192 R004.1401;27419 R004.143\
    7;28281 R004.1402;27555 R004.1425;28367 R004.1403;27419 R004.1446;28281 R004.1404;27555 R004.1\
    426;28367 R004.1405;31310 R004.1438;31349 R004.1406;31650 R004.1427;31698 R004.1407;32057 R004\
    .1443;32091 R004.1408;32524 R004.1428;32559 R004.1409;32614 R004.1439;32680 R004.1410;32746 R0\
    04.1429;32824 R004.1411;32614 R004.1444;32680 R004.1412;32746 R004.1430;32824 R004.1413;32878 \
    R004.1440;32936 R004.1414;32994 R004.1431;33063 R004.1415"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02468 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-42353) 8388608, degreeTerms% "02468 1;0247\
    1 -1;06080 -1;07318 -1;09650 -2;10096 -2;12859 -1;13174 -1;12393 -1;12490 -1;12925 -2;1328\
    4 -2;14523 -1;14584 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02471 P003.1073;06080 P003.1090;07318 P003.1075;09650 P003.1091;10096 P003.1077;09650 P003.109\
    2;10096 P003.1079;12859 P003.1093;13174 P003.1081;12393 P003.1094;12490 P003.1083;12925 P003.1\
    095;13284 P003.1085;12925 P003.1096;13284 P003.1087;14523 P003.1097;14584 P003.1089"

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

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02468 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1040393) 67108864, degreeTerms% "02468 1;0\
    2475 -1;04878 -1;07318 -1;07353 -2;10096 -2;12463 -1;13174 -1;07369 -1;12490 -1;10173 -2;1\
    3284 -2;13301 -1;14584 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02475 P003.1073;04878 P003.1074;07318 P003.1075;07353 P003.1076;10096 P003.1077;07353 P003.107\
    8;10096 P003.1079;12463 P003.1080;13174 P003.1081;07369 P003.1082;12490 P003.1083;10173 P003.1\
    084;13284 P003.1085;10173 P003.1086;13284 P003.1087;13301 P003.1088;14584 P003.1089"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06832
end
end

/- ENReplay.Batches.Degree.B0107 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows06848


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02468 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-332413) 67108864, degreeTerms% "02468 1;02470 -\
    1;06186 -1;09650 -1;07353 -1;10096 -1;12357 -1;12859 -1;12463 -1;13174 -1;09701 -1;12925 -1;10\
    173 -1;13284 -1;12942 -1;14523 -1;13301 -1;14584 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02470 P003.1098;06186 P003.1099;07353 P003.1076;09650 P003.1091;10096 P003.1077;12357 P003.110\
    0;12463 P003.1080;12859 P003.1093;13174 P003.1081;09701 P003.1101;10173 P003.1084;12925 P003.1\
    095;13284 P003.1085;12942 P003.1102;13301 P003.1088;14523 P003.1097;14584 P003.1089"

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

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-332413) 67108864, degreeTerms% "02468 1;02470 -\
    1;06186 -1;09650 -1;07353 -1;10096 -1;12357 -1;12859 -1;12463 -1;13174 -1;09701 -1;12925 -1;10\
    173 -1;13284 -1;12942 -1;14523 -1;13301 -1;14584 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02468 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-321521) 67108864, degreeTerms% "02468 1;02469 -\
    1;06127 -1;12393 -1;07369 -1;12490 -1;09701 -2;12925 -2;10173 -2;13284 -2;12942 -1;14523 -1;13\
    301 -1;14584 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02469 P003.1073;06127 P003.1103;07369 P003.1082;12393 P003.1094;12490 P003.1083;09701 P003.110\
    1;10173 P003.1084;12925 P003.1095;13284 P003.1085;09701 P003.1104;10173 P003.1086;12925 P003.1\
    096;13284 P003.1087;12942 P003.1102;13301 P003.1088;14523 P003.1097;14584 P003.1089"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06075 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1771651) 67108864, degreeTerms% "06075 1;06080 \
    -1;16528 -1;17297 -1;18635 -2;19552 -2;22918 -1;23282 -1;22109 -1;24294 -1;25867 -2;26775 -2;3\
    0458 -1;30941 -1;25140 -1;25198 -1;28284 -2;28374 -2;31352 -1;31701 -1;32092 -1;32560 -1;3268\
    1 -2;32825 -2;32937 -1;33064 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06080 R004.1383;16528 R004.1384;17297 R004.1385;18635 R004.1386;19552 R004.1387;18635 R004.138\
    8;19552 R004.1389;22918 R004.1390;23282 R004.1391;22109 R004.1392;24294 R004.1393;25867 R004.1\
    394;26775 R004.1395;25867 R004.1396;26775 R004.1397;30458 R004.1398;30941 R004.1399;25140 R004\
    .1400;25198 R004.1401;28284 R004.1402;28374 R004.1403;28284 R004.1404;28374 R004.1405;31352 R0\
    04.1406;31701 R004.1407;32092 R004.1408;32560 R004.1409;32681 R004.1410;32825 R004.1411;32681 \
    R004.1412;32825 R004.1413;32937 R004.1414;33064 R004.1415"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06075 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (371) 524288, degreeTerms% "06075 1;06079 -1;\
    16748 -1;17297 -1;19405 -2;19552 -2;23218 -1;23282 -1;24176 -1;24294 -1;26543 -2;26775 -2;\
    30892 -1;30941 -1;24567 -1;25198 -1;27561 -2;28374 -2;31652 -1;31701 -1;32525 -1;32560 -1;\
    32747 -2;32825 -2;32995 -1;33064 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06079 R004.1383;16748 R004.1416;17297 R004.1385;19405 R004.1417;19552 R004.1387;19405 R004.141\
    8;19552 R004.1389;23218 R004.1419;23282 R004.1391;24176 R004.1420;24294 R004.1393;26543 R004.1\
    421;26775 R004.1395;26543 R004.1422;26775 R004.1397;30892 R004.1423;30941 R004.1399;24567 R004\
    .1424;25198 R004.1401;27561 R004.1425;28374 R004.1403;27561 R004.1426;28374 R004.1405;31652 R0\
    04.1427;31701 R004.1407;32525 R004.1428;32560 R004.1409;32747 R004.1429;32825 R004.1411;32747 \
    R004.1430;32825 R004.1413;32995 R004.1431;33064 R004.1415"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06075 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-590687) 67108864, degreeTerms% "06075 1;06078 -\
    1;18387 -1;18635 -1;19405 -1;19552 -1;22679 -1;22918 -1;23218 -1;23282 -1;25739 -1;25867 -1;26\
    543 -1;26775 -1;30418 -1;30458 -1;30892 -1;30941 -1;27424 -1;28284 -1;27561 -1;28374 -1;31312 \
    -1;31352 -1;31652 -1;31701 -1;32615 -1;32681 -1;32747 -1;32825 -1;32879 -1;32937 -1;32995 -1;3\
    3064 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06078 R004.1432;18387 R004.1433;18635 R004.1386;19405 R004.1417;19552 R004.1387;22679 R004.143\
    4;22918 R004.1390;23218 R004.1419;23282 R004.1391;25739 R004.1435;25867 R004.1394;26543 R004.1\
    421;26775 R004.1395;30418 R004.1436;30458 R004.1398;30892 R004.1423;30941 R004.1399;27424 R004\
    .1437;28284 R004.1402;27561 R004.1425;28374 R004.1403;31312 R004.1438;31352 R004.1406;31652 R0\
    04.1427;31701 R004.1407;32615 R004.1439;32681 R004.1410;32747 R004.1429;32825 R004.1411;32879 \
    R004.1440;32937 R004.1414;32995 R004.1431;33064 R004.1415"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-590687) 67108864, degreeTerms% "06075 1;06078 -\
    1;18387 -1;18635 -1;19405 -1;19552 -1;22679 -1;22918 -1;23218 -1;23282 -1;25739 -1;25867 -1;26\
    543 -1;26775 -1;30418 -1;30458 -1;30892 -1;30941 -1;27424 -1;28284 -1;27561 -1;28374 -1;31312 \
    -1;31352 -1;31652 -1;31701 -1;32615 -1;32681 -1;32747 -1;32825 -1;32879 -1;32937 -1;32995 -1;3\
    3064 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06075 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-546343) 67108864, degreeTerms% "06075 1;06077 -\
    1;21767 -1;22109 -1;24176 -1;24294 -1;25739 -2;25867 -2;26543 -2;26775 -2;30418 -1;30458 -1;30\
    892 -1;30941 -1;32058 -1;32092 -1;32525 -1;32560 -1;32615 -2;32681 -2;32747 -2;32825 -2;32879 \
    -1;32937 -1;32995 -1;33064 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06077 R004.1383;21767 R004.1441;22109 R004.1392;24176 R004.1420;24294 R004.1393;25739 R004.143\
    5;25867 R004.1394;26543 R004.1421;26775 R004.1395;25739 R004.1442;25867 R004.1396;26543 R004.1\
    422;26775 R004.1397;30418 R004.1436;30458 R004.1398;30892 R004.1423;30941 R004.1399;32058 R004\
    .1443;32092 R004.1408;32525 R004.1428;32560 R004.1409;32615 R004.1439;32681 R004.1410;32747 R0\
    04.1429;32825 R004.1411;32615 R004.1444;32681 R004.1412;32747 R004.1430;32825 R004.1413;32879 \
    R004.1440;32937 R004.1414;32995 R004.1431;33064 R004.1415"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06075 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1936235) 67108864, degreeTerms% "06075 1;06076 \
    -1;24162 -1;25140 -1;24567 -1;25198 -1;27424 -2;28284 -2;27561 -2;28374 -2;31312 -1;31352 -1;3\
    1652 -1;31701 -1;32058 -1;32092 -1;32525 -1;32560 -1;32615 -2;32681 -2;32747 -2;32825 -2;3287\
    9 -1;32937 -1;32995 -1;33064 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06076 R004.1383;24162 R004.1445;25140 R004.1400;24567 R004.1424;25198 R004.1401;27424 R004.143\
    7;28284 R004.1402;27561 R004.1425;28374 R004.1403;27424 R004.1446;28284 R004.1404;27561 R004.1\
    426;28374 R004.1405;31312 R004.1438;31352 R004.1406;31652 R004.1427;31701 R004.1407;32058 R004\
    .1443;32092 R004.1408;32525 R004.1428;32560 R004.1409;32615 R004.1439;32681 R004.1410;32747 R0\
    04.1429;32825 R004.1411;32615 R004.1444;32681 R004.1412;32747 R004.1430;32825 R004.1413;32879 \
    R004.1440;32937 R004.1414;32995 R004.1431;33064 R004.1415"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06081 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-2273291) 67108864, degreeTerms% "06081 1;06086 \
    -1;16529 -1;17298 -1;18636 -2;19553 -2;22919 -1;23283 -1;22118 -1;24295 -1;25868 -2;26776 -2;3\
    0459 -1;30942 -1;25139 -1;25197 -1;28283 -2;28373 -2;31351 -1;31700 -1;32093 -1;32561 -1;3268\
    2 -2;32826 -2;32938 -1;33065 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06086 R004.1383;16529 R004.1384;17298 R004.1385;18636 R004.1386;19553 R004.1387;18636 R004.138\
    8;19553 R004.1389;22919 R004.1390;23283 R004.1391;22118 R004.1392;24295 R004.1393;25868 R004.1\
    394;26776 R004.1395;25868 R004.1396;26776 R004.1397;30459 R004.1398;30942 R004.1399;25139 R004\
    .1400;25197 R004.1401;28283 R004.1402;28373 R004.1403;28283 R004.1404;28373 R004.1405;31351 R0\
    04.1406;31700 R004.1407;32093 R004.1408;32561 R004.1409;32682 R004.1410;32826 R004.1411;32682 \
    R004.1412;32826 R004.1413;32938 R004.1414;33065 R004.1415"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06081 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-722665) 33554432, degreeTerms% "06081 1;06085 \
    -1;16749 -1;17298 -1;19406 -2;19553 -2;23219 -1;23283 -1;24177 -1;24295 -1;26544 -2;26776 -2;3\
    0893 -1;30942 -1;24566 -1;25197 -1;27560 -2;28373 -2;31651 -1;31700 -1;32526 -1;32561 -1;3274\
    8 -2;32826 -2;32996 -1;33065 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06085 R004.1383;16749 R004.1416;17298 R004.1385;19406 R004.1417;19553 R004.1387;19406 R004.141\
    8;19553 R004.1389;23219 R004.1419;23283 R004.1391;24177 R004.1420;24295 R004.1393;26544 R004.1\
    421;26776 R004.1395;26544 R004.1422;26776 R004.1397;30893 R004.1423;30942 R004.1399;24566 R004\
    .1424;25197 R004.1401;27560 R004.1425;28373 R004.1403;27560 R004.1426;28373 R004.1405;31651 R0\
    04.1427;31700 R004.1407;32526 R004.1428;32561 R004.1409;32748 R004.1429;32826 R004.1411;32748 \
    R004.1430;32826 R004.1413;32996 R004.1431;33065 R004.1415"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06081 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (177901) 67108864, degreeTerms% "06081 1;06084 -\
    1;18388 -1;18636 -1;19406 -1;19553 -1;22680 -1;22919 -1;23219 -1;23283 -1;25740 -1;25868 -1;26\
    544 -1;26776 -1;30419 -1;30459 -1;30893 -1;30942 -1;27423 -1;28283 -1;27560 -1;28373 -1;31311 \
    -1;31351 -1;31651 -1;31700 -1;32616 -1;32682 -1;32748 -1;32826 -1;32880 -1;32938 -1;32996 -1;3\
    3065 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06084 R004.1432;18388 R004.1433;18636 R004.1386;19406 R004.1417;19553 R004.1387;22680 R004.143\
    4;22919 R004.1390;23219 R004.1419;23283 R004.1391;25740 R004.1435;25868 R004.1394;26544 R004.1\
    421;26776 R004.1395;30419 R004.1436;30459 R004.1398;30893 R004.1423;30942 R004.1399;27423 R004\
    .1437;28283 R004.1402;27560 R004.1425;28373 R004.1403;31311 R004.1438;31351 R004.1406;31651 R0\
    04.1427;31700 R004.1407;32616 R004.1439;32682 R004.1410;32748 R004.1429;32826 R004.1411;32880 \
    R004.1440;32938 R004.1414;32996 R004.1431;33065 R004.1415"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (177901) 67108864, degreeTerms% "06081 1;06084 -\
    1;18388 -1;18636 -1;19406 -1;19553 -1;22680 -1;22919 -1;23219 -1;23283 -1;25740 -1;25868 -1;26\
    544 -1;26776 -1;30419 -1;30459 -1;30893 -1;30942 -1;27423 -1;28283 -1;27560 -1;28373 -1;31311 \
    -1;31351 -1;31651 -1;31700 -1;32616 -1;32682 -1;32748 -1;32826 -1;32880 -1;32938 -1;32996 -1;3\
    3065 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06081 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-287335) 67108864, degreeTerms% "06081 1;06083 \
    -1;21772 -1;22118 -1;24177 -1;24295 -1;25740 -2;25868 -2;26544 -2;26776 -2;30419 -1;30459 -1;3\
    0893 -1;30942 -1;32059 -1;32093 -1;32526 -1;32561 -1;32616 -2;32682 -2;32748 -2;32826 -2;3288\
    0 -1;32938 -1;32996 -1;33065 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06083 R004.1383;21772 R004.1441;22118 R004.1392;24177 R004.1420;24295 R004.1393;25740 R004.143\
    5;25868 R004.1394;26544 R004.1421;26776 R004.1395;25740 R004.1442;25868 R004.1396;26544 R004.1\
    422;26776 R004.1397;30419 R004.1436;30459 R004.1398;30893 R004.1423;30942 R004.1399;32059 R004\
    .1443;32093 R004.1408;32526 R004.1428;32561 R004.1409;32616 R004.1439;32682 R004.1410;32748 R0\
    04.1429;32826 R004.1411;32616 R004.1444;32682 R004.1412;32748 R004.1430;32826 R004.1413;32880 \
    R004.1440;32938 R004.1414;32996 R004.1431;33065 R004.1415"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06081 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (163929) 33554432, degreeTerms% "06081 1;06082 -\
    1;24148 -1;25139 -1;24566 -1;25197 -1;27423 -2;28283 -2;27560 -2;28373 -2;31311 -1;31351 -1;31\
    651 -1;31700 -1;32059 -1;32093 -1;32526 -1;32561 -1;32616 -2;32682 -2;32748 -2;32826 -2;32880 \
    -1;32938 -1;32996 -1;33065 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06082 R004.1383;24148 R004.1445;25139 R004.1400;24566 R004.1424;25197 R004.1401;27423 R004.143\
    7;28283 R004.1402;27560 R004.1425;28373 R004.1403;27423 R004.1446;28283 R004.1404;27560 R004.1\
    426;28373 R004.1405;31311 R004.1438;31351 R004.1406;31651 R004.1427;31700 R004.1407;32059 R004\
    .1443;32093 R004.1408;32526 R004.1428;32561 R004.1409;32616 R004.1439;32682 R004.1410;32748 R0\
    04.1429;32826 R004.1411;32616 R004.1444;32682 R004.1412;32748 R004.1430;32826 R004.1413;32880 \
    R004.1440;32938 R004.1414;32996 R004.1431;33065 R004.1415"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02440 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-425113) 67108864, degreeTerms% "02440 1;02443 \
    -1;06093 -1;07306 -1;09622 -1;10061 -1;09629 -1;10075 -1;12841 -1;13156 -1;12345 -1;12453 -1;1\
    2839 -1;13154 -1;12890 -1;13249 -1;14499 -1;14560 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02443 P003.1073;06093 P003.1099;07306 P003.1076;09622 P003.1091;10061 P003.1077;12345 P003.110\
    0;12453 P003.1080;12839 P003.1093;13154 P003.1081;09629 P003.1101;10075 P003.1084;12841 P003.1\
    095;13156 P003.1085;12890 P003.1102;13249 P003.1088;14499 P003.1097;14560 P003.1089"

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

end EN.Certificate.ReplayDegreeRows.Rows06848
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06864


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02440 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-818217) 67108864, degreeTerms% "02440 1;02447 -\
    1;04861 -1;07306 -1;07305 -1;10061 -1;07340 -1;10075 -1;12454 -1;13156 -1;07338 -1;12453 -1;10\
    072 -1;13154 -1;10146 -1;13249 -1;13247 -1;14560 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02447 P003.1073;04861 P003.1074;07305 P003.1075;07306 P003.1076;10061 P003.1077;07338 P003.107\
    8;10072 P003.1079;12453 P003.1080;13154 P003.1081;07340 P003.1082;12454 P003.1083;10075 P003.1\
    084;13156 P003.1085;10146 P003.1086;13247 P003.1087;13249 P003.1088;14560 P003.1089"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02440 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1045613) 67108864, degreeTerms% "02440 1;02444 \
    -1;06091 -1;09622 -1;07305 -1;10061 -1;12346 -1;12841 -1;12454 -1;13156 -1;09626 -1;12839 -1;1\
    0072 -1;13154 -1;12888 -1;14499 -1;13247 -1;14560 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02444 P003.1073;06091 P003.1090;07305 P003.1075;09622 P003.1091;10061 P003.1077;09626 P003.109\
    2;10072 P003.1079;12839 P003.1093;13154 P003.1081;12346 P003.1094;12454 P003.1083;12841 P003.1\
    095;13156 P003.1085;12888 P003.1096;13247 P003.1087;14499 P003.1097;14560 P003.1089"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02440 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1076645) 67108864, degreeTerms% "02440 1;02441 \
    -1;06179 -1;09629 -1;07340 -1;10075 -1;12346 -1;12841 -1;12454 -1;13156 -1;09674 -1;12890 -1;1\
    0146 -1;13249 -1;12888 -1;14499 -1;13247 -1;14560 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02441 P003.1073;06179 P003.1103;07340 P003.1082;12346 P003.1094;12454 P003.1083;09629 P003.110\
    1;10075 P003.1084;12841 P003.1095;13156 P003.1085;09674 P003.1104;10146 P003.1086;12888 P003.1\
    096;13247 P003.1087;12890 P003.1102;13249 P003.1088;14499 P003.1097;14560 P003.1089"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02440 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-263075) 33554432, degreeTerms% "02440 1;02442 -\
    1;06177 -1;12345 -1;07338 -1;12453 -1;09626 -1;12839 -1;10072 -1;13154 -1;09674 -1;12890 -1;10\
    146 -1;13249 -1;12888 -1;14499 -1;13247 -1;14560 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02442 P003.1073;06177 P003.1106;07338 P003.1078;09626 P003.1092;10072 P003.1079;12345 P003.110\
    0;12453 P003.1080;12839 P003.1093;13154 P003.1081;09674 P003.1104;10146 P003.1086;12888 P003.1\
    096;13247 P003.1087;12890 P003.1102;13249 P003.1088;14499 P003.1097;14560 P003.1089"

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
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06087 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1301857) 67108864, degreeTerms% "06087 1;06\
    093 -1;16530 -1;17299 -1;18637 -1;19554 -1;18638 -1;19556 -1;22920 -1;23285 -1;22121 -1;24\
    296 -1;25869 -1;26777 -1;25871 -1;26780 -1;30460 -1;30944 -1;25139 -1;25193 -1;28282 -1;28\
    368 -1;28283 -1;28370 -1;31353 -1;31703 -1;32096 -1;32565 -1;32683 -1;32827 -1;32684 -1;32\
    828 -1;32939 -1;33066 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06093 R004.1383;16530 R004.1384;17299 R004.1385;18637 R004.1386;19554 R004.1387;18638 R004.138\
    8;19556 R004.1389;22920 R004.1390;23285 R004.1391;22121 R004.1392;24296 R004.1393;25869 R004.1\
    394;26777 R004.1395;25871 R004.1396;26780 R004.1397;30460 R004.1398;30944 R004.1399;25139 R004\
    .1447;25193 R004.1401;28282 R004.1448;28368 R004.1403;28283 R004.1449;28370 R004.1405;31353 R0\
    04.1406;31703 R004.1407;32096 R004.1408;32565 R004.1409;32683 R004.1410;32827 R004.1411;32684 \
    R004.1412;32828 R004.1413;32939 R004.1414;33066 R004.1415"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06087 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (234439) 67108864, degreeTerms% "06087 1;0609\
    2 -1;16745 -1;17299 -1;19407 -1;19554 -1;19408 -1;19556 -1;23220 -1;23285 -1;24179 -1;2429\
    6 -1;26545 -1;26777 -1;26548 -1;26780 -1;30895 -1;30944 -1;24563 -1;25193 -1;27556 -1;2836\
    8 -1;27558 -1;28370 -1;31654 -1;31703 -1;32530 -1;32565 -1;32749 -1;32827 -1;32750 -1;3282\
    8 -1;32997 -1;33066 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06092 R004.1383;16745 R004.1416;17299 R004.1385;19407 R004.1417;19554 R004.1387;19408 R004.141\
    8;19556 R004.1389;23220 R004.1419;23285 R004.1391;24179 R004.1420;24296 R004.1393;26545 R004.1\
    421;26777 R004.1395;26548 R004.1422;26780 R004.1397;30895 R004.1423;30944 R004.1399;24563 R004\
    .1424;25193 R004.1401;27556 R004.1425;28368 R004.1403;27558 R004.1426;28370 R004.1405;31654 R0\
    04.1427;31703 R004.1407;32530 R004.1428;32565 R004.1409;32749 R004.1429;32827 R004.1411;32750 \
    R004.1430;32828 R004.1413;32997 R004.1431;33066 R004.1415"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06087 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-136101) 16777216, degreeTerms% "06087 1;06091 -\
    1;18389 -1;18637 -1;19407 -1;19554 -1;22681 -1;22920 -1;23220 -1;23285 -1;25741 -1;25869 -1;26\
    545 -1;26777 -1;30420 -1;30460 -1;30895 -1;30944 -1;27420 -1;28282 -1;27556 -1;28368 -1;31313 \
    -1;31353 -1;31654 -1;31703 -1;32617 -1;32683 -1;32749 -1;32827 -1;32881 -1;32939 -1;32997 -1;3\
    3066 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06091 R004.1383;18389 R004.1433;18637 R004.1386;19407 R004.1417;19554 R004.1387;22681 R004.143\
    4;22920 R004.1390;23220 R004.1419;23285 R004.1391;25741 R004.1435;25869 R004.1394;26545 R004.1\
    421;26777 R004.1395;30420 R004.1436;30460 R004.1398;30895 R004.1423;30944 R004.1399;27420 R004\
    .1437;28282 R004.1448;27556 R004.1425;28368 R004.1403;31313 R004.1438;31353 R004.1406;31654 R0\
    04.1427;31703 R004.1407;32617 R004.1439;32683 R004.1410;32749 R004.1429;32827 R004.1411;32881 \
    R004.1440;32939 R004.1414;32997 R004.1431;33066 R004.1415"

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

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06087 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-433435) 67108864, degreeTerms% "06087 1;06090 -\
    1;18392 -1;18638 -1;19408 -1;19556 -1;22681 -1;22920 -1;23220 -1;23285 -1;25745 -1;25871 -1;26\
    548 -1;26780 -1;30420 -1;30460 -1;30895 -1;30944 -1;27421 -1;28283 -1;27558 -1;28370 -1;31313 \
    -1;31353 -1;31654 -1;31703 -1;32618 -1;32684 -1;32750 -1;32828 -1;32881 -1;32939 -1;32997 -1;3\
    3066 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06090 R004.1383;18392 R004.1450;18638 R004.1388;19408 R004.1418;19556 R004.1389;22681 R004.143\
    4;22920 R004.1390;23220 R004.1419;23285 R004.1391;25745 R004.1442;25871 R004.1396;26548 R004.1\
    422;26780 R004.1397;30420 R004.1436;30460 R004.1398;30895 R004.1423;30944 R004.1399;27421 R004\
    .1446;28283 R004.1449;27558 R004.1426;28370 R004.1405;31313 R004.1438;31353 R004.1406;31654 R0\
    04.1427;31703 R004.1407;32618 R004.1444;32684 R004.1412;32750 R004.1430;32828 R004.1413;32881 \
    R004.1440;32939 R004.1414;32997 R004.1431;33066 R004.1415"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06087 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-203517) 33554432, degreeTerms% "06087 1;06089 -\
    1;21775 -1;22121 -1;24179 -1;24296 -1;25741 -1;25869 -1;26545 -1;26777 -1;25745 -1;25871 -1;26\
    548 -1;26780 -1;30420 -1;30460 -1;30895 -1;30944 -1;32062 -1;32096 -1;32530 -1;32565 -1;32617 \
    -1;32683 -1;32749 -1;32827 -1;32618 -1;32684 -1;32750 -1;32828 -1;32881 -1;32939 -1;32997 -1;3\
    3066 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06089 R004.1383;21775 R004.1441;22121 R004.1392;24179 R004.1420;24296 R004.1393;25741 R004.143\
    5;25869 R004.1394;26545 R004.1421;26777 R004.1395;25745 R004.1442;25871 R004.1396;26548 R004.1\
    422;26780 R004.1397;30420 R004.1436;30460 R004.1398;30895 R004.1423;30944 R004.1399;32062 R004\
    .1443;32096 R004.1408;32530 R004.1428;32565 R004.1409;32617 R004.1439;32683 R004.1410;32749 R0\
    04.1429;32827 R004.1411;32618 R004.1444;32684 R004.1412;32750 R004.1430;32828 R004.1413;32881 \
    R004.1440;32939 R004.1414;32997 R004.1431;33066 R004.1415"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06087 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (343979) 67108864, degreeTerms% "06087 1;0608\
    8 -1;24160 -1;25139 -1;24563 -1;25193 -1;27420 -1;28282 -1;27556 -1;28368 -1;27421 -1;2828\
    3 -1;27558 -1;28370 -1;31313 -1;31353 -1;31654 -1;31703 -1;32062 -1;32096 -1;32530 -1;3256\
    5 -1;32617 -1;32683 -1;32749 -1;32827 -1;32618 -1;32684 -1;32750 -1;32828 -1;32881 -1;3293\
    9 -1;32997 -1;33066 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06088 R004.1383;24160 R004.1445;25139 R004.1447;24563 R004.1424;25193 R004.1401;27420 R004.143\
    7;28282 R004.1448;27556 R004.1425;28368 R004.1403;27421 R004.1446;28283 R004.1449;27558 R004.1\
    426;28370 R004.1405;31313 R004.1438;31353 R004.1406;31654 R004.1427;31703 R004.1407;32062 R004\
    .1443;32096 R004.1408;32530 R004.1428;32565 R004.1409;32617 R004.1439;32683 R004.1410;32749 R0\
    04.1429;32827 R004.1411;32618 R004.1444;32684 R004.1412;32750 R004.1430;32828 R004.1413;32881 \
    R004.1440;32939 R004.1414;32997 R004.1431;33066 R004.1415"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02450 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-430171) 67108864, degreeTerms% "02450 1;02451 \
    -1;06099 -1;07312 -1;09636 -2;10082 -2;12847 -1;13162 -1;12381 -1;12479 -1;12883 -2;13242 -2;1\
    4503 -1;14564 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02451 P003.1073;06099 P003.1103;07312 P003.1082;12381 P003.1094;12479 P003.1083;09636 P003.111\
    0;10082 P003.1107;12883 P003.1095;13242 P003.1085;09636 R004.1451;10082 P003.1108;12883 P003.1\
    096;13242 P003.1087;12847 P003.1102;13162 P003.1088;14503 P003.1097;14564 P003.1089"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02450 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (187295) 33554432, degreeTerms% "02450 1;02458 -\
    1;04865 -1;07312 -1;07333 -2;10082 -2;12457 -1;13162 -1;07310 -1;12479 -1;10078 -2;13242 -2;13\
    159 -1;14564 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02458 P003.1073;04865 P003.1074;07310 P003.1075;07333 P003.1076;10078 P003.1077;07333 P003.107\
    8;10078 P003.1079;12457 P003.1080;13159 P003.1081;07312 P003.1082;12479 P003.1083;10082 P003.1\
    107;13242 P003.1085;10082 P003.1108;13242 P003.1087;13162 P003.1088;14564 P003.1089"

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
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02450 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-162103) 67108864, degreeTerms% "02450 1;02453 \
    -1;06172 -1;09636 -1;07333 -1;10082 -1;12349 -1;12847 -1;12457 -1;13162 -1;09632 -1;12883 -1;1\
    0078 -1;13242 -1;12844 -1;14503 -1;13159 -1;14564 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02453 P003.1098;06172 P003.1099;07333 P003.1076;09632 P003.1091;10078 P003.1077;12349 P003.110\
    0;12457 P003.1080;12844 P003.1093;13159 P003.1081;09636 P003.1110;10082 P003.1107;12883 P003.1\
    095;13242 P003.1085;12847 P003.1102;13162 P003.1088;14503 P003.1097;14564 P003.1089"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-162103) 67108864, degreeTerms% "02450 1;02453 \
    -1;06172 -1;09636 -1;07333 -1;10082 -1;12349 -1;12847 -1;12457 -1;13162 -1;09632 -1;12883 -1;1\
    0078 -1;13242 -1;12844 -1;14503 -1;13159 -1;14564 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02450 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (1626747) 67108864, degreeTerms% "02450 1;02456 \
    -1;06096 -1;12381 -1;07310 -1;12479 -1;09632 -2;12883 -2;10078 -2;13242 -2;12844 -1;14503 -1;1\
    3159 -1;14564 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02456 P003.1073;06096 P003.1090;07310 P003.1075;09632 P003.1091;10078 P003.1077;09632 P003.109\
    2;10078 P003.1079;12844 P003.1093;13159 P003.1081;12381 P003.1094;12479 P003.1083;12883 P003.1\
    095;13242 P003.1085;12883 P003.1096;13242 P003.1087;14503 P003.1097;14564 P003.1089"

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

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06094 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-407561) 67108864, degreeTerms% "06094 1;06099 \
    -1;16531 -1;17300 -1;18639 -2;19557 -2;22921 -1;23286 -1;22119 -1;24297 -1;25870 -2;26779 -2;3\
    0461 -1;30945 -1;25140 -1;25195 -1;28284 -2;28371 -2;31354 -1;31704 -1;32097 -1;32566 -1;3268\
    5 -2;32829 -2;32940 -1;33067 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06099 R004.1383;16531 R004.1384;17300 R004.1385;18639 R004.1386;19557 R004.1387;18639 R004.138\
    8;19557 R004.1389;22921 R004.1390;23286 R004.1391;22119 R004.1392;24297 R004.1393;25870 R004.1\
    394;26779 R004.1395;25870 R004.1396;26779 R004.1397;30461 R004.1398;30945 R004.1399;25140 R004\
    .1447;25195 R004.1401;28284 R004.1448;28371 R004.1403;28284 R004.1449;28371 R004.1405;31354 R0\
    04.1406;31704 R004.1407;32097 R004.1408;32566 R004.1409;32685 R004.1410;32829 R004.1411;32685 \
    R004.1412;32829 R004.1413;32940 R004.1414;33067 R004.1415"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06864
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06880


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06094 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-206001) 16777216, degreeTerms% "06094 1;06098 -\
    1;16746 -1;17300 -1;19409 -2;19557 -2;23221 -1;23286 -1;24178 -1;24297 -1;26547 -2;26779 -2;30\
    896 -1;30945 -1;24565 -1;25195 -1;27559 -2;28371 -2;31655 -1;31704 -1;32531 -1;32566 -1;32751 \
    -2;32829 -2;32998 -1;33067 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06098 R004.1383;16746 R004.1416;17300 R004.1385;19409 R004.1417;19557 R004.1387;19409 R004.141\
    8;19557 R004.1389;23221 R004.1419;23286 R004.1391;24178 R004.1420;24297 R004.1393;26547 R004.1\
    421;26779 R004.1395;26547 R004.1422;26779 R004.1397;30896 R004.1423;30945 R004.1399;24565 R004\
    .1424;25195 R004.1401;27559 R004.1425;28371 R004.1403;27559 R004.1426;28371 R004.1405;31655 R0\
    04.1427;31704 R004.1407;32531 R004.1428;32566 R004.1409;32751 R004.1429;32829 R004.1411;32751 \
    R004.1430;32829 R004.1413;32998 R004.1431;33067 R004.1415"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06094 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-143001) 67108864, degreeTerms% "06094 1;06097 -\
    1;18393 -1;18639 -1;19409 -1;19557 -1;22682 -1;22921 -1;23221 -1;23286 -1;25744 -1;25870 -1;26\
    547 -1;26779 -1;30421 -1;30461 -1;30896 -1;30945 -1;27422 -1;28284 -1;27559 -1;28371 -1;31314 \
    -1;31354 -1;31655 -1;31704 -1;32619 -1;32685 -1;32751 -1;32829 -1;32882 -1;32940 -1;32998 -1;3\
    3067 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06097 R004.1432;18393 R004.1433;18639 R004.1386;19409 R004.1417;19557 R004.1387;22682 R004.143\
    4;22921 R004.1390;23221 R004.1419;23286 R004.1391;25744 R004.1435;25870 R004.1394;26547 R004.1\
    421;26779 R004.1395;30421 R004.1436;30461 R004.1398;30896 R004.1423;30945 R004.1399;27422 R004\
    .1437;28284 R004.1448;27559 R004.1425;28371 R004.1403;31314 R004.1438;31354 R004.1406;31655 R0\
    04.1427;31704 R004.1407;32619 R004.1439;32685 R004.1410;32751 R004.1429;32829 R004.1411;32882 \
    R004.1440;32940 R004.1414;32998 R004.1431;33067 R004.1415"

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

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-143001) 67108864, degreeTerms% "06094 1;06097 -\
    1;18393 -1;18639 -1;19409 -1;19557 -1;22682 -1;22921 -1;23221 -1;23286 -1;25744 -1;25870 -1;26\
    547 -1;26779 -1;30421 -1;30461 -1;30896 -1;30945 -1;27422 -1;28284 -1;27559 -1;28371 -1;31314 \
    -1;31354 -1;31655 -1;31704 -1;32619 -1;32685 -1;32751 -1;32829 -1;32882 -1;32940 -1;32998 -1;3\
    3067 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06094 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1000177) 67108864, degreeTerms% "06094 1;06096 \
    -1;21773 -1;22119 -1;24178 -1;24297 -1;25744 -2;25870 -2;26547 -2;26779 -2;30421 -1;30461 -1;3\
    0896 -1;30945 -1;32063 -1;32097 -1;32531 -1;32566 -1;32619 -2;32685 -2;32751 -2;32829 -2;3288\
    2 -1;32940 -1;32998 -1;33067 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06096 R004.1383;21773 R004.1441;22119 R004.1392;24178 R004.1420;24297 R004.1393;25744 R004.143\
    5;25870 R004.1394;26547 R004.1421;26779 R004.1395;25744 R004.1442;25870 R004.1396;26547 R004.1\
    422;26779 R004.1397;30421 R004.1436;30461 R004.1398;30896 R004.1423;30945 R004.1399;32063 R004\
    .1452;32097 R004.1408;32531 R004.1428;32566 R004.1409;32619 R004.1439;32685 R004.1410;32751 R0\
    04.1429;32829 R004.1411;32619 R004.1444;32685 R004.1412;32751 R004.1430;32829 R004.1413;32882 \
    R004.1440;32940 R004.1414;32998 R004.1431;33067 R004.1415"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06094 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-734023) 33554432, degreeTerms% "06094 1;06095 -\
    1;24161 -1;25140 -1;24565 -1;25195 -1;27422 -2;28284 -2;27559 -2;28371 -2;31314 -1;31354 -1;31\
    655 -1;31704 -1;32063 -1;32097 -1;32531 -1;32566 -1;32619 -2;32685 -2;32751 -2;32829 -2;32882 \
    -1;32940 -1;32998 -1;33067 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06095 R004.1383;24161 R004.1445;25140 R004.1447;24565 R004.1424;25195 R004.1401;27422 R004.143\
    7;28284 R004.1448;27559 R004.1425;28371 R004.1403;27422 R004.1446;28284 R004.1449;27559 R004.1\
    426;28371 R004.1405;31314 R004.1438;31354 R004.1406;31655 R004.1427;31704 R004.1407;32063 R004\
    .1452;32097 R004.1408;32531 R004.1428;32566 R004.1409;32619 R004.1439;32685 R004.1410;32751 R0\
    04.1429;32829 R004.1411;32619 R004.1444;32685 R004.1412;32751 R004.1430;32829 R004.1413;32882 \
    R004.1440;32940 R004.1414;32998 R004.1431;33067 R004.1415"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02484 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-3409121) 33554432, degreeTerms% "02484 1;02487 \
    -1;06105 -1;07323 -1;09664 -2;10110 -2;12872 -1;13187 -1;12387 -1;12484 -1;12904 -2;13263 -2;1\
    4529 -1;14590 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02487 P003.1073;06105 P003.1090;07323 P003.1075;09664 P003.1091;10110 P003.1077;09664 P003.109\
    2;10110 P003.1079;12872 P003.1093;13187 P003.1081;12387 P003.1094;12484 P003.1083;12904 P003.1\
    095;13263 P003.1085;12904 P003.1096;13263 P003.1087;14529 P003.1097;14590 P003.1089"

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
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02484 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2742301) 67108864, degreeTerms% "02484 1;02491 \
    -1;04884 -1;07323 -1;07347 -2;10110 -2;12469 -1;13187 -1;07381 -1;12484 -1;10159 -2;13263 -2;1\
    3314 -1;14590 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02491 P003.1073;04884 P003.1074;07323 P003.1075;07347 P003.1076;10110 P003.1077;07347 P003.107\
    8;10110 P003.1079;12469 P003.1080;13187 P003.1081;07381 P003.1082;12484 P003.1083;10159 P003.1\
    084;13263 P003.1085;10159 P003.1086;13263 P003.1087;13314 P003.1088;14590 P003.1089"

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
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02484 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-528103) 33554432, degreeTerms% "02484 1;02486 -\
    1;06122 -1;09664 -1;07347 -1;10110 -1;12363 -1;12872 -1;12469 -1;13187 -1;09687 -1;12904 -1;10\
    159 -1;13263 -1;12955 -1;14529 -1;13314 -1;14590 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02486 P003.1098;06122 P003.1099;07347 P003.1076;09664 P003.1091;10110 P003.1077;12363 P003.110\
    0;12469 P003.1080;12872 P003.1093;13187 P003.1081;09687 P003.1101;10159 P003.1084;12904 P003.1\
    095;13263 P003.1085;12955 P003.1102;13314 P003.1088;14529 P003.1097;14590 P003.1089"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-528103) 33554432, degreeTerms% "02484 1;02486 -\
    1;06122 -1;09664 -1;07347 -1;10110 -1;12363 -1;12872 -1;12469 -1;13187 -1;09687 -1;12904 -1;10\
    159 -1;13263 -1;12955 -1;14529 -1;13314 -1;14590 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02484 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-737089) 16777216, degreeTerms% "02484 1;02485 -\
    1;06197 -1;12387 -1;07381 -1;12484 -1;09687 -2;12904 -2;10159 -2;13263 -2;12955 -1;14529 -1;13\
    314 -1;14590 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02485 P003.1073;06197 P003.1103;07381 P003.1082;12387 P003.1094;12484 P003.1083;09687 P003.110\
    1;10159 P003.1084;12904 P003.1095;13263 P003.1085;09687 P003.1104;10159 P003.1086;12904 P003.1\
    096;13263 P003.1087;12955 P003.1102;13314 P003.1088;14529 P003.1097;14590 P003.1089"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06100 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1035875) 67108864, degreeTerms% "06100 1;0\
    6105 -1;16532 -1;17301 -1;18640 -2;19559 -2;22922 -1;23288 -1;22122 -1;24298 -1;25873 -2;2\
    6782 -2;30464 -1;30948 -1;25141 -1;25199 -1;28286 -2;28376 -2;31357 -1;31707 -1;32098 -1;3\
    2567 -1;32686 -2;32830 -2;32941 -1;33068 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06105 R004.1383;16532 R004.1384;17301 R004.1385;18640 R004.1386;19559 R004.1387;18640 R004.138\
    8;19559 R004.1389;22922 R004.1390;23288 R004.1391;22122 R004.1392;24298 R004.1393;25873 R004.1\
    394;26782 R004.1395;25873 R004.1396;26782 R004.1397;30464 R004.1398;30948 R004.1399;25141 R004\
    .1447;25199 R004.1401;28286 R004.1448;28376 R004.1403;28286 R004.1449;28376 R004.1405;31357 R0\
    04.1406;31707 R004.1407;32098 R004.1408;32567 R004.1409;32686 R004.1410;32830 R004.1411;32686 \
    R004.1412;32830 R004.1413;32941 R004.1414;33068 R004.1415"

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
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06100 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-70559) 4194304, degreeTerms% "06100 1;0610\
    4 -1;16750 -1;17301 -1;19410 -2;19559 -2;23222 -1;23288 -1;24182 -1;24298 -1;26550 -2;2678\
    2 -2;30899 -1;30948 -1;24569 -1;25199 -1;27563 -2;28376 -2;31658 -1;31707 -1;32532 -1;3256\
    7 -1;32752 -2;32830 -2;32999 -1;33068 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06104 R004.1383;16750 R004.1416;17301 R004.1385;19410 R004.1417;19559 R004.1387;19410 R004.141\
    8;19559 R004.1389;23222 R004.1419;23288 R004.1391;24182 R004.1420;24298 R004.1393;26550 R004.1\
    421;26782 R004.1395;26550 R004.1422;26782 R004.1397;30899 R004.1423;30948 R004.1399;24569 R004\
    .1424;25199 R004.1401;27563 R004.1425;28376 R004.1403;27563 R004.1426;28376 R004.1405;31658 R0\
    04.1427;31707 R004.1407;32532 R004.1428;32567 R004.1409;32752 R004.1429;32830 R004.1411;32752 \
    R004.1430;32830 R004.1413;32999 R004.1431;33068 R004.1415"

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
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06100 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-713365) 67108864, degreeTerms% "06100 1;06\
    103 -1;18390 -1;18640 -1;19410 -1;19559 -1;22683 -1;22922 -1;23222 -1;23288 -1;25743 -1;25\
    873 -1;26550 -1;26782 -1;30424 -1;30464 -1;30899 -1;30948 -1;27426 -1;28286 -1;27563 -1;28\
    376 -1;31317 -1;31357 -1;31658 -1;31707 -1;32620 -1;32686 -1;32752 -1;32830 -1;32883 -1;32\
    941 -1;32999 -1;33068 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06103 R004.1432;18390 R004.1433;18640 R004.1386;19410 R004.1417;19559 R004.1387;22683 R004.143\
    4;22922 R004.1390;23222 R004.1419;23288 R004.1391;25743 R004.1435;25873 R004.1394;26550 R004.1\
    421;26782 R004.1395;30424 R004.1436;30464 R004.1398;30899 R004.1423;30948 R004.1399;27426 R004\
    .1437;28286 R004.1448;27563 R004.1425;28376 R004.1403;31317 R004.1438;31357 R004.1406;31658 R0\
    04.1427;31707 R004.1407;32620 R004.1439;32686 R004.1410;32752 R004.1429;32830 R004.1411;32883 \
    R004.1440;32941 R004.1414;32999 R004.1431;33068 R004.1415"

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
noncomputable def row13 : WeightedRow := ⟨mkRat (-713365) 67108864, degreeTerms% "06100 1;06\
    103 -1;18390 -1;18640 -1;19410 -1;19559 -1;22683 -1;22922 -1;23222 -1;23288 -1;25743 -1;25\
    873 -1;26550 -1;26782 -1;30424 -1;30464 -1;30899 -1;30948 -1;27426 -1;28286 -1;27563 -1;28\
    376 -1;31317 -1;31357 -1;31658 -1;31707 -1;32620 -1;32686 -1;32752 -1;32830 -1;32883 -1;32\
    941 -1;32999 -1;33068 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06100 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-188529) 8388608, degreeTerms% "06100 1;06102 -\
    1;21776 -1;22122 -1;24182 -1;24298 -1;25743 -2;25873 -2;26550 -2;26782 -2;30424 -1;30464 -1;30\
    899 -1;30948 -1;32064 -1;32098 -1;32532 -1;32567 -1;32620 -2;32686 -2;32752 -2;32830 -2;32883 \
    -1;32941 -1;32999 -1;33068 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06102 R004.1383;21776 R004.1441;22122 R004.1392;24182 R004.1420;24298 R004.1393;25743 R004.143\
    5;25873 R004.1394;26550 R004.1421;26782 R004.1395;25743 R004.1442;25873 R004.1396;26550 R004.1\
    422;26782 R004.1397;30424 R004.1436;30464 R004.1398;30899 R004.1423;30948 R004.1399;32064 R004\
    .1443;32098 R004.1408;32532 R004.1428;32567 R004.1409;32620 R004.1439;32686 R004.1410;32752 R0\
    04.1429;32830 R004.1411;32620 R004.1444;32686 R004.1412;32752 R004.1430;32830 R004.1413;32883 \
    R004.1440;32941 R004.1414;32999 R004.1431;33068 R004.1415"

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
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06100 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-926155) 67108864, degreeTerms% "06100 1;06101 \
    -1;24163 -1;25141 -1;24569 -1;25199 -1;27426 -2;28286 -2;27563 -2;28376 -2;31317 -1;31357 -1;3\
    1658 -1;31707 -1;32064 -1;32098 -1;32532 -1;32567 -1;32620 -2;32686 -2;32752 -2;32830 -2;3288\
    3 -1;32941 -1;32999 -1;33068 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06101 R004.1383;24163 R004.1445;25141 R004.1447;24569 R004.1424;25199 R004.1401;27426 R004.143\
    7;28286 R004.1448;27563 R004.1425;28376 R004.1403;27426 R004.1446;28286 R004.1449;27563 R004.1\
    426;28376 R004.1405;31317 R004.1438;31357 R004.1406;31658 R004.1427;31707 R004.1407;32064 R004\
    .1443;32098 R004.1408;32532 R004.1428;32567 R004.1409;32620 R004.1439;32686 R004.1410;32752 R0\
    04.1429;32830 R004.1411;32620 R004.1444;32686 R004.1412;32752 R004.1430;32830 R004.1413;32883 \
    R004.1440;32941 R004.1414;32999 R004.1431;33068 R004.1415"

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

end EN.Certificate.ReplayDegreeRows.Rows06880
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06896


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02494 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-748805) 16777216, degreeTerms% "02494 1;02495 -\
    1;06111 -1;07389 -1;09737 -2;10209 -2;12989 -1;13348 -1;12426 -1;12509 -1;13026 -2;13385 -2;14\
    533 -1;14594 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02495 P003.1073;06111 P003.1103;07389 P003.1082;12426 P003.1094;12509 P003.1083;09737 P003.111\
    0;10209 P003.1107;13026 P003.1095;13385 P003.1085;09737 R004.1451;10209 P003.1108;13026 P003.1\
    096;13385 P003.1087;12989 P003.1102;13348 P003.1088;14533 P003.1097;14594 P003.1089"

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
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02494 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-24969) 4194304, degreeTerms% "02494 1;02502 -1;\
    04897 -1;07389 -1;07404 -2;10209 -2;12498 -1;13348 -1;07387 -1;12509 -1;10205 -2;13385 -2;1334\
    5 -1;14594 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02502 P003.1073;04897 P003.1074;07387 P003.1075;07404 P003.1076;10205 P003.1077;07404 P003.107\
    8;10205 P003.1079;12498 P003.1080;13345 P003.1081;07389 P003.1082;12509 P003.1083;10209 P003.1\
    107;13385 P003.1085;10209 P003.1108;13385 P003.1087;13348 P003.1088;14594 P003.1089"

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
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02494 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-743103) 67108864, degreeTerms% "02494 1;02497 -\
    1;06204 -1;09737 -1;07404 -1;10209 -1;12408 -1;12989 -1;12498 -1;13348 -1;09733 -1;13026 -1;10\
    205 -1;13385 -1;12986 -1;14533 -1;13345 -1;14594 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02497 P003.1098;06204 P003.1099;07404 P003.1076;09733 P003.1091;10205 P003.1077;12408 P003.110\
    0;12498 P003.1080;12986 P003.1093;13345 P003.1081;09737 P003.1110;10209 P003.1107;13026 P003.1\
    095;13385 P003.1085;12989 P003.1102;13348 P003.1088;14533 P003.1097;14594 P003.1089"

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

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-743103) 67108864, degreeTerms% "02494 1;02497 -\
    1;06204 -1;09737 -1;07404 -1;10209 -1;12408 -1;12989 -1;12498 -1;13348 -1;09733 -1;13026 -1;10\
    205 -1;13385 -1;12986 -1;14533 -1;13345 -1;14594 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02494 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-666239) 67108864, degreeTerms% "02494 1;02500 -\
    1;06108 -1;12426 -1;07387 -1;12509 -1;09733 -2;13026 -2;10205 -2;13385 -2;12986 -1;14533 -1;13\
    345 -1;14594 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02500 P003.1073;06108 P003.1090;07387 P003.1075;09733 P003.1091;10205 P003.1077;09733 P003.109\
    2;10205 P003.1079;12986 P003.1093;13345 P003.1081;12426 P003.1094;12509 P003.1083;13026 P003.1\
    095;13385 P003.1085;13026 P003.1096;13385 P003.1087;14533 P003.1097;14594 P003.1089"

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
  DegreeReuse.fromVerified 4 ⟨761, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06106 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-2701915) 67108864, degreeTerms% "06106 1;06111 \
    -1;16533 -1;17302 -1;18650 -2;19569 -2;22931 -1;23297 -1;22108 -1;24300 -1;25884 -2;26794 -2;3\
    0465 -1;30949 -1;25149 -1;25232 -1;28303 -2;28423 -2;31358 -1;31708 -1;32099 -1;32568 -1;3268\
    7 -2;32831 -2;32942 -1;33069 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06111 R004.1383;16533 R004.1384;17302 R004.1385;18650 R004.1386;19569 R004.1387;18650 R004.138\
    8;19569 R004.1389;22931 R004.1390;23297 R004.1391;22108 R004.1392;24300 R004.1393;25884 R004.1\
    394;26794 R004.1395;25884 R004.1396;26794 R004.1397;30465 R004.1398;30949 R004.1399;25149 R004\
    .1400;25232 R004.1401;28303 R004.1402;28423 R004.1403;28303 R004.1404;28423 R004.1405;31358 R0\
    04.1453;31708 R004.1454;32099 R004.1408;32568 R004.1409;32687 R004.1410;32831 R004.1411;32687 \
    R004.1412;32831 R004.1413;32942 R004.1414;33069 R004.1415"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06106 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-7641) 2097152, degreeTerms% "06106 1;06110 \
    -1;16767 -1;17302 -1;19411 -2;19569 -2;23223 -1;23297 -1;24183 -1;24300 -1;26552 -2;26794 \
    -2;30900 -1;30949 -1;24593 -1;25232 -1;27600 -2;28423 -2;31667 -1;31708 -1;32533 -1;32568 \
    -1;32753 -2;32831 -2;33000 -1;33069 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06110 R004.1383;16767 R004.1416;17302 R004.1385;19411 R004.1417;19569 R004.1387;19411 R004.141\
    8;19569 R004.1389;23223 R004.1419;23297 R004.1391;24183 R004.1420;24300 R004.1393;26552 R004.1\
    421;26794 R004.1395;26552 R004.1422;26794 R004.1397;30900 R004.1423;30949 R004.1399;24593 R004\
    .1424;25232 R004.1401;27600 R004.1425;28423 R004.1403;27600 R004.1426;28423 R004.1405;31667 R0\
    04.1427;31708 R004.1454;32533 R004.1428;32568 R004.1409;32753 R004.1429;32831 R004.1411;32753 \
    R004.1430;32831 R004.1413;33000 R004.1431;33069 R004.1415"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06106 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-20377) 16777216, degreeTerms% "06106 1;0610\
    9 -1;18394 -1;18650 -1;19411 -1;19569 -1;22685 -1;22931 -1;23223 -1;23297 -1;25747 -1;2588\
    4 -1;26552 -1;26794 -1;30425 -1;30465 -1;30900 -1;30949 -1;27440 -1;28303 -1;27600 -1;2842\
    3 -1;31325 -1;31358 -1;31667 -1;31708 -1;32621 -1;32687 -1;32753 -1;32831 -1;32884 -1;3294\
    2 -1;33000 -1;33069 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06109 R004.1432;18394 R004.1433;18650 R004.1386;19411 R004.1417;19569 R004.1387;22685 R004.143\
    4;22931 R004.1390;23223 R004.1419;23297 R004.1391;25747 R004.1435;25884 R004.1394;26552 R004.1\
    421;26794 R004.1395;30425 R004.1436;30465 R004.1398;30900 R004.1423;30949 R004.1399;27440 R004\
    .1437;28303 R004.1402;27600 R004.1425;28423 R004.1403;31325 R004.1438;31358 R004.1453;31667 R0\
    04.1427;31708 R004.1454;32621 R004.1439;32687 R004.1410;32753 R004.1429;32831 R004.1411;32884 \
    R004.1440;32942 R004.1414;33000 R004.1431;33069 R004.1415"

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

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-20377) 16777216, degreeTerms% "06106 1;0610\
    9 -1;18394 -1;18650 -1;19411 -1;19569 -1;22685 -1;22931 -1;23223 -1;23297 -1;25747 -1;2588\
    4 -1;26552 -1;26794 -1;30425 -1;30465 -1;30900 -1;30949 -1;27440 -1;28303 -1;27600 -1;2842\
    3 -1;31325 -1;31358 -1;31667 -1;31708 -1;32621 -1;32687 -1;32753 -1;32831 -1;32884 -1;3294\
    2 -1;33000 -1;33069 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06106 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1056283) 67108864, degreeTerms% "06106 1;06108 \
    -1;21766 -1;22108 -1;24183 -1;24300 -1;25747 -2;25884 -2;26552 -2;26794 -2;30425 -1;30465 -1;3\
    0900 -1;30949 -1;32065 -1;32099 -1;32533 -1;32568 -1;32621 -2;32687 -2;32753 -2;32831 -2;3288\
    4 -1;32942 -1;33000 -1;33069 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06108 R004.1383;21766 R004.1441;22108 R004.1392;24183 R004.1420;24300 R004.1393;25747 R004.143\
    5;25884 R004.1394;26552 R004.1421;26794 R004.1395;25747 R004.1442;25884 R004.1396;26552 R004.1\
    422;26794 R004.1397;30425 R004.1436;30465 R004.1398;30900 R004.1423;30949 R004.1399;32065 R004\
    .1452;32099 R004.1408;32533 R004.1428;32568 R004.1409;32621 R004.1439;32687 R004.1410;32753 R0\
    04.1429;32831 R004.1411;32621 R004.1444;32687 R004.1412;32753 R004.1430;32831 R004.1413;32884 \
    R004.1440;32942 R004.1414;33000 R004.1431;33069 R004.1415"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06106 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-383569) 67108864, degreeTerms% "06106 1;06107 \
    -1;24172 -1;25149 -1;24593 -1;25232 -1;27440 -2;28303 -2;27600 -2;28423 -2;31325 -1;31358 -1;3\
    1667 -1;31708 -1;32065 -1;32099 -1;32533 -1;32568 -1;32621 -2;32687 -2;32753 -2;32831 -2;3288\
    4 -1;32942 -1;33000 -1;33069 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06107 R004.1383;24172 R004.1445;25149 R004.1400;24593 R004.1424;25232 R004.1401;27440 R004.143\
    7;28303 R004.1402;27600 R004.1425;28423 R004.1403;27440 R004.1446;28303 R004.1404;27600 R004.1\
    426;28423 R004.1405;31325 R004.1438;31358 R004.1453;31667 R004.1427;31708 R004.1454;32065 R004\
    .1452;32099 R004.1408;32533 R004.1428;32568 R004.1409;32621 R004.1439;32687 R004.1410;32753 R0\
    04.1429;32831 R004.1411;32621 R004.1444;32687 R004.1412;32753 R004.1430;32831 R004.1413;32884 \
    R004.1440;32942 R004.1414;33000 R004.1431;33069 R004.1415"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06112 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-238621) 67108864, degreeTerms% "06112 1;06117 \
    -1;16534 -1;17304 -1;18651 -2;19570 -2;22932 -1;23298 -1;22111 -1;24302 -1;25885 -2;26795 -2;3\
    0466 -1;30950 -1;25144 -1;25229 -1;28297 -2;28419 -2;31359 -1;31709 -1;32100 -1;32569 -1;3268\
    8 -2;32832 -2;32943 -1;33070 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06117 R004.1383;16534 R004.1384;17304 R004.1385;18651 R004.1386;19570 R004.1387;18651 R004.138\
    8;19570 R004.1389;22932 R004.1390;23298 R004.1391;22111 R004.1392;24302 R004.1393;25885 R004.1\
    394;26795 R004.1395;25885 R004.1396;26795 R004.1397;30466 R004.1398;30950 R004.1399;25144 R004\
    .1400;25229 R004.1401;28297 R004.1402;28419 R004.1403;28297 R004.1404;28419 R004.1405;31359 R0\
    04.1406;31709 R004.1407;32100 R004.1408;32569 R004.1409;32688 R004.1410;32832 R004.1411;32688 \
    R004.1412;32832 R004.1413;32943 R004.1414;33070 R004.1415"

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
  DegreeReuse.fromVerified 4 ⟨761, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06112 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-548855) 67108864, degreeTerms% "06112 1;06116 \
    -1;16768 -1;17304 -1;19412 -2;19570 -2;23224 -1;23298 -1;24184 -1;24302 -1;26553 -2;26795 -2;3\
    0901 -1;30950 -1;24590 -1;25229 -1;27596 -2;28419 -2;31660 -1;31709 -1;32534 -1;32569 -1;3275\
    4 -2;32832 -2;33001 -1;33070 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06116 R004.1383;16768 R004.1416;17304 R004.1385;19412 R004.1417;19570 R004.1387;19412 R004.141\
    8;19570 R004.1389;23224 R004.1419;23298 R004.1391;24184 R004.1420;24302 R004.1393;26553 R004.1\
    421;26795 R004.1395;26553 R004.1422;26795 R004.1397;30901 R004.1423;30950 R004.1399;24590 R004\
    .1424;25229 R004.1401;27596 R004.1425;28419 R004.1403;27596 R004.1426;28419 R004.1405;31660 R0\
    04.1427;31709 R004.1407;32534 R004.1428;32569 R004.1409;32754 R004.1429;32832 R004.1411;32754 \
    R004.1430;32832 R004.1413;33001 R004.1431;33070 R004.1415"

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
  DegreeReuse.fromVerified 4 ⟨761, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06112 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-60983) 16777216, degreeTerms% "06112 1;06115 -\
    1;18395 -1;18651 -1;19412 -1;19570 -1;22686 -1;22932 -1;23224 -1;23298 -1;25748 -1;25885 -1;26\
    553 -1;26795 -1;30426 -1;30466 -1;30901 -1;30950 -1;27436 -1;28297 -1;27596 -1;28419 -1;31319 \
    -1;31359 -1;31660 -1;31709 -1;32622 -1;32688 -1;32754 -1;32832 -1;32885 -1;32943 -1;33001 -1;3\
    3070 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06115 R004.1432;18395 R004.1433;18651 R004.1386;19412 R004.1417;19570 R004.1387;22686 R004.143\
    4;22932 R004.1390;23224 R004.1419;23298 R004.1391;25748 R004.1435;25885 R004.1394;26553 R004.1\
    421;26795 R004.1395;30426 R004.1436;30466 R004.1398;30901 R004.1423;30950 R004.1399;27436 R004\
    .1437;28297 R004.1402;27596 R004.1425;28419 R004.1403;31319 R004.1438;31359 R004.1406;31660 R0\
    04.1427;31709 R004.1407;32622 R004.1439;32688 R004.1410;32754 R004.1429;32832 R004.1411;32885 \
    R004.1440;32943 R004.1414;33001 R004.1431;33070 R004.1415"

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
noncomputable def row14 : WeightedRow := ⟨mkRat (-60983) 16777216, degreeTerms% "06112 1;06115 -\
    1;18395 -1;18651 -1;19412 -1;19570 -1;22686 -1;22932 -1;23224 -1;23298 -1;25748 -1;25885 -1;26\
    553 -1;26795 -1;30426 -1;30466 -1;30901 -1;30950 -1;27436 -1;28297 -1;27596 -1;28419 -1;31319 \
    -1;31359 -1;31660 -1;31709 -1;32622 -1;32688 -1;32754 -1;32832 -1;32885 -1;32943 -1;33001 -1;3\
    3070 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06112 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (75237) 67108864, degreeTerms% "06112 1;0611\
    4 -1;21768 -1;22111 -1;24184 -1;24302 -1;25748 -2;25885 -2;26553 -2;26795 -2;30426 -1;3046\
    6 -1;30901 -1;30950 -1;32066 -1;32100 -1;32534 -1;32569 -1;32622 -2;32688 -2;32754 -2;3283\
    2 -2;32885 -1;32943 -1;33001 -1;33070 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06114 R004.1383;21768 R004.1441;22111 R004.1392;24184 R004.1420;24302 R004.1393;25748 R004.143\
    5;25885 R004.1394;26553 R004.1421;26795 R004.1395;25748 R004.1442;25885 R004.1396;26553 R004.1\
    422;26795 R004.1397;30426 R004.1436;30466 R004.1398;30901 R004.1423;30950 R004.1399;32066 R004\
    .1443;32100 R004.1408;32534 R004.1428;32569 R004.1409;32622 R004.1439;32688 R004.1410;32754 R0\
    04.1429;32832 R004.1411;32622 R004.1444;32688 R004.1412;32754 R004.1430;32832 R004.1413;32885 \
    R004.1440;32943 R004.1414;33001 R004.1431;33070 R004.1415"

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

end EN.Certificate.ReplayDegreeRows.Rows06896
end
end
