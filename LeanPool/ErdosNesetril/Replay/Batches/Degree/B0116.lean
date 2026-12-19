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
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.R004
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.R005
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
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskMoves.Rows07488

public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P022

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section

/- ENReplay.Batches.Degree.B0116 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows07424


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06466 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-123311) 4194304, degreeTerms% "06466 1;0646\
    7 -1;24747 -1;25211 -1;24973 -1;25410 -1;27746 -1;28390 -1;27915 -1;29059 -1;28490 -1;2861\
    1 -1;29150 -1;29294 -1;31420 -1;31486 -1;31783 -1;31861 -1;32221 -1;32287 -1;32720 -1;3279\
    8 -1;33173 -1;33251 -1;33844 -1;33899 -1;33386 -1;33464 -1;33945 -1;33996 -1;34077 -1;3416\
    8 -1;34259 -1;34364 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06467 R004.1546;24747 R005.1609;25211 R004.1563;24973 R004.1587;25410 R004.1564;27746 R004.159\
    9;28390 R004.1565;27915 R004.1588;29059 R004.1566;28490 R005.1605;28611 R004.1567;29150 R004.1\
    589;29294 R004.1568;31420 R005.1600;31486 R005.1616;31783 R004.1590;31861 R005.1617;32221 R005\
    .1608;32287 R004.1571;32720 R004.1591;32798 R004.1572;33173 R005.1601;33251 R004.1573;33844 R0\
    04.1592;33899 R004.1574;33386 R005.1606;33464 R004.1575;33945 R004.1593;33996 R004.1576;34077 \
    R005.1602;34168 R004.1577;34259 R004.1594;34364 R004.1578"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06473 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-458199) 33554432, degreeTerms% "06473 1;06479 -\
    1;16589 -1;17362 -1;18682 -1;19674 -1;18749 -1;19771 -1;23024 -1;23382 -1;22292 -1;24375 -1;25\
    924 -1;26920 -1;26347 -1;27143 -1;30599 -1;31110 -1;25202 -1;25409 -1;28389 -1;29058 -1;28610 \
    -1;29293 -1;31486 -1;31861 -1;32288 -1;32799 -1;33252 -1;33900 -1;33465 -1;33997 -1;34169 -1;3\
    4365 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06479 R004.1546;16589 R004.1547;17362 R004.1548;18682 R005.1614;19674 R004.1550;18749 R004.155\
    1;19771 R004.1552;23024 R004.1553;23382 R004.1554;22292 R004.1555;24375 R004.1556;25924 R005.1\
    615;26920 R004.1558;26347 R004.1559;27143 R004.1560;30599 R004.1561;31110 R004.1562;25202 R004\
    .1563;25409 R004.1564;28389 R004.1565;29058 R004.1566;28610 R004.1567;29293 R004.1568;31486 R0\
    04.1569;31861 R004.1570;32288 R004.1571;32799 R004.1572;33252 R004.1573;33900 R004.1574;33465 \
    R004.1575;33997 R004.1576;34169 R004.1577;34365 R004.1578"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06473 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-746511) 33554432, degreeTerms% "06473 1;06478 -\
    1;17006 -1;17362 -1;19476 -1;19674 -1;19562 -1;19771 -1;23291 -1;23382 -1;24245 -1;24375 -1;26\
    665 -1;26920 -1;27023 -1;27143 -1;31031 -1;31110 -1;24972 -1;25409 -1;27914 -1;29058 -1;29149 \
    -1;29293 -1;31782 -1;31861 -1;32721 -1;32799 -1;33845 -1;33900 -1;33946 -1;33997 -1;34260 -1;3\
    4365 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06478 R004.1546;17006 R004.1579;17362 R004.1548;19476 R004.1580;19674 R004.1550;19562 R004.158\
    1;19771 R004.1552;23291 R004.1582;23382 R004.1554;24245 R004.1583;24375 R004.1556;26665 R004.1\
    584;26920 R004.1558;27023 R005.1610;27143 R004.1560;31031 R004.1586;31110 R004.1562;24972 R004\
    .1587;25409 R004.1564;27914 R004.1588;29058 R004.1566;29149 R004.1589;29293 R004.1568;31782 R0\
    04.1590;31861 R004.1570;32721 R004.1591;32799 R004.1572;33845 R004.1592;33900 R004.1574;33946 \
    R004.1593;33997 R004.1576;34260 R004.1594;34365 R004.1578"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06473 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1358709) 67108864, degreeTerms% "06473 1;06\
    477 -1;18409 -1;18682 -1;19476 -1;19674 -1;22766 -1;23024 -1;23291 -1;23382 -1;25786 -1;25\
    924 -1;26665 -1;26920 -1;30532 -1;30599 -1;31031 -1;31110 -1;27745 -1;28389 -1;27914 -1;29\
    058 -1;31419 -1;31486 -1;31782 -1;31861 -1;33174 -1;33252 -1;33845 -1;33900 -1;34078 -1;34\
    169 -1;34260 -1;34365 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06477 R004.1546;18409 R004.1595;18682 R005.1614;19476 R004.1580;19674 R004.1550;22766 R004.159\
    6;23024 R004.1553;23291 R004.1582;23382 R004.1554;25786 R004.1597;25924 R005.1615;26665 R004.1\
    584;26920 R004.1558;30532 R004.1598;30599 R004.1561;31031 R004.1586;31110 R004.1562;27745 R004\
    .1599;28389 R004.1565;27914 R004.1588;29058 R004.1566;31419 R005.1600;31486 R004.1569;31782 R0\
    04.1590;31861 R004.1570;33174 R005.1601;33252 R004.1573;33845 R004.1592;33900 R004.1574;34078 \
    R005.1602;34169 R004.1577;34260 R004.1594;34365 R004.1578"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06473 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-755223) 67108864, degreeTerms% "06473 1;06476 -\
    1;18523 -1;18749 -1;19562 -1;19771 -1;22766 -1;23024 -1;23291 -1;23382 -1;26181 -1;26347 -1;27\
    023 -1;27143 -1;30532 -1;30599 -1;31031 -1;31110 -1;28489 -1;28610 -1;29149 -1;29293 -1;31419 \
    -1;31486 -1;31782 -1;31861 -1;33387 -1;33465 -1;33946 -1;33997 -1;34078 -1;34169 -1;34260 -1;3\
    4365 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06476 R004.1546;18523 R005.1603;18749 R004.1551;19562 R004.1581;19771 R004.1552;22766 R004.159\
    6;23024 R004.1553;23291 R004.1582;23382 R004.1554;26181 R005.1604;26347 R004.1559;27023 R005.1\
    610;27143 R004.1560;30532 R004.1598;30599 R004.1561;31031 R004.1586;31110 R004.1562;28489 R005\
    .1605;28610 R004.1567;29149 R004.1589;29293 R004.1568;31419 R005.1600;31486 R004.1569;31782 R0\
    04.1590;31861 R004.1570;33387 R005.1606;33465 R004.1575;33946 R004.1593;33997 R004.1576;34078 \
    R005.1602;34169 R004.1577;34260 R004.1594;34365 R004.1578"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06473 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1454423) 33554432, degreeTerms% "06473 1;06\
    475 -1;21876 -1;22292 -1;24245 -1;24375 -1;25786 -1;25924 -1;26665 -1;26920 -1;26181 -1;26\
    347 -1;27023 -1;27143 -1;30532 -1;30599 -1;31031 -1;31110 -1;32222 -1;32288 -1;32721 -1;32\
    799 -1;33174 -1;33252 -1;33845 -1;33900 -1;33387 -1;33465 -1;33946 -1;33997 -1;34078 -1;34\
    169 -1;34260 -1;34365 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06475 R004.1546;21876 R005.1607;22292 R004.1555;24245 R004.1583;24375 R004.1556;25786 R004.159\
    7;25924 R005.1615;26665 R004.1584;26920 R004.1558;26181 R005.1604;26347 R004.1559;27023 R005.1\
    610;27143 R004.1560;30532 R004.1598;30599 R004.1561;31031 R004.1586;31110 R004.1562;32222 R005\
    .1608;32288 R004.1571;32721 R004.1591;32799 R004.1572;33174 R005.1601;33252 R004.1573;33845 R0\
    04.1592;33900 R004.1574;33387 R005.1606;33465 R004.1575;33946 R004.1593;33997 R004.1576;34078 \
    R005.1602;34169 R004.1577;34260 R004.1594;34365 R004.1578"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06473 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-230843) 67108864, degreeTerms% "06473 1;06474 -\
    1;24742 -1;25202 -1;24972 -1;25409 -1;27745 -1;28389 -1;27914 -1;29058 -1;28489 -1;28610 -1;29\
    149 -1;29293 -1;31419 -1;31486 -1;31782 -1;31861 -1;32222 -1;32288 -1;32721 -1;32799 -1;33174 \
    -1;33252 -1;33845 -1;33900 -1;33387 -1;33465 -1;33946 -1;33997 -1;34078 -1;34169 -1;34260 -1;3\
    4365 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06474 R004.1546;24742 R005.1609;25202 R004.1563;24972 R004.1587;25409 R004.1564;27745 R004.159\
    9;28389 R004.1565;27914 R004.1588;29058 R004.1566;28489 R005.1605;28610 R004.1567;29149 R004.1\
    589;29293 R004.1568;31419 R005.1600;31486 R004.1569;31782 R004.1590;31861 R004.1570;32222 R005\
    .1608;32288 R004.1571;32721 R004.1591;32799 R004.1572;33174 R005.1601;33252 R004.1573;33845 R0\
    04.1592;33900 R004.1574;33387 R005.1606;33465 R004.1575;33946 R004.1593;33997 R004.1576;34078 \
    R005.1602;34169 R004.1577;34260 R004.1594;34365 R004.1578"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02867 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-703465) 67108864, degreeTerms% "02867 1;02870 -\
    1;06486 -1;07934 -1;10224 -1;10763 -1;10508 -1;11365 -1;13686 -1;14134 -1;12618 -1;13167 -1;13\
    632 -1;14080 -1;14799 -1;14999 -1;15179 -1;15341 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02870 P000.0048;06486 P000.0073;07934 P000.0051;10224 P000.0087;10763 P000.0052;12618 P000.007\
    4;13167 P000.0055;13632 P000.0088;14080 P000.0056;10508 P000.0075;11365 P000.0059;13686 P000.0\
    070;14134 P000.0060;14799 P000.0076;14999 P000.0063;15179 P000.0072;15341 P000.0064"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02867 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-194847) 33554432, degreeTerms% "02867 1;02879 -\
    1;05723 -1;07934 -1;07895 -1;10763 -1;10129 -1;11365 -1;13212 -1;14134 -1;10087 -1;13167 -1;11\
    284 -1;14080 -1;14617 -1;14999 -1;14922 -1;15341 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02879 P000.0048;05723 P000.0049;07895 P000.0050;07934 P000.0051;10763 P000.0052;10087 P000.005\
    3;11284 P000.0054;13167 P000.0055;14080 P000.0056;10129 P000.0057;13212 P000.0058;11365 P000.0\
    059;14134 P000.0060;14617 P000.0081;14922 P000.0062;14999 P000.0063;15341 P000.0064"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02867 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1581) 524288, degreeTerms% "02867 1;02874 -1;06\
    414 -1;10224 -1;07895 -1;10763 -1;12653 -1;13686 -1;13212 -1;14134 -1;10421 -1;13632 -1;11284 \
    -1;14080 -1;14703 -1;15179 -1;14922 -1;15341 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02874 P000.0048;06414 P000.0065;07895 P000.0050;10224 P000.0087;10763 P000.0052;10421 P000.006\
    7;11284 P000.0054;13632 P000.0088;14080 P000.0056;12653 P000.0089;13212 P000.0058;13686 P000.0\
    070;14134 P000.0060;14703 P000.0090;14922 P000.0062;15179 P000.0072;15341 P000.0064"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02867 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-710181) 67108864, degreeTerms% "02867 1;02868 \
    -1;08856 -1;10508 -1;10129 -1;11365 -1;12653 -1;13686 -1;13212 -1;14134 -1;13613 -1;14799 -1;1\
    4617 -1;14999 -1;14703 -1;15179 -1;14922 -1;15341 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02868 P000.0048;08856 P000.0079;10129 P000.0057;12653 P000.0089;13212 P000.0058;10508 P000.007\
    5;11365 P000.0059;13686 P000.0070;14134 P000.0060;13613 P000.0078;14617 P000.0081;14703 P000.0\
    090;14922 P000.0062;14799 P000.0076;14999 P000.0063;15179 P000.0072;15341 P000.0064"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02867 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-527743) 67108864, degreeTerms% "02867 1;02869 \
    -1;08827 -1;12618 -1;10087 -1;13167 -1;10421 -1;13632 -1;11284 -1;14080 -1;13613 -1;14799 -1;1\
    4617 -1;14999 -1;14703 -1;15179 -1;14922 -1;15341 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02869 P000.0048;08827 P000.0077;10087 P000.0053;10421 P000.0067;11284 P000.0054;12618 P000.007\
    4;13167 P000.0055;13632 P000.0088;14080 P000.0056;13613 P000.0078;14617 P000.0081;14703 P000.0\
    090;14922 P000.0062;14799 P000.0076;14999 P000.0063;15179 P000.0072;15341 P000.0064"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06480 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-103401) 33554432, degreeTerms% "06480 1;06\
    486 -1;16590 -1;17363 -1;18683 -1;19675 -1;18751 -1;19773 -1;23025 -1;23383 -1;22295 -1;24\
    376 -1;25925 -1;26921 -1;26350 -1;27146 -1;30600 -1;31112 -1;25212 -1;25402 -1;28391 -1;29\
    050 -1;28613 -1;29297 -1;31487 -1;31863 -1;32291 -1;32803 -1;33256 -1;33904 -1;33470 -1;34\
    002 -1;34170 -1;34366 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06486 R004.1546;16590 R004.1547;17363 R004.1548;18683 R005.1614;19675 R004.1550;18751 R004.155\
    1;19773 R004.1552;23025 R004.1553;23383 R004.1554;22295 R004.1555;24376 R004.1556;25925 R005.1\
    615;26921 R004.1558;26350 R004.1559;27146 R004.1560;30600 R004.1561;31112 R004.1562;25212 R004\
    .1563;25402 R005.1612;28391 R004.1565;29050 R005.1613;28613 R004.1567;29297 R004.1568;31487 R0\
    04.1569;31863 R004.1570;32291 R004.1571;32803 R004.1572;33256 R004.1573;33904 R004.1574;33470 \
    R004.1575;34002 R004.1576;34170 R004.1577;34366 R004.1578"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06480 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-576331) 67108864, degreeTerms% "06480 1;06\
    485 -1;16982 -1;17363 -1;19477 -1;19675 -1;19564 -1;19773 -1;23292 -1;23383 -1;24246 -1;24\
    376 -1;26666 -1;26921 -1;27026 -1;27146 -1;31033 -1;31112 -1;24945 -1;25402 -1;27883 -1;29\
    050 -1;29153 -1;29297 -1;31785 -1;31863 -1;32725 -1;32803 -1;33849 -1;33904 -1;33951 -1;34\
    002 -1;34261 -1;34366 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06485 R004.1546;16982 R004.1579;17363 R004.1548;19477 R004.1580;19675 R004.1550;19564 R004.158\
    1;19773 R004.1552;23292 R004.1582;23383 R004.1554;24246 R004.1583;24376 R004.1556;26666 R004.1\
    584;26921 R004.1558;27026 R005.1610;27146 R004.1560;31033 R004.1586;31112 R004.1562;24945 R004\
    .1587;25402 R005.1612;27883 R004.1588;29050 R005.1613;29153 R004.1589;29297 R004.1568;31785 R0\
    04.1590;31863 R004.1570;32725 R004.1591;32803 R004.1572;33849 R004.1592;33904 R004.1574;33951 \
    R004.1593;34002 R004.1576;34261 R004.1594;34366 R004.1578"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06480 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (294073) 67108864, degreeTerms% "06480 1;06484 -\
    1;18407 -1;18683 -1;19477 -1;19675 -1;22767 -1;23025 -1;23292 -1;23383 -1;25787 -1;25925 -1;26\
    666 -1;26921 -1;30533 -1;30600 -1;31033 -1;31112 -1;27730 -1;28391 -1;27883 -1;29050 -1;31421 \
    -1;31487 -1;31785 -1;31863 -1;33178 -1;33256 -1;33849 -1;33904 -1;34079 -1;34170 -1;34261 -1;3\
    4366 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06484 R004.1546;18407 R005.1618;18683 R005.1614;19477 R004.1580;19675 R004.1550;22767 R004.159\
    6;23025 R004.1553;23292 R004.1582;23383 R004.1554;25787 R004.1597;25925 R005.1615;26666 R004.1\
    584;26921 R004.1558;30533 R004.1598;30600 R004.1561;31033 R004.1586;31112 R004.1562;27730 R005\
    .1619;28391 R004.1565;27883 R004.1588;29050 R005.1613;31421 R005.1600;31487 R004.1569;31785 R0\
    04.1590;31863 R004.1570;33178 R005.1601;33256 R004.1573;33849 R004.1592;33904 R004.1574;34079 \
    R005.1602;34170 R004.1577;34261 R004.1594;34366 R004.1578"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06480 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (436407) 67108864, degreeTerms% "06480 1;06483 -\
    1;18527 -1;18751 -1;19564 -1;19773 -1;22767 -1;23025 -1;23292 -1;23383 -1;26186 -1;26350 -1;27\
    026 -1;27146 -1;30533 -1;30600 -1;31033 -1;31112 -1;28492 -1;28613 -1;29153 -1;29297 -1;31421 \
    -1;31487 -1;31785 -1;31863 -1;33392 -1;33470 -1;33951 -1;34002 -1;34079 -1;34170 -1;34261 -1;3\
    4366 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06483 R004.1546;18527 R005.1603;18751 R004.1551;19564 R004.1581;19773 R004.1552;22767 R004.159\
    6;23025 R004.1553;23292 R004.1582;23383 R004.1554;26186 R005.1604;26350 R004.1559;27026 R005.1\
    610;27146 R004.1560;30533 R004.1598;30600 R004.1561;31033 R004.1586;31112 R004.1562;28492 R005\
    .1605;28613 R004.1567;29153 R004.1589;29297 R004.1568;31421 R005.1600;31487 R004.1569;31785 R0\
    04.1590;31863 R004.1570;33392 R005.1606;33470 R004.1575;33951 R004.1593;34002 R004.1576;34079 \
    R005.1602;34170 R004.1577;34261 R004.1594;34366 R004.1578"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07424
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07440


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06480 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-76533) 67108864, degreeTerms% "06480 1;0648\
    2 -1;21879 -1;22295 -1;24246 -1;24376 -1;25787 -1;25925 -1;26666 -1;26921 -1;26186 -1;2635\
    0 -1;27026 -1;27146 -1;30533 -1;30600 -1;31033 -1;31112 -1;32225 -1;32291 -1;32725 -1;3280\
    3 -1;33178 -1;33256 -1;33849 -1;33904 -1;33392 -1;33470 -1;33951 -1;34002 -1;34079 -1;3417\
    0 -1;34261 -1;34366 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06482 R004.1546;21879 R005.1607;22295 R004.1555;24246 R004.1583;24376 R004.1556;25787 R004.159\
    7;25925 R005.1615;26666 R004.1584;26921 R004.1558;26186 R005.1604;26350 R004.1559;27026 R005.1\
    610;27146 R004.1560;30533 R004.1598;30600 R004.1561;31033 R004.1586;31112 R004.1562;32225 R005\
    .1608;32291 R004.1571;32725 R004.1591;32803 R004.1572;33178 R005.1601;33256 R004.1573;33849 R0\
    04.1592;33904 R004.1574;33392 R005.1606;33470 R004.1575;33951 R004.1593;34002 R004.1576;34079 \
    R005.1602;34170 R004.1577;34261 R004.1594;34366 R004.1578"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06480 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (24743) 8388608, degreeTerms% "06480 1;06481 \
    -1;24724 -1;25212 -1;24945 -1;25402 -1;27730 -1;28391 -1;27883 -1;29050 -1;28492 -1;28613 \
    -1;29153 -1;29297 -1;31421 -1;31487 -1;31785 -1;31863 -1;32225 -1;32291 -1;32725 -1;32803 \
    -1;33178 -1;33256 -1;33849 -1;33904 -1;33392 -1;33470 -1;33951 -1;34002 -1;34079 -1;34170 \
    -1;34261 -1;34366 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06481 R004.1546;24724 R005.1609;25212 R004.1563;24945 R004.1587;25402 R005.1612;27730 R005.161\
    9;28391 R004.1565;27883 R004.1588;29050 R005.1613;28492 R005.1605;28613 R004.1567;29153 R004.1\
    589;29297 R004.1568;31421 R005.1600;31487 R004.1569;31785 R004.1590;31863 R004.1570;32225 R005\
    .1608;32291 R004.1571;32725 R004.1591;32803 R004.1572;33178 R005.1601;33256 R004.1573;33849 R0\
    04.1592;33904 R004.1574;33392 R005.1606;33470 R004.1575;33951 R004.1593;34002 R004.1576;34079 \
    R005.1602;34170 R004.1577;34261 R004.1594;34366 R004.1578"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02968 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-698855) 33554432, degreeTerms% "02968 1;02972 -\
    1;06493 -1;07966 -1;10246 -1;10842 -1;10501 -1;11325 -1;13693 -1;14188 -1;12702 -1;13297 -1;13\
    698 -1;14219 -1;14750 -1;14986 -1;15223 -1;15385 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02972 P000.0048;06493 P000.0065;07966 P000.0050;10246 P000.0093;10842 P000.0052;10501 P000.006\
    7;11325 P000.0054;13693 P000.0088;14188 P000.0056;12702 P000.0089;13297 P000.0058;13698 P000.0\
    094;14219 P000.0060;14750 P000.0071;14986 P000.0062;15223 P000.0072;15385 P000.0064"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02968 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (292799) 67108864, degreeTerms% "02968 1;0297\
    7 -1;05764 -1;07966 -1;07998 -1;10842 -1;10102 -1;11325 -1;13258 -1;14188 -1;10167 -1;1329\
    7 -1;11404 -1;14219 -1;14631 -1;14986 -1;15028 -1;15385 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02977 P000.0048;05764 P000.0049;07966 P000.0050;07998 P000.0051;10842 P000.0052;10102 P000.009\
    1;11325 P000.0054;13258 P000.0055;14188 P000.0056;10167 P000.0083;13297 P000.0058;11404 P000.0\
    059;14219 P000.0060;14631 P000.0084;14986 P000.0062;15028 P000.0082;15385 P000.0064"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02968 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1833407) 33554432, degreeTerms% "02968 1;02971 \
    -1;06498 -1;10246 -1;07998 -1;10842 -1;12687 -1;13693 -1;13258 -1;14188 -1;10512 -1;13698 -1;1\
    1404 -1;14219 -1;14834 -1;15223 -1;15028 -1;15385 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02971 P000.0048;06498 P000.0073;07998 P000.0051;10246 P000.0093;10842 P000.0052;12687 P000.009\
    5;13258 P000.0055;13693 P000.0088;14188 P000.0056;10512 P000.0075;11404 P000.0059;13698 P000.0\
    094;14219 P000.0060;14834 P000.0096;15028 P000.0082;15223 P000.0072;15385 P000.0064"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02968 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (152459) 67108864, degreeTerms% "02968 1;0297\
    0 -1;08702 -1;10501 -1;10102 -1;11325 -1;12687 -1;13693 -1;13258 -1;14188 -1;13515 -1;1475\
    0 -1;14631 -1;14986 -1;14834 -1;15223 -1;15028 -1;15385 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02970 P000.0048;08702 P000.0077;10102 P000.0091;10501 P000.0067;11325 P000.0054;12687 P000.009\
    5;13258 P000.0055;13693 P000.0088;14188 P000.0056;13515 P000.0078;14631 P000.0084;14750 P000.0\
    071;14986 P000.0062;14834 P000.0096;15028 P000.0082;15223 P000.0072;15385 P000.0064"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02968 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-607729) 67108864, degreeTerms% "02968 1;02969 -\
    1;08876 -1;12702 -1;10167 -1;13297 -1;10512 -1;13698 -1;11404 -1;14219 -1;13515 -1;14750 -1;14\
    631 -1;14986 -1;14834 -1;15223 -1;15028 -1;15385 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02969 P000.0048;08876 P000.0079;10167 P000.0083;12702 P000.0089;13297 P000.0058;10512 P000.007\
    5;11404 P000.0059;13698 P000.0094;14219 P000.0060;13515 P000.0078;14631 P000.0084;14750 P000.0\
    071;14986 P000.0062;14834 P000.0096;15028 P000.0082;15223 P000.0072;15385 P000.0064"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06487 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-767131) 33554432, degreeTerms% "06487 1;06493 -\
    1;16591 -1;17364 -1;18686 -1;19677 -1;18750 -1;19772 -1;23026 -1;23385 -1;22296 -1;24378 -1;25\
    929 -1;26924 -1;26348 -1;27145 -1;30601 -1;31113 -1;25213 -1;25412 -1;28392 -1;29061 -1;28612 \
    -1;29296 -1;31488 -1;31864 -1;32292 -1;32804 -1;33257 -1;33905 -1;33469 -1;34001 -1;34171 -1;3\
    4367 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06493 R004.1546;16591 R004.1547;17364 R004.1548;18686 R005.1614;19677 R004.1550;18750 R004.155\
    1;19772 R004.1552;23026 R004.1553;23385 R004.1554;22296 R004.1555;24378 R004.1556;25929 R005.1\
    615;26924 R004.1558;26348 R004.1559;27145 R004.1560;30601 R004.1561;31113 R004.1562;25213 R004\
    .1563;25412 R004.1564;28392 R004.1565;29061 R004.1566;28612 R004.1567;29296 R004.1568;31488 R0\
    04.1569;31864 R004.1570;32292 R004.1571;32804 R004.1572;33257 R004.1573;33905 R004.1574;33469 \
    R004.1575;34001 R004.1576;34171 R004.1577;34367 R004.1578"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06487 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-3417603) 67108864, degreeTerms% "06487 1;06\
    492 -1;16989 -1;17364 -1;19478 -1;19677 -1;19563 -1;19772 -1;23293 -1;23385 -1;24249 -1;24\
    378 -1;26669 -1;26924 -1;27025 -1;27145 -1;31034 -1;31113 -1;24960 -1;25412 -1;27900 -1;29\
    061 -1;29152 -1;29296 -1;31786 -1;31864 -1;32726 -1;32804 -1;33850 -1;33905 -1;33950 -1;34\
    001 -1;34262 -1;34367 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06492 R004.1546;16989 R004.1579;17364 R004.1548;19478 R004.1580;19677 R004.1550;19563 R004.158\
    1;19772 R004.1552;23293 R004.1582;23385 R004.1554;24249 R004.1583;24378 R004.1556;26669 R004.1\
    584;26924 R004.1558;27025 R005.1610;27145 R004.1560;31034 R004.1586;31113 R004.1562;24960 R004\
    .1587;25412 R004.1564;27900 R004.1588;29061 R004.1566;29152 R004.1589;29296 R004.1568;31786 R0\
    04.1590;31864 R004.1570;32726 R004.1591;32804 R004.1572;33850 R004.1592;33905 R004.1574;33950 \
    R004.1593;34001 R004.1576;34262 R004.1594;34367 R004.1578"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06487 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-879421) 67108864, degreeTerms% "06487 1;06491 -\
    1;18410 -1;18686 -1;19478 -1;19677 -1;22768 -1;23026 -1;23293 -1;23385 -1;25791 -1;25929 -1;26\
    669 -1;26924 -1;30534 -1;30601 -1;31034 -1;31113 -1;27738 -1;28392 -1;27900 -1;29061 -1;31422 \
    -1;31488 -1;31786 -1;31864 -1;33179 -1;33257 -1;33850 -1;33905 -1;34080 -1;34171 -1;34262 -1;3\
    4367 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06491 R004.1546;18410 R004.1595;18686 R005.1614;19478 R004.1580;19677 R004.1550;22768 R004.159\
    6;23026 R004.1553;23293 R004.1582;23385 R004.1554;25791 R004.1597;25929 R005.1615;26669 R004.1\
    584;26924 R004.1558;30534 R004.1598;30601 R004.1561;31034 R004.1586;31113 R004.1562;27738 R004\
    .1599;28392 R004.1565;27900 R004.1588;29061 R004.1566;31422 R005.1600;31488 R004.1569;31786 R0\
    04.1590;31864 R004.1570;33179 R005.1601;33257 R004.1573;33850 R004.1592;33905 R004.1574;34080 \
    R005.1602;34171 R004.1577;34262 R004.1594;34367 R004.1578"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06487 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-290623) 67108864, degreeTerms% "06487 1;06\
    490 -1;18524 -1;18750 -1;19563 -1;19772 -1;22768 -1;23026 -1;23293 -1;23385 -1;26182 -1;26\
    348 -1;27025 -1;27145 -1;30534 -1;30601 -1;31034 -1;31113 -1;28491 -1;28612 -1;29152 -1;29\
    296 -1;31422 -1;31488 -1;31786 -1;31864 -1;33391 -1;33469 -1;33950 -1;34001 -1;34080 -1;34\
    171 -1;34262 -1;34367 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06490 R004.1546;18524 R005.1603;18750 R004.1551;19563 R004.1581;19772 R004.1552;22768 R004.159\
    6;23026 R004.1553;23293 R004.1582;23385 R004.1554;26182 R005.1604;26348 R004.1559;27025 R005.1\
    610;27145 R004.1560;30534 R004.1598;30601 R004.1561;31034 R004.1586;31113 R004.1562;28491 R005\
    .1605;28612 R004.1567;29152 R004.1589;29296 R004.1568;31422 R005.1600;31488 R004.1569;31786 R0\
    04.1590;31864 R004.1570;33391 R005.1606;33469 R004.1575;33950 R004.1593;34001 R004.1576;34080 \
    R005.1602;34171 R004.1577;34262 R004.1594;34367 R004.1578"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06487 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (246577) 67108864, degreeTerms% "06487 1;06489 -\
    1;21880 -1;22296 -1;24249 -1;24378 -1;25791 -1;25929 -1;26669 -1;26924 -1;26182 -1;26348 -1;27\
    025 -1;27145 -1;30534 -1;30601 -1;31034 -1;31113 -1;32226 -1;32292 -1;32726 -1;32804 -1;33179 \
    -1;33257 -1;33850 -1;33905 -1;33391 -1;33469 -1;33950 -1;34001 -1;34080 -1;34171 -1;34262 -1;3\
    4367 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06489 R004.1546;21880 R005.1607;22296 R004.1555;24249 R004.1583;24378 R004.1556;25791 R004.159\
    7;25929 R005.1615;26669 R004.1584;26924 R004.1558;26182 R005.1604;26348 R004.1559;27025 R005.1\
    610;27145 R004.1560;30534 R004.1598;30601 R004.1561;31034 R004.1586;31113 R004.1562;32226 R005\
    .1608;32292 R004.1571;32726 R004.1591;32804 R004.1572;33179 R005.1601;33257 R004.1573;33850 R0\
    04.1592;33905 R004.1574;33391 R005.1606;33469 R004.1575;33950 R004.1593;34001 R004.1576;34080 \
    R005.1602;34171 R004.1577;34262 R004.1594;34367 R004.1578"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06487 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-367645) 16777216, degreeTerms% "06487 1;06\
    488 -1;24731 -1;25213 -1;24960 -1;25412 -1;27738 -1;28392 -1;27900 -1;29061 -1;28491 -1;28\
    612 -1;29152 -1;29296 -1;31422 -1;31488 -1;31786 -1;31864 -1;32226 -1;32292 -1;32726 -1;32\
    804 -1;33179 -1;33257 -1;33850 -1;33905 -1;33391 -1;33469 -1;33950 -1;34001 -1;34080 -1;34\
    171 -1;34262 -1;34367 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06488 R004.1546;24731 R005.1609;25213 R004.1563;24960 R004.1587;25412 R004.1564;27738 R004.159\
    9;28392 R004.1565;27900 R004.1588;29061 R004.1566;28491 R005.1605;28612 R004.1567;29152 R004.1\
    589;29296 R004.1568;31422 R005.1600;31488 R004.1569;31786 R004.1590;31864 R004.1570;32226 R005\
    .1608;32292 R004.1571;32726 R004.1591;32804 R004.1572;33179 R005.1601;33257 R004.1573;33850 R0\
    04.1592;33905 R004.1574;33391 R005.1606;33469 R004.1575;33950 R004.1593;34001 R004.1576;34080 \
    R005.1602;34171 R004.1577;34262 R004.1594;34367 R004.1578"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02964 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1572551) 33554432, degreeTerms% "02964 1;0\
    2967 -1;06500 -1;07999 -1;10245 -1;10841 -1;10515 -1;11406 -1;13700 -1;14220 -1;12688 -1;1\
    3257 -1;13691 -1;14187 -1;14836 -1;15031 -1;15222 -1;15384 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02967 P000.0048;06500 P000.0073;07999 P000.0051;10245 P000.0093;10841 P000.0052;12688 P000.007\
    4;13257 P000.0055;13691 P000.0088;14187 P000.0056;10515 P000.0075;11406 P000.0059;13700 P000.0\
    094;14220 P000.0060;14836 P000.0076;15031 P000.0082;15222 P000.0072;15384 P000.0064"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02964 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-17053) 2097152, degreeTerms% "02964 1;0297\
    6 -1;05763 -1;07999 -1;07965 -1;10841 -1;10168 -1;11406 -1;13298 -1;14220 -1;10101 -1;1325\
    7 -1;11323 -1;14187 -1;14628 -1;15031 -1;14983 -1;15384 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02976 P000.0048;05763 P000.0049;07965 P000.0050;07999 P000.0051;10841 P000.0052;10101 P000.009\
    1;11323 P000.0054;13257 P000.0055;14187 P000.0056;10168 P000.0083;13298 P000.0058;11406 P000.0\
    059;14220 P000.0060;14628 P000.0084;14983 P000.0062;15031 P000.0082;15384 P000.0064"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02964 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-2195345) 33554432, degreeTerms% "02964 1;0\
    2971 -1;06491 -1;10245 -1;07965 -1;10841 -1;12699 -1;13700 -1;13298 -1;14220 -1;10498 -1;1\
    3691 -1;11323 -1;14187 -1;14747 -1;15222 -1;14983 -1;15384 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02971 P000.0048;06491 P000.0065;07965 P000.0050;10245 P000.0093;10841 P000.0052;10498 P000.006\
    7;11323 P000.0054;13691 P000.0088;14187 P000.0056;12699 P000.0089;13298 P000.0058;13700 P000.0\
    094;14220 P000.0060;14747 P000.0071;14983 P000.0062;15222 P000.0072;15384 P000.0064"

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

end EN.Certificate.ReplayDegreeRows.Rows07440
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07456


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02964 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-2552899) 67108864, degreeTerms% "02964 1;02965 \
    -1;08877 -1;10515 -1;10168 -1;11406 -1;12699 -1;13700 -1;13298 -1;14220 -1;13514 -1;14836 -1;1\
    4628 -1;15031 -1;14747 -1;15222 -1;14983 -1;15384 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02965 P000.0048;08877 P000.0079;10168 P000.0083;12699 P000.0089;13298 P000.0058;10515 P000.007\
    5;11406 P000.0059;13700 P000.0094;14220 P000.0060;13514 P000.0078;14628 P000.0084;14747 P000.0\
    071;14983 P000.0062;14836 P000.0076;15031 P000.0082;15222 P000.0072;15384 P000.0064"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02964 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-716197) 67108864, degreeTerms% "02964 1;02966 -\
    1;08701 -1;12688 -1;10101 -1;13257 -1;10498 -1;13691 -1;11323 -1;14187 -1;13514 -1;14836 -1;14\
    628 -1;15031 -1;14747 -1;15222 -1;14983 -1;15384 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02966 P000.0048;08701 P000.0077;10101 P000.0091;10498 P000.0067;11323 P000.0054;12688 P000.007\
    4;13257 P000.0055;13691 P000.0088;14187 P000.0056;13514 P000.0078;14628 P000.0084;14747 P000.0\
    071;14983 P000.0062;14836 P000.0076;15031 P000.0082;15222 P000.0072;15384 P000.0064"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06494 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-769165) 33554432, degreeTerms% "06494 1;06500 -\
    1;16592 -1;17365 -1;18687 -1;19678 -1;18752 -1;19775 -1;23027 -1;23386 -1;22293 -1;24377 -1;25\
    928 -1;26923 -1;26349 -1;27147 -1;30602 -1;31114 -1;25214 -1;25413 -1;28393 -1;29062 -1;28614 \
    -1;29298 -1;31489 -1;31865 -1;32293 -1;32805 -1;33258 -1;33906 -1;33471 -1;34003 -1;34172 -1;3\
    4368 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06500 R004.1546;16592 R004.1547;17365 R004.1548;18687 R005.1614;19678 R004.1550;18752 R004.155\
    1;19775 R004.1552;23027 R004.1553;23386 R004.1554;22293 R004.1555;24377 R004.1556;25928 R005.1\
    615;26923 R004.1558;26349 R004.1559;27147 R004.1560;30602 R004.1561;31114 R004.1562;25214 R004\
    .1563;25413 R004.1564;28393 R004.1565;29062 R004.1566;28614 R004.1567;29298 R004.1568;31489 R0\
    04.1569;31865 R004.1570;32293 R004.1571;32805 R004.1572;33258 R004.1573;33906 R004.1574;33471 \
    R004.1575;34003 R004.1576;34172 R004.1577;34368 R004.1578"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06494 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-2331065) 67108864, degreeTerms% "06494 1;06\
    499 -1;16995 -1;17365 -1;19479 -1;19678 -1;19566 -1;19775 -1;23294 -1;23386 -1;24247 -1;24\
    377 -1;26668 -1;26923 -1;27027 -1;27147 -1;31035 -1;31114 -1;24966 -1;25413 -1;27907 -1;29\
    062 -1;29154 -1;29298 -1;31787 -1;31865 -1;32727 -1;32805 -1;33851 -1;33906 -1;33952 -1;34\
    003 -1;34263 -1;34368 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06499 R004.1546;16995 R004.1579;17365 R004.1548;19479 R004.1580;19678 R004.1550;19566 R004.158\
    1;19775 R004.1552;23294 R004.1582;23386 R004.1554;24247 R004.1583;24377 R004.1556;26668 R004.1\
    584;26923 R004.1558;27027 R005.1610;27147 R004.1560;31035 R004.1586;31114 R004.1562;24966 R004\
    .1587;25413 R004.1564;27907 R004.1588;29062 R004.1566;29154 R004.1589;29298 R004.1568;31787 R0\
    04.1590;31865 R004.1570;32727 R004.1591;32805 R004.1572;33851 R004.1592;33906 R004.1574;33952 \
    R004.1593;34003 R004.1576;34263 R004.1594;34368 R004.1578"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06494 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-359787) 16777216, degreeTerms% "06494 1;06498 -\
    1;18410 -1;18687 -1;19479 -1;19678 -1;22769 -1;23027 -1;23294 -1;23386 -1;25790 -1;25928 -1;26\
    668 -1;26923 -1;30535 -1;30602 -1;31035 -1;31114 -1;27738 -1;28393 -1;27907 -1;29062 -1;31423 \
    -1;31489 -1;31787 -1;31865 -1;33180 -1;33258 -1;33851 -1;33906 -1;34081 -1;34172 -1;34263 -1;3\
    4368 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06498 R004.1546;18410 R005.1618;18687 R005.1614;19479 R004.1580;19678 R004.1550;22769 R004.159\
    6;23027 R004.1553;23294 R004.1582;23386 R004.1554;25790 R004.1597;25928 R005.1615;26668 R004.1\
    584;26923 R004.1558;30535 R004.1598;30602 R004.1561;31035 R004.1586;31114 R004.1562;27738 R005\
    .1619;28393 R004.1565;27907 R004.1588;29062 R004.1566;31423 R005.1600;31489 R004.1569;31787 R0\
    04.1590;31865 R004.1570;33180 R005.1601;33258 R004.1573;33851 R004.1592;33906 R004.1574;34081 \
    R005.1602;34172 R004.1577;34263 R004.1594;34368 R004.1578"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06494 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-297039) 33554432, degreeTerms% "06494 1;06497 -\
    1;18528 -1;18752 -1;19566 -1;19775 -1;22769 -1;23027 -1;23294 -1;23386 -1;26185 -1;26349 -1;27\
    027 -1;27147 -1;30535 -1;30602 -1;31035 -1;31114 -1;28493 -1;28614 -1;29154 -1;29298 -1;31423 \
    -1;31489 -1;31787 -1;31865 -1;33393 -1;33471 -1;33952 -1;34003 -1;34081 -1;34172 -1;34263 -1;3\
    4368 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06497 R004.1546;18528 R005.1603;18752 R004.1551;19566 R004.1581;19775 R004.1552;22769 R004.159\
    6;23027 R004.1553;23294 R004.1582;23386 R004.1554;26185 R005.1604;26349 R004.1559;27027 R005.1\
    610;27147 R004.1560;30535 R004.1598;30602 R004.1561;31035 R004.1586;31114 R004.1562;28493 R005\
    .1605;28614 R004.1567;29154 R004.1589;29298 R004.1568;31423 R005.1600;31489 R004.1569;31787 R0\
    04.1590;31865 R004.1570;33393 R005.1606;33471 R004.1575;33952 R004.1593;34003 R004.1576;34081 \
    R005.1602;34172 R004.1577;34263 R004.1594;34368 R004.1578"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06494 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (216193) 67108864, degreeTerms% "06494 1;0649\
    6 -1;21877 -1;22293 -1;24247 -1;24377 -1;25790 -1;25928 -1;26668 -1;26923 -1;26185 -1;2634\
    9 -1;27027 -1;27147 -1;30535 -1;30602 -1;31035 -1;31114 -1;32227 -1;32293 -1;32727 -1;3280\
    5 -1;33180 -1;33258 -1;33851 -1;33906 -1;33393 -1;33471 -1;33952 -1;34003 -1;34081 -1;3417\
    2 -1;34263 -1;34368 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06496 R004.1546;21877 R005.1607;22293 R004.1555;24247 R004.1583;24377 R004.1556;25790 R004.159\
    7;25928 R005.1615;26668 R004.1584;26923 R004.1558;26185 R005.1604;26349 R004.1559;27027 R005.1\
    610;27147 R004.1560;30535 R004.1598;30602 R004.1561;31035 R004.1586;31114 R004.1562;32227 R005\
    .1608;32293 R004.1571;32727 R004.1591;32805 R004.1572;33180 R005.1601;33258 R004.1573;33851 R0\
    04.1592;33906 R004.1574;33393 R005.1606;33471 R004.1575;33952 R004.1593;34003 R004.1576;34081 \
    R005.1602;34172 R004.1577;34263 R004.1594;34368 R004.1578"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06494 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1919537) 33554432, degreeTerms% "06494 1;06\
    495 -1;24737 -1;25214 -1;24966 -1;25413 -1;27738 -1;28393 -1;27907 -1;29062 -1;28493 -1;28\
    614 -1;29154 -1;29298 -1;31423 -1;31489 -1;31787 -1;31865 -1;32227 -1;32293 -1;32727 -1;32\
    805 -1;33180 -1;33258 -1;33851 -1;33906 -1;33393 -1;33471 -1;33952 -1;34003 -1;34081 -1;34\
    172 -1;34263 -1;34368 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06495 R004.1546;24737 R005.1609;25214 R004.1563;24966 R004.1587;25413 R004.1564;27738 R005.161\
    9;28393 R004.1565;27907 R004.1588;29062 R004.1566;28493 R005.1605;28614 R004.1567;29154 R004.1\
    589;29298 R004.1568;31423 R005.1600;31489 R004.1569;31787 R004.1590;31865 R004.1570;32227 R005\
    .1608;32293 R004.1571;32727 R004.1591;32805 R004.1572;33180 R005.1601;33258 R004.1573;33851 R0\
    04.1592;33906 R004.1574;33393 R005.1606;33471 R004.1575;33952 R004.1593;34003 R004.1576;34081 \
    R005.1602;34172 R004.1577;34263 R004.1594;34368 R004.1578"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03040 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-60133) 16777216, degreeTerms% "03040 1;0304\
    3 -1;06507 -1;08039 -1;10231 -1;10888 -1;10522 -1;11446 -1;13707 -1;14273 -1;12709 -1;1332\
    8 -1;13679 -1;14258 -1;14850 -1;15100 -1;15247 -1;15409 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03043 P000.0048;06507 P000.0073;08039 P000.0051;10231 P000.0093;10888 P000.0052;12709 P000.009\
    5;13328 P000.0055;13679 P000.0088;14258 P000.0056;10522 P000.0075;11446 P000.0059;13707 P000.0\
    094;14273 P000.0060;14850 P000.0096;15100 P000.0082;15247 P000.0072;15409 P000.0064"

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
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03040 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-78087) 67108864, degreeTerms% "03040 1;0305\
    2 -1;05806 -1;08039 -1;08032 -1;10888 -1;10195 -1;11446 -1;13336 -1;14273 -1;10188 -1;1332\
    8 -1;11437 -1;14258 -1;14640 -1;15100 -1;15078 -1;15409 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03052 P000.0048;05806 P000.0049;08032 P000.0050;08039 P000.0051;10888 P000.0052;10188 P000.005\
    3;11437 P000.0054;13328 P000.0055;14258 P000.0056;10195 P000.0083;13336 P000.0058;11446 P000.0\
    059;14273 P000.0060;14640 P000.0061;15078 P000.0062;15100 P000.0082;15409 P000.0064"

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
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03040 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-59771) 8388608, degreeTerms% "03040 1;0304\
    7 -1;06470 -1;10231 -1;08032 -1;10888 -1;12603 -1;13707 -1;13336 -1;14273 -1;10491 -1;1367\
    9 -1;11437 -1;14258 -1;14788 -1;15247 -1;15078 -1;15409 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03047 P000.0048;06470 P000.0065;08032 P000.0050;10231 P000.0093;10888 P000.0052;10491 P000.006\
    7;11437 P000.0054;13679 P000.0088;14258 P000.0056;12603 P000.0089;13336 P000.0058;13707 P000.0\
    094;14273 P000.0060;14788 P000.0090;15078 P000.0062;15247 P000.0072;15409 P000.0064"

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
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03040 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-271427) 33554432, degreeTerms% "03040 1;03041 \
    -1;08751 -1;10522 -1;10195 -1;11446 -1;12603 -1;13707 -1;13336 -1;14273 -1;13562 -1;14850 -1;1\
    4640 -1;15100 -1;14788 -1;15247 -1;15078 -1;15409 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03041 P000.0048;08751 P000.0079;10195 P000.0083;12603 P000.0089;13336 P000.0058;10522 P000.007\
    5;11446 P000.0059;13707 P000.0094;14273 P000.0060;13562 P000.0086;14640 P000.0061;14788 P000.0\
    090;15078 P000.0062;14850 P000.0096;15100 P000.0082;15247 P000.0072;15409 P000.0064"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03040 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-677277) 67108864, degreeTerms% "03040 1;03042 \
    -1;08897 -1;12709 -1;10188 -1;13328 -1;10491 -1;13679 -1;11437 -1;14258 -1;13562 -1;14850 -1;1\
    4640 -1;15100 -1;14788 -1;15247 -1;15078 -1;15409 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03042 P000.0048;08897 P000.0077;10188 P000.0053;10491 P000.0067;11437 P000.0054;12709 P000.009\
    5;13328 P000.0055;13679 P000.0088;14258 P000.0056;13562 P000.0086;14640 P000.0061;14788 P000.0\
    090;15078 P000.0062;14850 P000.0096;15100 P000.0082;15247 P000.0072;15409 P000.0064"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06501 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-326339) 67108864, degreeTerms% "06501 1;06\
    507 -1;16593 -1;17366 -1;18684 -1;19680 -1;18753 -1;19776 -1;23028 -1;23388 -1;22297 -1;24\
    379 -1;25927 -1;26926 -1;26352 -1;27150 -1;30603 -1;31115 -1;25216 -1;25415 -1;28396 -1;29\
    065 -1;28617 -1;29301 -1;31490 -1;31866 -1;32294 -1;32806 -1;33259 -1;33907 -1;33472 -1;34\
    004 -1;34173 -1;34369 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06507 R004.1546;16593 R004.1547;17366 R004.1548;18684 R005.1614;19680 R004.1550;18753 R004.155\
    1;19776 R004.1552;23028 R004.1553;23388 R004.1554;22297 R004.1555;24379 R004.1556;25927 R005.1\
    615;26926 R004.1558;26352 R004.1559;27150 R004.1560;30603 R004.1561;31115 R004.1562;25216 R004\
    .1563;25415 R004.1564;28396 R004.1565;29065 R004.1566;28617 R004.1567;29301 R004.1568;31490 R0\
    04.1569;31866 R004.1570;32294 R004.1571;32806 R004.1572;33259 R004.1573;33907 R004.1574;33472 \
    R004.1575;34004 R004.1576;34173 R004.1577;34369 R004.1578"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06501 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1017367) 67108864, degreeTerms% "06501 1;0\
    6506 -1;17007 -1;17366 -1;19480 -1;19680 -1;19567 -1;19776 -1;23295 -1;23388 -1;24250 -1;2\
    4379 -1;26671 -1;26926 -1;27030 -1;27150 -1;31039 -1;31115 -1;24974 -1;25415 -1;27917 -1;2\
    9065 -1;29157 -1;29301 -1;31791 -1;31866 -1;32728 -1;32806 -1;33852 -1;33907 -1;33953 -1;3\
    4004 -1;34264 -1;34369 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06506 R004.1546;17007 R004.1579;17366 R004.1548;19480 R004.1580;19680 R004.1550;19567 R004.158\
    1;19776 R004.1552;23295 R004.1582;23388 R004.1554;24250 R004.1583;24379 R004.1556;26671 R004.1\
    584;26926 R004.1558;27030 R005.1610;27150 R004.1560;31039 R004.1586;31115 R004.1562;24974 R004\
    .1587;25415 R004.1564;27917 R004.1588;29065 R004.1566;29157 R004.1589;29301 R004.1568;31791 R0\
    04.1590;31866 R004.1570;32728 R004.1591;32806 R004.1572;33852 R004.1592;33907 R004.1574;33953 \
    R004.1593;34004 R004.1576;34264 R004.1594;34369 R004.1578"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06501 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (4051) 67108864, degreeTerms% "06501 1;0650\
    5 -1;18408 -1;18684 -1;19480 -1;19680 -1;22770 -1;23028 -1;23295 -1;23388 -1;25789 -1;2592\
    7 -1;26671 -1;26926 -1;30539 -1;30603 -1;31039 -1;31115 -1;27746 -1;28396 -1;27917 -1;2906\
    5 -1;31427 -1;31490 -1;31791 -1;31866 -1;33181 -1;33259 -1;33852 -1;33907 -1;34082 -1;3417\
    3 -1;34264 -1;34369 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06505 R004.1546;18408 R005.1618;18684 R005.1614;19480 R004.1580;19680 R004.1550;22770 R004.159\
    6;23028 R004.1553;23295 R004.1582;23388 R004.1554;25789 R004.1597;25927 R005.1615;26671 R004.1\
    584;26926 R004.1558;30539 R004.1598;30603 R004.1561;31039 R004.1586;31115 R004.1562;27746 R005\
    .1619;28396 R004.1565;27917 R004.1588;29065 R004.1566;31427 R005.1600;31490 R004.1569;31791 R0\
    04.1590;31866 R004.1570;33181 R005.1601;33259 R004.1573;33852 R004.1592;33907 R004.1574;34082 \
    R005.1602;34173 R004.1577;34264 R004.1594;34369 R004.1578"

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

end EN.Certificate.ReplayDegreeRows.Rows07456
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07472


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06501 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-578511) 67108864, degreeTerms% "06501 1;06504 -\
    1;18525 -1;18753 -1;19567 -1;19776 -1;22770 -1;23028 -1;23295 -1;23388 -1;26184 -1;26352 -1;27\
    030 -1;27150 -1;30539 -1;30603 -1;31039 -1;31115 -1;28496 -1;28617 -1;29157 -1;29301 -1;31427 \
    -1;31490 -1;31791 -1;31866 -1;33394 -1;33472 -1;33953 -1;34004 -1;34082 -1;34173 -1;34264 -1;3\
    4369 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06504 R004.1546;18525 R005.1603;18753 R004.1551;19567 R004.1581;19776 R004.1552;22770 R004.159\
    6;23028 R004.1553;23295 R004.1582;23388 R004.1554;26184 R005.1604;26352 R004.1559;27030 R005.1\
    610;27150 R004.1560;30539 R004.1598;30603 R004.1561;31039 R004.1586;31115 R004.1562;28496 R005\
    .1605;28617 R004.1567;29157 R004.1589;29301 R004.1568;31427 R005.1600;31490 R004.1569;31791 R0\
    04.1590;31866 R004.1570;33394 R005.1606;33472 R004.1575;33953 R004.1593;34004 R004.1576;34082 \
    R005.1602;34173 R004.1577;34264 R004.1594;34369 R004.1578"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06501 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (432757) 33554432, degreeTerms% "06501 1;0650\
    3 -1;21881 -1;22297 -1;24250 -1;24379 -1;25789 -1;25927 -1;26671 -1;26926 -1;26184 -1;2635\
    2 -1;27030 -1;27150 -1;30539 -1;30603 -1;31039 -1;31115 -1;32228 -1;32294 -1;32728 -1;3280\
    6 -1;33181 -1;33259 -1;33852 -1;33907 -1;33394 -1;33472 -1;33953 -1;34004 -1;34082 -1;3417\
    3 -1;34264 -1;34369 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06503 R004.1546;21881 R005.1607;22297 R004.1555;24250 R004.1583;24379 R004.1556;25789 R004.159\
    7;25927 R005.1615;26671 R004.1584;26926 R004.1558;26184 R005.1604;26352 R004.1559;27030 R005.1\
    610;27150 R004.1560;30539 R004.1598;30603 R004.1561;31039 R004.1586;31115 R004.1562;32228 R005\
    .1608;32294 R004.1571;32728 R004.1591;32806 R004.1572;33181 R005.1601;33259 R004.1573;33852 R0\
    04.1592;33907 R004.1574;33394 R005.1606;33472 R004.1575;33953 R004.1593;34004 R004.1576;34082 \
    R005.1602;34173 R004.1577;34264 R004.1594;34369 R004.1578"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06501 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1261047) 67108864, degreeTerms% "06501 1;06\
    502 -1;24749 -1;25216 -1;24974 -1;25415 -1;27746 -1;28396 -1;27917 -1;29065 -1;28496 -1;28\
    617 -1;29157 -1;29301 -1;31427 -1;31490 -1;31791 -1;31866 -1;32228 -1;32294 -1;32728 -1;32\
    806 -1;33181 -1;33259 -1;33852 -1;33907 -1;33394 -1;33472 -1;33953 -1;34004 -1;34082 -1;34\
    173 -1;34264 -1;34369 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06502 R004.1546;24749 R005.1609;25216 R004.1563;24974 R004.1587;25415 R004.1564;27746 R005.161\
    9;28396 R004.1565;27917 R004.1588;29065 R004.1566;28496 R005.1605;28617 R004.1567;29157 R004.1\
    589;29301 R004.1568;31427 R005.1600;31490 R004.1569;31791 R004.1590;31866 R004.1570;32228 R005\
    .1608;32294 R004.1571;32728 R004.1591;32806 R004.1572;33181 R005.1601;33259 R004.1573;33852 R0\
    04.1592;33907 R004.1574;33394 R005.1606;33472 R004.1575;33953 R004.1593;34004 R004.1576;34082 \
    R005.1602;34173 R004.1577;34264 R004.1594;34369 R004.1578"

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
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03065 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (515809) 67108864, degreeTerms% "03065 1;0306\
    9 -1;06514 -1;08046 -1;10253 -1;10922 -1;10585 -1;11459 -1;13775 -1;14286 -1;12592 -1;1336\
    7 -1;13806 -1;14318 -1;14786 -1;15107 -1;15254 -1;15416 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03069 P000.0048;06514 P000.0065;08046 P000.0050;10253 P000.0093;10922 P000.0052;10585 P000.006\
    7;11459 P000.0054;13775 P000.0088;14286 P000.0056;12592 P000.0089;13367 P000.0058;13806 P000.0\
    094;14318 P000.0060;14786 P000.0090;15107 P000.0062;15254 P000.0072;15416 P000.0064"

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
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03065 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (183605) 67108864, degreeTerms% "03065 1;0307\
    4 -1;05814 -1;08046 -1;08064 -1;10922 -1;10209 -1;11459 -1;13348 -1;14286 -1;10181 -1;1336\
    7 -1;11471 -1;14318 -1;14636 -1;15107 -1;15123 -1;15416 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03074 P000.0048;05814 P000.0049;08046 P000.0050;08064 P000.0051;10922 P000.0052;10209 P000.005\
    3;11459 P000.0054;13348 P000.0055;14286 P000.0056;10181 P000.0083;13367 P000.0058;11471 P000.0\
    059;14318 P000.0060;14636 P000.0085;15107 P000.0062;15123 P000.0082;15416 P000.0064"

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
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03065 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1044761) 67108864, degreeTerms% "03065 1;03068 \
    -1;06652 -1;10253 -1;08064 -1;10922 -1;12740 -1;13775 -1;13348 -1;14286 -1;10708 -1;13806 -1;1\
    1471 -1;14318 -1;14870 -1;15254 -1;15123 -1;15416 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03068 P000.0048;06652 P000.0073;08064 P000.0051;10253 P000.0093;10922 P000.0052;12740 P000.007\
    4;13348 P000.0055;13775 P000.0088;14286 P000.0056;10708 P000.0075;11471 P000.0059;13806 P000.0\
    094;14318 P000.0060;14870 P000.0096;15123 P000.0082;15254 P000.0072;15416 P000.0064"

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
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03065 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-548271) 33554432, degreeTerms% "03065 1;03067 -\
    1;08905 -1;10585 -1;10209 -1;11459 -1;12740 -1;13775 -1;13348 -1;14286 -1;13521 -1;14786 -1;14\
    636 -1;15107 -1;14870 -1;15254 -1;15123 -1;15416 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03067 P000.0048;08905 P000.0077;10209 P000.0053;10585 P000.0067;11459 P000.0054;12740 P000.007\
    4;13348 P000.0055;13775 P000.0088;14286 P000.0056;13521 P000.0086;14636 P000.0085;14786 P000.0\
    090;15107 P000.0062;14870 P000.0096;15123 P000.0082;15254 P000.0072;15416 P000.0064"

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
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03065 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1719323) 67108864, degreeTerms% "03065 1;03066 \
    -1;08715 -1;12592 -1;10181 -1;13367 -1;10708 -1;13806 -1;11471 -1;14318 -1;13521 -1;14786 -1;1\
    4636 -1;15107 -1;14870 -1;15254 -1;15123 -1;15416 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03066 P000.0048;08715 P000.0079;10181 P000.0083;12592 P000.0089;13367 P000.0058;10708 P000.007\
    5;11471 P000.0059;13806 P000.0094;14318 P000.0060;13521 P000.0086;14636 P000.0085;14786 P000.0\
    090;15107 P000.0062;14870 P000.0096;15123 P000.0082;15254 P000.0072;15416 P000.0064"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06508 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-285405) 33554432, degreeTerms% "06508 1;06514 -\
    1;16594 -1;17367 -1;18688 -1;19690 -1;18763 -1;19778 -1;23040 -1;23390 -1;22271 -1;24381 -1;25\
    931 -1;26938 -1;26337 -1;27151 -1;30604 -1;31116 -1;25217 -1;25422 -1;28405 -1;29073 -1;28626 \
    -1;29311 -1;31491 -1;31867 -1;32295 -1;32807 -1;33260 -1;33908 -1;33473 -1;34005 -1;34174 -1;3\
    4370 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06514 R004.1546;16594 R004.1547;17367 R004.1548;18688 R005.1614;19690 R004.1550;18763 R004.155\
    1;19778 R004.1552;23040 R004.1553;23390 R004.1554;22271 R004.1555;24381 R004.1556;25931 R005.1\
    615;26938 R004.1558;26337 R004.1559;27151 R004.1560;30604 R004.1561;31116 R004.1562;25217 R004\
    .1563;25422 R004.1564;28405 R004.1565;29073 R004.1566;28626 R004.1567;29311 R004.1568;31491 R0\
    05.1616;31867 R005.1617;32295 R004.1571;32807 R004.1572;33260 R004.1573;33908 R004.1574;33473 \
    R004.1575;34005 R004.1576;34174 R004.1577;34370 R004.1578"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06508 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-154643) 16777216, degreeTerms% "06508 1;06513 -\
    1;17008 -1;17367 -1;19481 -1;19690 -1;19569 -1;19778 -1;23297 -1;23390 -1;24243 -1;24381 -1;26\
    673 -1;26938 -1;27021 -1;27151 -1;31040 -1;31116 -1;24980 -1;25422 -1;27924 -1;29073 -1;29167 \
    -1;29311 -1;31802 -1;31867 -1;32729 -1;32807 -1;33853 -1;33908 -1;33954 -1;34005 -1;34265 -1;3\
    4370 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06513 R004.1546;17008 R004.1579;17367 R004.1548;19481 R004.1580;19690 R004.1550;19569 R004.158\
    1;19778 R004.1552;23297 R004.1582;23390 R004.1554;24243 R005.1611;24381 R004.1556;26673 R004.1\
    584;26938 R004.1558;27021 R004.1585;27151 R004.1560;31040 R004.1586;31116 R004.1562;24980 R004\
    .1587;25422 R004.1564;27924 R004.1588;29073 R004.1566;29167 R004.1589;29311 R004.1568;31802 R0\
    04.1590;31867 R005.1617;32729 R004.1591;32807 R004.1572;33853 R004.1592;33908 R004.1574;33954 \
    R004.1593;34005 R004.1576;34265 R004.1594;34370 R004.1578"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06508 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-513227) 33554432, degreeTerms% "06508 1;06\
    512 -1;18419 -1;18688 -1;19481 -1;19690 -1;22773 -1;23040 -1;23297 -1;23390 -1;25802 -1;25\
    931 -1;26673 -1;26938 -1;30540 -1;30604 -1;31040 -1;31116 -1;27753 -1;28405 -1;27924 -1;29\
    073 -1;31437 -1;31491 -1;31802 -1;31867 -1;33182 -1;33260 -1;33853 -1;33908 -1;34083 -1;34\
    174 -1;34265 -1;34370 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06512 R004.1546;18419 R004.1595;18688 R005.1614;19481 R004.1580;19690 R004.1550;22773 R004.159\
    6;23040 R004.1553;23297 R004.1582;23390 R004.1554;25802 R004.1597;25931 R005.1615;26673 R004.1\
    584;26938 R004.1558;30540 R004.1598;30604 R004.1561;31040 R004.1586;31116 R004.1562;27753 R004\
    .1599;28405 R004.1565;27924 R004.1588;29073 R004.1566;31437 R005.1600;31491 R005.1616;31802 R0\
    04.1590;31867 R005.1617;33182 R005.1601;33260 R004.1573;33853 R004.1592;33908 R004.1574;34083 \
    R005.1602;34174 R004.1577;34265 R004.1594;34370 R004.1578"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06508 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1527765) 67108864, degreeTerms% "06508 1;0\
    6511 -1;18529 -1;18763 -1;19569 -1;19778 -1;22773 -1;23040 -1;23297 -1;23390 -1;26171 -1;2\
    6337 -1;27021 -1;27151 -1;30540 -1;30604 -1;31040 -1;31116 -1;28505 -1;28626 -1;29167 -1;2\
    9311 -1;31437 -1;31491 -1;31802 -1;31867 -1;33395 -1;33473 -1;33954 -1;34005 -1;34083 -1;3\
    4174 -1;34265 -1;34370 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06511 R004.1546;18529 R005.1603;18763 R004.1551;19569 R004.1581;19778 R004.1552;22773 R004.159\
    6;23040 R004.1553;23297 R004.1582;23390 R004.1554;26171 R005.1604;26337 R004.1559;27021 R004.1\
    585;27151 R004.1560;30540 R004.1598;30604 R004.1561;31040 R004.1586;31116 R004.1562;28505 R005\
    .1605;28626 R004.1567;29167 R004.1589;29311 R004.1568;31437 R005.1600;31491 R005.1616;31802 R0\
    04.1590;31867 R005.1617;33395 R005.1606;33473 R004.1575;33954 R004.1593;34005 R004.1576;34083 \
    R005.1602;34174 R004.1577;34265 R004.1594;34370 R004.1578"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06508 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1298255) 67108864, degreeTerms% "06508 1;0\
    6510 -1;21858 -1;22271 -1;24243 -1;24381 -1;25802 -1;25931 -1;26673 -1;26938 -1;26171 -1;2\
    6337 -1;27021 -1;27151 -1;30540 -1;30604 -1;31040 -1;31116 -1;32229 -1;32295 -1;32729 -1;3\
    2807 -1;33182 -1;33260 -1;33853 -1;33908 -1;33395 -1;33473 -1;33954 -1;34005 -1;34083 -1;3\
    4174 -1;34265 -1;34370 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06510 R004.1546;21858 R005.1607;22271 R004.1555;24243 R005.1611;24381 R004.1556;25802 R004.159\
    7;25931 R005.1615;26673 R004.1584;26938 R004.1558;26171 R005.1604;26337 R004.1559;27021 R004.1\
    585;27151 R004.1560;30540 R004.1598;30604 R004.1561;31040 R004.1586;31116 R004.1562;32229 R005\
    .1608;32295 R004.1571;32729 R004.1591;32807 R004.1572;33182 R005.1601;33260 R004.1573;33853 R0\
    04.1592;33908 R004.1574;33395 R005.1606;33473 R004.1575;33954 R004.1593;34005 R004.1576;34083 \
    R005.1602;34174 R004.1577;34265 R004.1594;34370 R004.1578"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06508 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-558545) 33554432, degreeTerms% "06508 1;06\
    509 -1;24750 -1;25217 -1;24980 -1;25422 -1;27753 -1;28405 -1;27924 -1;29073 -1;28505 -1;28\
    626 -1;29167 -1;29311 -1;31437 -1;31491 -1;31802 -1;31867 -1;32229 -1;32295 -1;32729 -1;32\
    807 -1;33182 -1;33260 -1;33853 -1;33908 -1;33395 -1;33473 -1;33954 -1;34005 -1;34083 -1;34\
    174 -1;34265 -1;34370 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06509 R004.1546;24750 R005.1609;25217 R004.1563;24980 R004.1587;25422 R004.1564;27753 R004.159\
    9;28405 R004.1565;27924 R004.1588;29073 R004.1566;28505 R005.1605;28626 R004.1567;29167 R004.1\
    589;29311 R004.1568;31437 R005.1600;31491 R005.1616;31802 R004.1590;31867 R005.1617;32229 R005\
    .1608;32295 R004.1571;32729 R004.1591;32807 R004.1572;33182 R005.1601;33260 R004.1573;33853 R0\
    04.1592;33908 R004.1574;33395 R005.1606;33473 R004.1575;33954 R004.1593;34005 R004.1576;34083 \
    R005.1602;34174 R004.1577;34265 R004.1594;34370 R004.1578"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06515 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1507543) 67108864, degreeTerms% "06515 1;0\
    6521 -1;16595 -1;17369 -1;18690 -1;19691 -1;18764 -1;19779 -1;23041 -1;23391 -1;22275 -1;2\
    4383 -1;25933 -1;26939 -1;26339 -1;27152 -1;30605 -1;31117 -1;25204 -1;25417 -1;28398 -1;2\
    9067 -1;28619 -1;29303 -1;31492 -1;31868 -1;32296 -1;32808 -1;33261 -1;33909 -1;33474 -1;3\
    4006 -1;34175 -1;34371 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06521 R004.1546;16595 R004.1547;17369 R004.1548;18690 R005.1614;19691 R004.1550;18764 R004.155\
    1;19779 R004.1552;23041 R004.1553;23391 R004.1554;22275 R004.1555;24383 R004.1556;25933 R005.1\
    615;26939 R004.1558;26339 R004.1559;27152 R004.1560;30605 R004.1561;31117 R004.1562;25204 R004\
    .1563;25417 R004.1564;28398 R004.1565;29067 R004.1566;28619 R004.1567;29303 R004.1568;31492 R0\
    04.1569;31868 R004.1570;32296 R004.1571;32808 R004.1572;33261 R004.1573;33909 R004.1574;33474 \
    R004.1575;34006 R004.1576;34175 R004.1577;34371 R004.1578"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06515 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1217887) 67108864, degreeTerms% "06515 1;0\
    6520 -1;17009 -1;17369 -1;19482 -1;19691 -1;19570 -1;19779 -1;23298 -1;23391 -1;24245 -1;2\
    4383 -1;26674 -1;26939 -1;27023 -1;27152 -1;31041 -1;31117 -1;24977 -1;25417 -1;27920 -1;2\
    9067 -1;29159 -1;29303 -1;31793 -1;31868 -1;32730 -1;32808 -1;33854 -1;33909 -1;33955 -1;3\
    4006 -1;34266 -1;34371 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06520 R004.1546;17009 R004.1579;17369 R004.1548;19482 R004.1580;19691 R004.1550;19570 R004.158\
    1;19779 R004.1552;23298 R004.1582;23391 R004.1554;24245 R005.1611;24383 R004.1556;26674 R004.1\
    584;26939 R004.1558;27023 R004.1585;27152 R004.1560;31041 R004.1586;31117 R004.1562;24977 R004\
    .1587;25417 R004.1564;27920 R004.1588;29067 R004.1566;29159 R004.1589;29303 R004.1568;31793 R0\
    04.1590;31868 R004.1570;32730 R004.1591;32808 R004.1572;33854 R004.1592;33909 R004.1574;33955 \
    R004.1593;34006 R004.1576;34266 R004.1594;34371 R004.1578"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07472
end
end

/- ENReplay.Batches.Degree.B0117 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows07488


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06515 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-375207) 16777216, degreeTerms% "06515 1;06519 -\
    1;18420 -1;18690 -1;19482 -1;19691 -1;22774 -1;23041 -1;23298 -1;23391 -1;25803 -1;25933 -1;26\
    674 -1;26939 -1;30541 -1;30605 -1;31041 -1;31117 -1;27749 -1;28398 -1;27920 -1;29067 -1;31429 \
    -1;31492 -1;31793 -1;31868 -1;33183 -1;33261 -1;33854 -1;33909 -1;34084 -1;34175 -1;34266 -1;3\
    4371 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06519 B07488.0;18420 B07488.1;18690 B07488.2;19482 B07488.3;19691 B07488.4;22774 B07488.5;2304\
    1 B07488.6;23298 B07488.7;23391 B07488.8;25803 B07488.9;25933 B07488.10;26674 B07488.11;26939 \
    B07488.12;30541 B07488.13;30605 B07488.14;31041 B07488.15;31117 B07488.16;27749 B07488.17;2839\
    8 B07488.18;27920 B07488.19;29067 B07488.20;31429 B07488.21;31492 B07488.22;31793 B07488.23;31\
    868 B07488.24;33183 B07488.25;33261 B07488.26;33854 B07488.27;33909 B07488.28;34084 B07488.29;\
    34175 B07488.30;34266 B07488.31;34371 B07488.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06515 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-6834999) 67108864, degreeTerms% "06515 1;06\
    518 -1;18530 -1;18764 -1;19570 -1;19779 -1;22774 -1;23041 -1;23298 -1;23391 -1;26173 -1;26\
    339 -1;27023 -1;27152 -1;30541 -1;30605 -1;31041 -1;31117 -1;28498 -1;28619 -1;29159 -1;29\
    303 -1;31429 -1;31492 -1;31793 -1;31868 -1;33396 -1;33474 -1;33955 -1;34006 -1;34084 -1;34\
    175 -1;34266 -1;34371 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06518 B07488.0;18530 B07488.33;18764 B07488.34;19570 B07488.35;19779 B07488.36;22774 B074\
      88.5;23041 B07488.6;23298 B07488.7;23391 B07488.8;26173 B07488.37;26339 B07488.38;27023 \
      B07488.39;27152 B07488.40;30541 B07488.13;30605 B07488.14;31041 B07488.15;31117 B07488.1\
      6;28498 B07488.41;28619 B07488.42;29159 B07488.43;29303 B07488.44;31429 B07488.21;31492 \
      B07488.22;31793 B07488.23;31868 B07488.24;33396 B07488.45;33474 B07488.46;33955 B07488.4\
      7;34006 B07488.48;34084 B07488.29;34175 B07488.30;34266 B07488.31;34371 B07488.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06515 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1534639) 67108864, degreeTerms% "06515 1;06\
    517 -1;21861 -1;22275 -1;24245 -1;24383 -1;25803 -1;25933 -1;26674 -1;26939 -1;26173 -1;26\
    339 -1;27023 -1;27152 -1;30541 -1;30605 -1;31041 -1;31117 -1;32230 -1;32296 -1;32730 -1;32\
    808 -1;33183 -1;33261 -1;33854 -1;33909 -1;33396 -1;33474 -1;33955 -1;34006 -1;34084 -1;34\
    175 -1;34266 -1;34371 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06517 B07488.0;21861 B07488.49;22275 B07488.50;24245 B07488.51;24383 B07488.52;25803 B07488.9;\
    25933 B07488.10;26674 B07488.11;26939 B07488.12;26173 B07488.37;26339 B07488.38;27023 B07488.3\
    9;27152 B07488.40;30541 B07488.13;30605 B07488.14;31041 B07488.15;31117 B07488.16;32230 B07488\
    .53;32296 B07488.54;32730 B07488.55;32808 B07488.56;33183 B07488.25;33261 B07488.26;33854 B074\
    88.27;33909 B07488.28;33396 B07488.45;33474 B07488.46;33955 B07488.47;34006 B07488.48;34084 B0\
    7488.29;34175 B07488.30;34266 B07488.31;34371 B07488.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06515 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1807333) 67108864, degreeTerms% "06515 1;06\
    516 -1;24743 -1;25204 -1;24977 -1;25417 -1;27749 -1;28398 -1;27920 -1;29067 -1;28498 -1;28\
    619 -1;29159 -1;29303 -1;31429 -1;31492 -1;31793 -1;31868 -1;32230 -1;32296 -1;32730 -1;32\
    808 -1;33183 -1;33261 -1;33854 -1;33909 -1;33396 -1;33474 -1;33955 -1;34006 -1;34084 -1;34\
    175 -1;34266 -1;34371 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06516 B07488.0;24743 B07488.57;25204 B07488.58;24977 B07488.59;25417 B07488.60;27749 B074\
      88.17;28398 B07488.18;27920 B07488.19;29067 B07488.20;28498 B07488.41;28619 B07488.42;29\
      159 B07488.43;29303 B07488.44;31429 B07488.21;31492 B07488.22;31793 B07488.23;31868 B074\
      88.24;32230 B07488.53;32296 B07488.54;32730 B07488.55;32808 B07488.56;33183 B07488.25;33\
      261 B07488.26;33854 B07488.27;33909 B07488.28;33396 B07488.45;33474 B07488.46;33955 B074\
      88.47;34006 B07488.48;34084 B07488.29;34175 B07488.30;34266 B07488.31;34371 B07488.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02909 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-162747) 16777216, degreeTerms% "02909 1;02912 -\
    1;06528 -1;07941 -1;10244 -1;10791 -1;10599 -1;11379 -1;13699 -1;14148 -1;12631 -1;13180 -1;13\
    653 -1;14099 -1;14804 -1;15006 -1;15193 -1;15355 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02912 B07488.61;06528 B07488.62;07941 B07488.63;10244 B07488.64;10791 B07488.65;12631 B07488.6\
    6;13180 B07488.67;13653 B07488.68;14099 B07488.69;10599 B07488.70;11379 B07488.71;13699 B07488\
    .72;14148 B07488.73;14804 B07488.74;15006 B07488.75;15193 B07488.76;15355 B07488.77"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02909 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (613641) 67108864, degreeTerms% "02909 1;0292\
    1 -1;05737 -1;07941 -1;07908 -1;10791 -1;10136 -1;11379 -1;13218 -1;14148 -1;10101 -1;1318\
    0 -1;11297 -1;14099 -1;14628 -1;15006 -1;14950 -1;15355 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02921 B07488.61;05737 B07488.78;07908 B07488.79;07941 B07488.63;10791 B07488.65;10101 B07488.8\
    0;11297 B07488.81;13180 B07488.67;14099 B07488.69;10136 B07488.82;13218 B07488.83;11379 B07488\
    .71;14148 B07488.73;14628 B07488.84;14950 B07488.85;15006 B07488.75;15355 B07488.77"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02909 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (322817) 67108864, degreeTerms% "02909 1;0291\
    6 -1;06456 -1;10244 -1;07908 -1;10791 -1;12669 -1;13699 -1;13218 -1;14148 -1;10463 -1;1365\
    3 -1;11297 -1;14099 -1;14714 -1;15193 -1;14950 -1;15355 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02916 B07488.61;06456 B07488.86;07908 B07488.79;10244 B07488.64;10791 B07488.65;10463 B07488.8\
    7;11297 B07488.81;13653 B07488.68;14099 B07488.69;12669 B07488.88;13218 B07488.83;13699 B07488\
    .72;14148 B07488.73;14714 B07488.89;14950 B07488.85;15193 B07488.76;15355 B07488.77"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02909 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (220195) 67108864, degreeTerms% "02909 1;0291\
    0 -1;08863 -1;10599 -1;10136 -1;11379 -1;12669 -1;13699 -1;13218 -1;14148 -1;13547 -1;1480\
    4 -1;14628 -1;15006 -1;14714 -1;15193 -1;14950 -1;15355 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02910 B07488.61;08863 B07488.90;10136 B07488.82;12669 B07488.88;13218 B07488.83;10599 B07488.7\
    0;11379 B07488.71;13699 B07488.72;14148 B07488.73;13547 B07488.91;14628 B07488.84;14714 B07488\
    .89;14950 B07488.85;14804 B07488.74;15006 B07488.75;15193 B07488.76;15355 B07488.77"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02909 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-711811) 33554432, degreeTerms% "02909 1;02911 -\
    1;08729 -1;12631 -1;10101 -1;13180 -1;10463 -1;13653 -1;11297 -1;14099 -1;13547 -1;14804 -1;14\
    628 -1;15006 -1;14714 -1;15193 -1;14950 -1;15355 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02911 B07488.61;08729 B07488.92;10101 B07488.80;10463 B07488.87;11297 B07488.81;12631 B07488.6\
    6;13180 B07488.67;13653 B07488.68;14099 B07488.69;13547 B07488.91;14628 B07488.84;14714 B07488\
    .89;14950 B07488.85;14804 B07488.74;15006 B07488.75;15193 B07488.76;15355 B07488.77"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06522 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-68245) 16777216, degreeTerms% "06522 1;0652\
    8 -1;16596 -1;17370 -1;18691 -1;19692 -1;18766 -1;19781 -1;23042 -1;23392 -1;22278 -1;2438\
    4 -1;25934 -1;26940 -1;26342 -1;27155 -1;30606 -1;31119 -1;25218 -1;25405 -1;28406 -1;2905\
    3 -1;28628 -1;29314 -1;31496 -1;31873 -1;32299 -1;32812 -1;33265 -1;33912 -1;33479 -1;3401\
    0 -1;34176 -1;34372 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06528 B07488.0;16596 B07488.93;17370 B07488.94;18691 B07488.2;19692 B07488.4;18766 B07488\
      .34;19781 B07488.36;23042 B07488.6;23392 B07488.8;22278 B07488.50;24384 B07488.52;25934 \
      B07488.10;26940 B07488.12;26342 B07488.38;27155 B07488.40;30606 B07488.14;31119 B07488.1\
      6;25218 B07488.58;25405 B07488.95;28406 B07488.18;29053 B07488.96;28628 B07488.42;29314 \
      B07488.44;31496 B07488.97;31873 B07488.98;32299 B07488.54;32812 B07488.56;33265 B07488.2\
      6;33912 B07488.28;33479 B07488.46;34010 B07488.48;34176 B07488.30;34372 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06522 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-250589) 33554432, degreeTerms% "06522 1;06\
    527 -1;16983 -1;17370 -1;19483 -1;19692 -1;19572 -1;19781 -1;23299 -1;23392 -1;24247 -1;24\
    384 -1;26675 -1;26940 -1;27027 -1;27155 -1;31043 -1;31119 -1;24947 -1;25405 -1;27885 -1;29\
    053 -1;29170 -1;29314 -1;31804 -1;31873 -1;32734 -1;32812 -1;33857 -1;33912 -1;33959 -1;34\
    010 -1;34267 -1;34372 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06527 B07488.0;16983 B07488.99;17370 B07488.94;19483 B07488.3;19692 B07488.4;19572 B07488\
      .35;19781 B07488.36;23299 B07488.7;23392 B07488.8;24247 B07488.51;24384 B07488.52;26675 \
      B07488.11;26940 B07488.12;27027 B07488.39;27155 B07488.40;31043 B07488.15;31119 B07488.1\
      6;24947 B07488.59;25405 B07488.95;27885 B07488.19;29053 B07488.96;29170 B07488.43;29314 \
      B07488.44;31804 B07488.23;31873 B07488.98;32734 B07488.55;32812 B07488.56;33857 B07488.2\
      7;33912 B07488.28;33959 B07488.47;34010 B07488.48;34267 B07488.31;34372 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06522 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-12077) 67108864, degreeTerms% "06522 1;06526 -\
    1;18415 -1;18691 -1;19483 -1;19692 -1;22775 -1;23042 -1;23299 -1;23392 -1;25804 -1;25934 -1;26\
    675 -1;26940 -1;30542 -1;30606 -1;31043 -1;31119 -1;27734 -1;28406 -1;27885 -1;29053 -1;31438 \
    -1;31496 -1;31804 -1;31873 -1;33187 -1;33265 -1;33857 -1;33912 -1;34085 -1;34176 -1;34267 -1;3\
    4372 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06526 B07488.0;18415 B07488.100;18691 B07488.2;19483 B07488.3;19692 B07488.4;22775 B07488\
      .5;23042 B07488.6;23299 B07488.7;23392 B07488.8;25804 B07488.9;25934 B07488.10;26675 B07\
      488.11;26940 B07488.12;30542 B07488.13;30606 B07488.14;31043 B07488.15;31119 B07488.16;2\
      7734 B07488.101;28406 B07488.18;27885 B07488.19;29053 B07488.96;31438 B07488.21;31496 B0\
      7488.97;31804 B07488.23;31873 B07488.98;33187 B07488.25;33265 B07488.26;33857 B07488.27;\
      33912 B07488.28;34085 B07488.29;34176 B07488.30;34267 B07488.31;34372 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06522 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-764333) 33554432, degreeTerms% "06522 1;06\
    525 -1;18534 -1;18766 -1;19572 -1;19781 -1;22775 -1;23042 -1;23299 -1;23392 -1;26178 -1;26\
    342 -1;27027 -1;27155 -1;30542 -1;30606 -1;31043 -1;31119 -1;28507 -1;28628 -1;29170 -1;29\
    314 -1;31438 -1;31496 -1;31804 -1;31873 -1;33401 -1;33479 -1;33959 -1;34010 -1;34085 -1;34\
    176 -1;34267 -1;34372 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06525 B07488.0;18534 B07488.33;18766 B07488.34;19572 B07488.35;19781 B07488.36;22775 B074\
      88.5;23042 B07488.6;23299 B07488.7;23392 B07488.8;26178 B07488.37;26342 B07488.38;27027 \
      B07488.39;27155 B07488.40;30542 B07488.13;30606 B07488.14;31043 B07488.15;31119 B07488.1\
      6;28507 B07488.41;28628 B07488.42;29170 B07488.43;29314 B07488.44;31438 B07488.21;31496 \
      B07488.97;31804 B07488.23;31873 B07488.98;33401 B07488.45;33479 B07488.46;33959 B07488.4\
      7;34010 B07488.48;34085 B07488.29;34176 B07488.30;34267 B07488.31;34372 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06522 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (100945) 67108864, degreeTerms% "06522 1;06524 -\
    1;21864 -1;22278 -1;24247 -1;24384 -1;25804 -1;25934 -1;26675 -1;26940 -1;26178 -1;26342 -1;27\
    027 -1;27155 -1;30542 -1;30606 -1;31043 -1;31119 -1;32233 -1;32299 -1;32734 -1;32812 -1;33187 \
    -1;33265 -1;33857 -1;33912 -1;33401 -1;33479 -1;33959 -1;34010 -1;34085 -1;34176 -1;34267 -1;3\
    4372 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06524 B07488.0;21864 B07488.49;22278 B07488.50;24247 B07488.51;24384 B07488.52;25804 B07488.9;\
    25934 B07488.10;26675 B07488.11;26940 B07488.12;26178 B07488.37;26342 B07488.38;27027 B07488.3\
    9;27155 B07488.40;30542 B07488.13;30606 B07488.14;31043 B07488.15;31119 B07488.16;32233 B07488\
    .53;32299 B07488.54;32734 B07488.55;32812 B07488.56;33187 B07488.25;33265 B07488.26;33857 B074\
    88.27;33912 B07488.28;33401 B07488.45;33479 B07488.46;33959 B07488.47;34010 B07488.48;34085 B0\
    7488.29;34176 B07488.30;34267 B07488.31;34372 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06522 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-153261) 8388608, degreeTerms% "06522 1;06523 -\
    1;24725 -1;25218 -1;24947 -1;25405 -1;27734 -1;28406 -1;27885 -1;29053 -1;28507 -1;28628 -1;29\
    170 -1;29314 -1;31438 -1;31496 -1;31804 -1;31873 -1;32233 -1;32299 -1;32734 -1;32812 -1;33187 \
    -1;33265 -1;33857 -1;33912 -1;33401 -1;33479 -1;33959 -1;34010 -1;34085 -1;34176 -1;34267 -1;3\
    4372 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06523 B07488.0;24725 B07488.57;25218 B07488.58;24947 B07488.59;25405 B07488.95;27734 B07488.10\
    1;28406 B07488.18;27885 B07488.19;29053 B07488.96;28507 B07488.41;28628 B07488.42;29170 B07488\
    .43;29314 B07488.44;31438 B07488.21;31496 B07488.97;31804 B07488.23;31873 B07488.98;32233 B074\
    88.53;32299 B07488.54;32734 B07488.55;32812 B07488.56;33187 B07488.25;33265 B07488.26;33857 B0\
    7488.27;33912 B07488.28;33401 B07488.45;33479 B07488.46;33959 B07488.47;34010 B07488.48;34085 \
    B07488.29;34176 B07488.30;34267 B07488.31;34372 B07488.32"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02989 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-159961) 4194304, degreeTerms% "02989 1;02993 -\
    1;06535 -1;07973 -1;10269 -1;10856 -1;10592 -1;11331 -1;13746 -1;14194 -1;12638 -1;13310 -1;13\
    792 -1;14238 -1;14757 -1;14993 -1;15230 -1;15392 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02993 B07488.61;06535 B07488.86;07973 B07488.79;10269 B07488.102;10856 B07488.65;10592 B07488.\
    87;11331 B07488.81;13746 B07488.103;14194 B07488.69;12638 B07488.104;13310 B07488.83;13792 B07\
    488.72;14238 B07488.73;14757 B07488.105;14993 B07488.85;15230 B07488.76;15392 B07488.77"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07488
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07504


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02989 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (91921) 8388608, degreeTerms% "02989 1;02998 -1;0\
    5771 -1;07973 -1;08019 -1;10856 -1;10109 -1;11331 -1;13265 -1;14194 -1;10153 -1;13310 -1;1141\
    7 -1;14238 -1;14624 -1;14993 -1;15042 -1;15392 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02998 B07488.61;05771 B07488.78;07973 B07488.79;08019 B07488.63;10856 B07488.65;10109 B07488.1\
    06;11331 B07488.81;13265 B07488.67;14194 B07488.69;10153 B07488.107;13310 B07488.83;11417 B074\
    88.71;14238 B07488.73;14624 B07488.108;14993 B07488.85;15042 B07488.109;15392 B07488.77"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02989 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1018197) 67108864, degreeTerms% "02989 1;02992 \
    -1;06645 -1;10269 -1;08019 -1;10856 -1;12694 -1;13746 -1;13265 -1;14194 -1;10694 -1;13792 -1;1\
    1417 -1;14238 -1;14853 -1;15230 -1;15042 -1;15392 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02992 B07488.61;06645 B07488.62;08019 B07488.63;10269 B07488.102;10856 B07488.65;12694 B07488.\
    66;13265 B07488.67;13746 B07488.103;14194 B07488.69;10694 B07488.70;11417 B07488.71;13792 B074\
    88.72;14238 B07488.73;14853 B07488.74;15042 B07488.109;15230 B07488.76;15392 B07488.77"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02989 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-53781) 33554432, degreeTerms% "02989 1;0299\
    1 -1;08709 -1;10592 -1;10109 -1;11331 -1;12694 -1;13746 -1;13265 -1;14194 -1;13487 -1;1475\
    7 -1;14624 -1;14993 -1;14853 -1;15230 -1;15042 -1;15392 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02991 B07488.61;08709 B07488.92;10109 B07488.106;10592 B07488.87;11331 B07488.81;12694 B07488.\
    66;13265 B07488.67;13746 B07488.103;14194 B07488.69;13487 B07488.91;14624 B07488.108;14757 B07\
    488.105;14993 B07488.85;14853 B07488.74;15042 B07488.109;15230 B07488.76;15392 B07488.77"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02989 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-5573507) 67108864, degreeTerms% "02989 1;02990 \
    -1;08743 -1;12638 -1;10153 -1;13310 -1;10694 -1;13792 -1;11417 -1;14238 -1;13487 -1;14757 -1;1\
    4624 -1;14993 -1;14853 -1;15230 -1;15042 -1;15392 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02990 B07488.61;08743 B07488.90;10153 B07488.107;12638 B07488.104;13310 B07488.83;10694 B07488\
    .70;11417 B07488.71;13792 B07488.72;14238 B07488.73;13487 B07488.91;14624 B07488.108;14757 B07\
    488.105;14993 B07488.85;14853 B07488.74;15042 B07488.109;15230 B07488.76;15392 B07488.77"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06529 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-455193) 16777216, degreeTerms% "06529 1;06535 -\
    1;16597 -1;17371 -1;18694 -1;19694 -1;18765 -1;19780 -1;23043 -1;23393 -1;22279 -1;24387 -1;25\
    938 -1;26943 -1;26340 -1;27154 -1;30607 -1;31120 -1;25219 -1;25419 -1;28407 -1;29069 -1;28627 \
    -1;29313 -1;31497 -1;31874 -1;32300 -1;32813 -1;33266 -1;33913 -1;33478 -1;34009 -1;34177 -1;3\
    4373 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06535 B07488.0;16597 B07488.93;17371 B07488.94;18694 B07488.2;19694 B07488.4;18765 B07488\
      .34;19780 B07488.36;23043 B07488.6;23393 B07488.8;22279 B07488.50;24387 B07488.52;25938 \
      B07488.10;26943 B07488.12;26340 B07488.38;27154 B07488.40;30607 B07488.14;31120 B07488.1\
      6;25219 B07488.58;25419 B07488.95;28407 B07488.18;29069 B07488.96;28627 B07488.42;29313 \
      B07488.44;31497 B07488.97;31874 B07488.98;32300 B07488.54;32813 B07488.56;33266 B07488.2\
      6;33913 B07488.28;33478 B07488.46;34009 B07488.48;34177 B07488.30;34373 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06529 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-46263) 8388608, degreeTerms% "06529 1;0653\
    4 -1;16990 -1;17371 -1;19484 -1;19694 -1;19571 -1;19780 -1;23300 -1;23393 -1;24248 -1;2438\
    7 -1;26678 -1;26943 -1;27024 -1;27154 -1;31044 -1;31120 -1;24962 -1;25419 -1;27902 -1;2906\
    9 -1;29169 -1;29313 -1;31805 -1;31874 -1;32735 -1;32813 -1;33858 -1;33913 -1;33958 -1;3400\
    9 -1;34268 -1;34373 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06534 B07488.0;16990 B07488.99;17371 B07488.94;19484 B07488.3;19694 B07488.4;19571 B07488\
      .35;19780 B07488.36;23300 B07488.7;23393 B07488.8;24248 B07488.51;24387 B07488.52;26678 \
      B07488.11;26943 B07488.12;27024 B07488.39;27154 B07488.40;31044 B07488.15;31120 B07488.1\
      6;24962 B07488.59;25419 B07488.95;27902 B07488.19;29069 B07488.96;29169 B07488.43;29313 \
      B07488.44;31805 B07488.23;31874 B07488.98;32735 B07488.55;32813 B07488.56;33858 B07488.2\
      7;33913 B07488.28;33958 B07488.47;34009 B07488.48;34268 B07488.31;34373 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06529 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (94729) 33554432, degreeTerms% "06529 1;0653\
    3 -1;18423 -1;18694 -1;19484 -1;19694 -1;22776 -1;23043 -1;23300 -1;23393 -1;25808 -1;2593\
    8 -1;26678 -1;26943 -1;30543 -1;30607 -1;31044 -1;31120 -1;27740 -1;28407 -1;27902 -1;2906\
    9 -1;31439 -1;31497 -1;31805 -1;31874 -1;33188 -1;33266 -1;33858 -1;33913 -1;34086 -1;3417\
    7 -1;34268 -1;34373 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06533 B07488.0;18423 B07488.1;18694 B07488.2;19484 B07488.3;19694 B07488.4;22776 B07488.5;2304\
    3 B07488.6;23300 B07488.7;23393 B07488.8;25808 B07488.9;25938 B07488.10;26678 B07488.11;26943 \
    B07488.12;30543 B07488.13;30607 B07488.14;31044 B07488.15;31120 B07488.16;27740 B07488.17;2840\
    7 B07488.18;27902 B07488.19;29069 B07488.96;31439 B07488.21;31497 B07488.97;31805 B07488.23;31\
    874 B07488.98;33188 B07488.25;33266 B07488.26;33858 B07488.27;33913 B07488.28;34086 B07488.29;\
    34177 B07488.30;34268 B07488.31;34373 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06529 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-315921) 67108864, degreeTerms% "06529 1;06532 -\
    1;18531 -1;18765 -1;19571 -1;19780 -1;22776 -1;23043 -1;23300 -1;23393 -1;26174 -1;26340 -1;27\
    024 -1;27154 -1;30543 -1;30607 -1;31044 -1;31120 -1;28506 -1;28627 -1;29169 -1;29313 -1;31439 \
    -1;31497 -1;31805 -1;31874 -1;33400 -1;33478 -1;33958 -1;34009 -1;34086 -1;34177 -1;34268 -1;3\
    4373 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06532 B07488.0;18531 B07488.33;18765 B07488.34;19571 B07488.35;19780 B07488.36;22776 B074\
      88.5;23043 B07488.6;23300 B07488.7;23393 B07488.8;26174 B07488.37;26340 B07488.38;27024 \
      B07488.39;27154 B07488.40;30543 B07488.13;30607 B07488.14;31044 B07488.15;31120 B07488.1\
      6;28506 B07488.41;28627 B07488.42;29169 B07488.43;29313 B07488.44;31439 B07488.21;31497 \
      B07488.97;31805 B07488.23;31874 B07488.98;33400 B07488.45;33478 B07488.46;33958 B07488.4\
      7;34009 B07488.48;34086 B07488.29;34177 B07488.30;34268 B07488.31;34373 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06529 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (846213) 67108864, degreeTerms% "06529 1;0653\
    1 -1;21865 -1;22279 -1;24248 -1;24387 -1;25808 -1;25938 -1;26678 -1;26943 -1;26174 -1;2634\
    0 -1;27024 -1;27154 -1;30543 -1;30607 -1;31044 -1;31120 -1;32234 -1;32300 -1;32735 -1;3281\
    3 -1;33188 -1;33266 -1;33858 -1;33913 -1;33400 -1;33478 -1;33958 -1;34009 -1;34086 -1;3417\
    7 -1;34268 -1;34373 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06531 B07488.0;21865 B07488.49;22279 B07488.50;24248 B07488.51;24387 B07488.52;25808 B07488.9;\
    25938 B07488.10;26678 B07488.11;26943 B07488.12;26174 B07488.37;26340 B07488.38;27024 B07488.3\
    9;27154 B07488.40;30543 B07488.13;30607 B07488.14;31044 B07488.15;31120 B07488.16;32234 B07488\
    .53;32300 B07488.54;32735 B07488.55;32813 B07488.56;33188 B07488.25;33266 B07488.26;33858 B074\
    88.27;33913 B07488.28;33400 B07488.45;33478 B07488.46;33958 B07488.47;34009 B07488.48;34086 B0\
    7488.29;34177 B07488.30;34268 B07488.31;34373 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06529 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-238791) 67108864, degreeTerms% "06529 1;06530 -\
    1;24732 -1;25219 -1;24962 -1;25419 -1;27740 -1;28407 -1;27902 -1;29069 -1;28506 -1;28627 -1;29\
    169 -1;29313 -1;31439 -1;31497 -1;31805 -1;31874 -1;32234 -1;32300 -1;32735 -1;32813 -1;33188 \
    -1;33266 -1;33858 -1;33913 -1;33400 -1;33478 -1;33958 -1;34009 -1;34086 -1;34177 -1;34268 -1;3\
    4373 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06530 B07488.0;24732 B07488.57;25219 B07488.58;24962 B07488.59;25419 B07488.95;27740 B074\
      88.17;28407 B07488.18;27902 B07488.19;29069 B07488.96;28506 B07488.41;28627 B07488.42;29\
      169 B07488.43;29313 B07488.44;31439 B07488.21;31497 B07488.97;31805 B07488.23;31874 B074\
      88.98;32234 B07488.53;32300 B07488.54;32735 B07488.55;32813 B07488.56;33188 B07488.25;33\
      266 B07488.26;33858 B07488.27;33913 B07488.28;33400 B07488.45;33478 B07488.46;33958 B074\
      88.47;34009 B07488.48;34086 B07488.29;34177 B07488.30;34268 B07488.31;34373 B07488.32"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03006 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-52397) 4194304, degreeTerms% "03006 1;0300\
    9 -1;06542 -1;08006 -1;10274 -1;10869 -1;10606 -1;11412 -1;13780 -1;14226 -1;12620 -1;1327\
    1 -1;13759 -1;14206 -1;14800 -1;15038 -1;15236 -1;15398 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03009 B07488.61;06542 B07488.62;08006 B07488.63;10274 B07488.102;10869 B07488.65;12620 B07488.\
    110;13271 B07488.67;13759 B07488.103;14206 B07488.69;10606 B07488.70;11412 B07488.71;13780 B07\
    488.72;14226 B07488.73;14800 B07488.111;15038 B07488.109;15236 B07488.76;15398 B07488.77"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03006 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-985235) 67108864, degreeTerms% "03006 1;03018 \
    -1;05777 -1;08006 -1;07978 -1;10869 -1;10175 -1;11412 -1;13304 -1;14226 -1;10087 -1;13271 -1;1\
    1336 -1;14206 -1;14617 -1;15038 -1;15011 -1;15398 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03018 B07488.61;05777 B07488.78;07978 B07488.79;08006 B07488.63;10869 B07488.65;10087 B07488.1\
    06;11336 B07488.81;13271 B07488.67;14206 B07488.69;10175 B07488.107;13304 B07488.83;11412 B074\
    88.71;14226 B07488.73;14617 B07488.108;15011 B07488.85;15038 B07488.109;15398 B07488.77"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03006 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-497701) 67108864, degreeTerms% "03006 1;03013 \
    -1;06631 -1;10274 -1;07978 -1;10869 -1;12722 -1;13780 -1;13304 -1;14226 -1;10645 -1;13759 -1;1\
    1336 -1;14206 -1;14775 -1;15236 -1;15011 -1;15398 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03013 B07488.61;06631 B07488.86;07978 B07488.79;10274 B07488.102;10869 B07488.65;10645 B07488.\
    87;11336 B07488.81;13759 B07488.103;14206 B07488.69;12722 B07488.88;13304 B07488.83;13780 B074\
    88.72;14226 B07488.73;14775 B07488.105;15011 B07488.85;15236 B07488.76;15398 B07488.77"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03006 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-192779) 16777216, degreeTerms% "03006 1;03007 \
    -1;08884 -1;10606 -1;10175 -1;11412 -1;12722 -1;13780 -1;13304 -1;14226 -1;13467 -1;14800 -1;1\
    4617 -1;15038 -1;14775 -1;15236 -1;15011 -1;15398 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03007 B07488.61;08884 B07488.90;10175 B07488.107;12722 B07488.88;13304 B07488.83;10606 B07488.\
    70;11412 B07488.71;13780 B07488.72;14226 B07488.73;13467 B07488.91;14617 B07488.108;14775 B074\
    88.105;15011 B07488.85;14800 B07488.111;15038 B07488.109;15236 B07488.76;15398 B07488.77"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03006 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-764917) 67108864, degreeTerms% "03006 1;03008 \
    -1;08666 -1;12620 -1;10087 -1;13271 -1;10645 -1;13759 -1;11336 -1;14206 -1;13467 -1;14800 -1;1\
    4617 -1;15038 -1;14775 -1;15236 -1;15011 -1;15398 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03008 B07488.61;08666 B07488.92;10087 B07488.106;10645 B07488.87;11336 B07488.81;12620 B07488.\
    110;13271 B07488.67;13759 B07488.103;14206 B07488.69;13467 B07488.91;14617 B07488.108;14775 B0\
    7488.105;15011 B07488.85;14800 B07488.111;15038 B07488.109;15236 B07488.76;15398 B07488.77"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06536 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1117019) 33554432, degreeTerms% "06536 1;0\
    6542 -1;16598 -1;17372 -1;18695 -1;19695 -1;18767 -1;19782 -1;23044 -1;23394 -1;22276 -1;2\
    4385 -1;25937 -1;26942 -1;26341 -1;27156 -1;30608 -1;31121 -1;25220 -1;25423 -1;28408 -1;2\
    9074 -1;28629 -1;29315 -1;31498 -1;31875 -1;32301 -1;32814 -1;33267 -1;33914 -1;33480 -1;3\
    4011 -1;34178 -1;34374 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06542 B07488.0;16598 B07488.93;17372 B07488.94;18695 B07488.2;19695 B07488.4;18767 B07488\
      .34;19782 B07488.36;23044 B07488.6;23394 B07488.8;22276 B07488.50;24385 B07488.52;25937 \
      B07488.10;26942 B07488.12;26341 B07488.38;27156 B07488.40;30608 B07488.14;31121 B07488.1\
      6;25220 B07488.58;25423 B07488.60;28408 B07488.18;29074 B07488.20;28629 B07488.42;29315 \
      B07488.44;31498 B07488.97;31875 B07488.98;32301 B07488.54;32814 B07488.56;33267 B07488.2\
      6;33914 B07488.28;33480 B07488.46;34011 B07488.48;34178 B07488.30;34374 B07488.32"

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

end EN.Certificate.ReplayDegreeRows.Rows07504
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07520


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06536 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1026967) 67108864, degreeTerms% "06536 1;06\
    541 -1;16996 -1;17372 -1;19485 -1;19695 -1;19574 -1;19782 -1;23301 -1;23394 -1;24246 -1;24\
    385 -1;26677 -1;26942 -1;27026 -1;27156 -1;31045 -1;31121 -1;24968 -1;25423 -1;27909 -1;29\
    074 -1;29171 -1;29315 -1;31806 -1;31875 -1;32736 -1;32814 -1;33859 -1;33914 -1;33960 -1;34\
    011 -1;34269 -1;34374 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06541 B07488.0;16996 B07488.99;17372 B07488.94;19485 B07488.3;19695 B07488.4;19574 B07488\
      .35;19782 B07488.36;23301 B07488.7;23394 B07488.8;24246 B07488.51;24385 B07488.52;26677 \
      B07488.11;26942 B07488.12;27026 B07488.39;27156 B07488.40;31045 B07488.15;31121 B07488.1\
      6;24968 B07488.59;25423 B07488.60;27909 B07488.19;29074 B07488.20;29171 B07488.43;29315 \
      B07488.44;31806 B07488.23;31875 B07488.98;32736 B07488.55;32814 B07488.56;33859 B07488.2\
      7;33914 B07488.28;33960 B07488.47;34011 B07488.48;34269 B07488.31;34374 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06536 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (34209) 33554432, degreeTerms% "06536 1;0654\
    0 -1;18424 -1;18695 -1;19485 -1;19695 -1;22777 -1;23044 -1;23301 -1;23394 -1;25807 -1;2593\
    7 -1;26677 -1;26942 -1;30544 -1;30608 -1;31045 -1;31121 -1;27742 -1;28408 -1;27909 -1;2907\
    4 -1;31440 -1;31498 -1;31806 -1;31875 -1;33189 -1;33267 -1;33859 -1;33914 -1;34087 -1;3417\
    8 -1;34269 -1;34374 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06540 B07488.0;18424 B07488.1;18695 B07488.2;19485 B07488.3;19695 B07488.4;22777 B07488.5\
      \x3b23044 B07488.6;23301 B07488.7;23394 B07488.8;25807 B07488.9;25937 B07488.10;26677 B0\
      7488.11;26942 B07488.12;30544 B07488.13;30608 B07488.14;31045 B07488.15;31121 B07488.16;\
      27742 B07488.101;28408 B07488.18;27909 B07488.19;29074 B07488.20;31440 B07488.21;31498 B\
      07488.97;31806 B07488.23;31875 B07488.98;33189 B07488.25;33267 B07488.26;33859 B07488.27\
      \x3b33914 B07488.28;34087 B07488.29;34178 B07488.30;34269 B07488.31;34374 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06536 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-27363) 2097152, degreeTerms% "06536 1;0653\
    9 -1;18535 -1;18767 -1;19574 -1;19782 -1;22777 -1;23044 -1;23301 -1;23394 -1;26177 -1;2634\
    1 -1;27026 -1;27156 -1;30544 -1;30608 -1;31045 -1;31121 -1;28508 -1;28629 -1;29171 -1;2931\
    5 -1;31440 -1;31498 -1;31806 -1;31875 -1;33402 -1;33480 -1;33960 -1;34011 -1;34087 -1;3417\
    8 -1;34269 -1;34374 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06539 B07488.0;18535 B07488.33;18767 B07488.34;19574 B07488.35;19782 B07488.36;22777 B074\
      88.5;23044 B07488.6;23301 B07488.7;23394 B07488.8;26177 B07488.37;26341 B07488.38;27026 \
      B07488.39;27156 B07488.40;30544 B07488.13;30608 B07488.14;31045 B07488.15;31121 B07488.1\
      6;28508 B07488.41;28629 B07488.42;29171 B07488.43;29315 B07488.44;31440 B07488.21;31498 \
      B07488.97;31806 B07488.23;31875 B07488.98;33402 B07488.45;33480 B07488.46;33960 B07488.4\
      7;34011 B07488.48;34087 B07488.29;34178 B07488.30;34269 B07488.31;34374 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06536 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (4771) 4194304, degreeTerms% "06536 1;06538 -1;21\
    862 -1;22276 -1;24246 -1;24385 -1;25807 -1;25937 -1;26677 -1;26942 -1;26177 -1;26341 -1;27026 \
    -1;27156 -1;30544 -1;30608 -1;31045 -1;31121 -1;32235 -1;32301 -1;32736 -1;32814 -1;33189 -1;3\
    3267 -1;33859 -1;33914 -1;33402 -1;33480 -1;33960 -1;34011 -1;34087 -1;34178 -1;34269 -1;3437\
    4 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06538 B07488.0;21862 B07488.49;22276 B07488.50;24246 B07488.51;24385 B07488.52;25807 B07488.9;\
    25937 B07488.10;26677 B07488.11;26942 B07488.12;26177 B07488.37;26341 B07488.38;27026 B07488.3\
    9;27156 B07488.40;30544 B07488.13;30608 B07488.14;31045 B07488.15;31121 B07488.16;32235 B07488\
    .53;32301 B07488.54;32736 B07488.55;32814 B07488.56;33189 B07488.25;33267 B07488.26;33859 B074\
    88.27;33914 B07488.28;33402 B07488.45;33480 B07488.46;33960 B07488.47;34011 B07488.48;34087 B0\
    7488.29;34178 B07488.30;34269 B07488.31;34374 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06536 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1214635) 67108864, degreeTerms% "06536 1;06\
    537 -1;24738 -1;25220 -1;24968 -1;25423 -1;27742 -1;28408 -1;27909 -1;29074 -1;28508 -1;28\
    629 -1;29171 -1;29315 -1;31440 -1;31498 -1;31806 -1;31875 -1;32235 -1;32301 -1;32736 -1;32\
    814 -1;33189 -1;33267 -1;33859 -1;33914 -1;33402 -1;33480 -1;33960 -1;34011 -1;34087 -1;34\
    178 -1;34269 -1;34374 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06537 B07488.0;24738 B07488.57;25220 B07488.58;24968 B07488.59;25423 B07488.60;27742 B07488.10\
    1;28408 B07488.18;27909 B07488.19;29074 B07488.20;28508 B07488.41;28629 B07488.42;29171 B07488\
    .43;29315 B07488.44;31440 B07488.21;31498 B07488.97;31806 B07488.23;31875 B07488.98;32235 B074\
    88.53;32301 B07488.54;32736 B07488.55;32814 B07488.56;33189 B07488.25;33267 B07488.26;33859 B0\
    7488.27;33914 B07488.28;33402 B07488.45;33480 B07488.46;33960 B07488.47;34011 B07488.48;34087 \
    B07488.29;34178 B07488.30;34269 B07488.31;34374 B07488.32"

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
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03080 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-5684617) 67108864, degreeTerms% "03080 1;03083 \
    -1;06549 -1;08059 -1;10263 -1;10927 -1;10613 -1;11466 -1;13787 -1;14299 -1;12645 -1;13354 -1;1\
    3785 -1;14298 -1;14818 -1;15119 -1;15258 -1;15420 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03083 B07488.61;06549 B07488.62;08059 B07488.63;10263 B07488.112;10927 B07488.65;12645 B07488.\
    110;13354 B07488.67;13785 B07488.68;14298 B07488.69;10613 B07488.70;11466 B07488.71;13787 B074\
    88.113;14299 B07488.73;14818 B07488.111;15119 B07488.109;15258 B07488.76;15420 B07488.77"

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
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03080 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2564917) 67108864, degreeTerms% "03080 1;03087 \
    -1;05819 -1;08059 -1;08058 -1;10927 -1;10201 -1;11466 -1;13355 -1;14299 -1;10200 -1;13354 -1;1\
    1464 -1;14298 -1;14646 -1;15119 -1;15116 -1;15420 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03087 B07488.61;05819 B07488.78;08058 B07488.79;08059 B07488.63;10927 B07488.65;10200 B07488.1\
    06;11464 B07488.81;13354 B07488.67;14298 B07488.69;10201 B07488.107;13355 B07488.83;11466 B074\
    88.71;14299 B07488.73;14646 B07488.108;15116 B07488.85;15119 B07488.109;15420 B07488.77"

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
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03080 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1159489) 67108864, degreeTerms% "03080 1;03084 \
    -1;06547 -1;10263 -1;08058 -1;10927 -1;12642 -1;13787 -1;13355 -1;14299 -1;10610 -1;13785 -1;1\
    1464 -1;14298 -1;14813 -1;15258 -1;15116 -1;15420 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03084 B07488.114;06547 B07488.86;08058 B07488.79;10263 B07488.112;10927 B07488.65;10610 B07488\
    .87;11464 B07488.81;13785 B07488.68;14298 B07488.69;12642 B07488.104;13355 B07488.83;13787 B07\
    488.113;14299 B07488.73;14813 B07488.89;15116 B07488.85;15258 B07488.76;15420 B07488.77"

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
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03080 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1639921) 67108864, degreeTerms% "03080 1;03081 \
    -1;08758 -1;10613 -1;10201 -1;11466 -1;12642 -1;13787 -1;13355 -1;14299 -1;13535 -1;14818 -1;1\
    4646 -1;15119 -1;14813 -1;15258 -1;15116 -1;15420 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03081 B07488.61;08758 B07488.90;10201 B07488.107;12642 B07488.104;13355 B07488.83;10613 B07488\
    .70;11466 B07488.71;13787 B07488.113;14299 B07488.73;13535 B07488.91;14646 B07488.108;14813 B0\
    7488.89;15116 B07488.85;14818 B07488.111;15119 B07488.109;15258 B07488.76;15420 B07488.77"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03080 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-10041111) 67108864, degreeTerms% "03080 1;0\
    3082 -1;08757 -1;12645 -1;10200 -1;13354 -1;10610 -1;13785 -1;11464 -1;14298 -1;13535 -1;1\
    4818 -1;14646 -1;15119 -1;14813 -1;15258 -1;15116 -1;15420 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03082 B07488.61;08757 B07488.92;10200 B07488.106;10610 B07488.87;11464 B07488.81;12645 B07488.\
    110;13354 B07488.67;13785 B07488.68;14298 B07488.69;13535 B07488.91;14646 B07488.108;14813 B07\
    488.89;15116 B07488.85;14818 B07488.111;15119 B07488.109;15258 B07488.76;15420 B07488.77"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06543 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-4163363) 67108864, degreeTerms% "06543 1;0\
    6549 -1;16599 -1;17374 -1;18692 -1;19697 -1;18768 -1;19783 -1;23045 -1;23396 -1;22280 -1;2\
    4388 -1;25936 -1;26945 -1;26344 -1;27159 -1;30609 -1;31122 -1;25222 -1;25425 -1;28411 -1;2\
    9077 -1;28632 -1;29318 -1;31499 -1;31876 -1;32302 -1;32815 -1;33268 -1;33915 -1;33481 -1;3\
    4012 -1;34179 -1;34375 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06549 B07488.0;16599 B07488.93;17374 B07488.94;18692 B07488.2;19697 B07488.4;18768 B07488\
      .34;19783 B07488.36;23045 B07488.6;23396 B07488.8;22280 B07488.50;24388 B07488.52;25936 \
      B07488.10;26945 B07488.12;26344 B07488.38;27159 B07488.40;30609 B07488.14;31122 B07488.1\
      6;25222 B07488.58;25425 B07488.60;28411 B07488.18;29077 B07488.20;28632 B07488.42;29318 \
      B07488.44;31499 B07488.97;31876 B07488.98;32302 B07488.54;32815 B07488.56;33268 B07488.2\
      6;33915 B07488.28;33481 B07488.46;34012 B07488.48;34179 B07488.30;34375 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06543 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-911855) 33554432, degreeTerms% "06543 1;06\
    548 -1;17010 -1;17374 -1;19486 -1;19697 -1;19575 -1;19783 -1;23302 -1;23396 -1;24251 -1;24\
    388 -1;26680 -1;26945 -1;27029 -1;27159 -1;31049 -1;31122 -1;24981 -1;25425 -1;27926 -1;29\
    077 -1;29174 -1;29318 -1;31810 -1;31876 -1;32737 -1;32815 -1;33860 -1;33915 -1;33961 -1;34\
    012 -1;34270 -1;34375 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06548 B07488.0;17010 B07488.99;17374 B07488.94;19486 B07488.3;19697 B07488.4;19575 B07488\
      .35;19783 B07488.36;23302 B07488.7;23396 B07488.8;24251 B07488.51;24388 B07488.52;26680 \
      B07488.11;26945 B07488.12;27029 B07488.39;27159 B07488.40;31049 B07488.15;31122 B07488.1\
      6;24981 B07488.59;25425 B07488.60;27926 B07488.19;29077 B07488.20;29174 B07488.43;29318 \
      B07488.44;31810 B07488.23;31876 B07488.98;32737 B07488.55;32815 B07488.56;33860 B07488.2\
      7;33915 B07488.28;33961 B07488.47;34012 B07488.48;34270 B07488.31;34375 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06543 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (496703) 33554432, degreeTerms% "06543 1;06547 -\
    1;18421 -1;18692 -1;19486 -1;19697 -1;22778 -1;23045 -1;23302 -1;23396 -1;25806 -1;25936 -1;26\
    680 -1;26945 -1;30548 -1;30609 -1;31049 -1;31122 -1;27754 -1;28411 -1;27926 -1;29077 -1;31444 \
    -1;31499 -1;31810 -1;31876 -1;33190 -1;33268 -1;33860 -1;33915 -1;34088 -1;34179 -1;34270 -1;3\
    4375 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06547 B07488.0;18421 B07488.1;18692 B07488.2;19486 B07488.3;19697 B07488.4;22778 B07488.5;2304\
    5 B07488.6;23302 B07488.7;23396 B07488.8;25806 B07488.9;25936 B07488.10;26680 B07488.11;26945 \
    B07488.12;30548 B07488.13;30609 B07488.14;31049 B07488.15;31122 B07488.16;27754 B07488.17;2841\
    1 B07488.18;27926 B07488.19;29077 B07488.20;31444 B07488.21;31499 B07488.97;31810 B07488.23;31\
    876 B07488.98;33190 B07488.25;33268 B07488.26;33860 B07488.27;33915 B07488.28;34088 B07488.29;\
    34179 B07488.30;34270 B07488.31;34375 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06543 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-411909) 33554432, degreeTerms% "06543 1;06\
    546 -1;18532 -1;18768 -1;19575 -1;19783 -1;22778 -1;23045 -1;23302 -1;23396 -1;26176 -1;26\
    344 -1;27029 -1;27159 -1;30548 -1;30609 -1;31049 -1;31122 -1;28511 -1;28632 -1;29174 -1;29\
    318 -1;31444 -1;31499 -1;31810 -1;31876 -1;33403 -1;33481 -1;33961 -1;34012 -1;34088 -1;34\
    179 -1;34270 -1;34375 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06546 B07488.0;18532 B07488.33;18768 B07488.34;19575 B07488.35;19783 B07488.36;22778 B074\
      88.5;23045 B07488.6;23302 B07488.7;23396 B07488.8;26176 B07488.37;26344 B07488.38;27029 \
      B07488.39;27159 B07488.40;30548 B07488.13;30609 B07488.14;31049 B07488.15;31122 B07488.1\
      6;28511 B07488.41;28632 B07488.42;29174 B07488.43;29318 B07488.44;31444 B07488.21;31499 \
      B07488.97;31810 B07488.23;31876 B07488.98;33403 B07488.45;33481 B07488.46;33961 B07488.4\
      7;34012 B07488.48;34088 B07488.29;34179 B07488.30;34270 B07488.31;34375 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06543 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1385637) 67108864, degreeTerms% "06543 1;0\
    6545 -1;21866 -1;22280 -1;24251 -1;24388 -1;25806 -1;25936 -1;26680 -1;26945 -1;26176 -1;2\
    6344 -1;27029 -1;27159 -1;30548 -1;30609 -1;31049 -1;31122 -1;32236 -1;32302 -1;32737 -1;3\
    2815 -1;33190 -1;33268 -1;33860 -1;33915 -1;33403 -1;33481 -1;33961 -1;34012 -1;34088 -1;3\
    4179 -1;34270 -1;34375 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06545 B07488.0;21866 B07488.49;22280 B07488.50;24251 B07488.51;24388 B07488.52;25806 B07488.9;\
    25936 B07488.10;26680 B07488.11;26945 B07488.12;26176 B07488.37;26344 B07488.38;27029 B07488.3\
    9;27159 B07488.40;30548 B07488.13;30609 B07488.14;31049 B07488.15;31122 B07488.16;32236 B07488\
    .53;32302 B07488.54;32737 B07488.55;32815 B07488.56;33190 B07488.25;33268 B07488.26;33860 B074\
    88.27;33915 B07488.28;33403 B07488.45;33481 B07488.46;33961 B07488.47;34012 B07488.48;34088 B0\
    7488.29;34179 B07488.30;34270 B07488.31;34375 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06543 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1175541) 67108864, degreeTerms% "06543 1;0\
    6544 -1;24752 -1;25222 -1;24981 -1;25425 -1;27754 -1;28411 -1;27926 -1;29077 -1;28511 -1;2\
    8632 -1;29174 -1;29318 -1;31444 -1;31499 -1;31810 -1;31876 -1;32236 -1;32302 -1;32737 -1;3\
    2815 -1;33190 -1;33268 -1;33860 -1;33915 -1;33403 -1;33481 -1;33961 -1;34012 -1;34088 -1;3\
    4179 -1;34270 -1;34375 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06544 B07488.0;24752 B07488.57;25222 B07488.58;24981 B07488.59;25425 B07488.60;27754 B074\
      88.17;28411 B07488.18;27926 B07488.19;29077 B07488.20;28511 B07488.41;28632 B07488.42;29\
      174 B07488.43;29318 B07488.44;31444 B07488.21;31499 B07488.97;31810 B07488.23;31876 B074\
      88.98;32236 B07488.53;32302 B07488.54;32737 B07488.55;32815 B07488.56;33190 B07488.25;33\
      268 B07488.26;33860 B07488.27;33915 B07488.28;33403 B07488.45;33481 B07488.46;33961 B074\
      88.47;34012 B07488.48;34088 B07488.29;34179 B07488.30;34270 B07488.31;34375 B07488.32"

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

end EN.Certificate.ReplayDegreeRows.Rows07520
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07536


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06550 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-425613) 16777216, degreeTerms% "06550 1;06556 -\
    1;16600 -1;17375 -1;18696 -1;19698 -1;18770 -1;19784 -1;23048 -1;23397 -1;22305 -1;24390 -1;25\
    940 -1;26947 -1;26354 -1;27160 -1;30610 -1;31123 -1;25201 -1;25416 -1;28397 -1;29066 -1;28618 \
    -1;29302 -1;31491 -1;31867 -1;32303 -1;32816 -1;33269 -1;33916 -1;33482 -1;34013 -1;34180 -1;3\
    4376 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06556 B07488.0;16600 B07488.93;17375 B07488.94;18696 B07488.115;19698 B07488.4;18770 B074\
      88.34;19784 B07488.36;23048 B07488.6;23397 B07488.8;22305 B07488.50;24390 B07488.52;2594\
      0 B07488.116;26947 B07488.12;26354 B07488.38;27160 B07488.40;30610 B07488.14;31123 B0748\
      8.16;25201 B07488.58;25416 B07488.60;28397 B07488.18;29066 B07488.20;28618 B07488.42;293\
      02 B07488.44;31491 B07488.22;31867 B07488.24;32303 B07488.54;32816 B07488.56;33269 B0748\
      8.26;33916 B07488.28;33482 B07488.46;34013 B07488.48;34180 B07488.30;34376 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06550 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1314841) 67108864, degreeTerms% "06550 1;06\
    555 -1;17011 -1;17375 -1;19487 -1;19698 -1;19577 -1;19784 -1;23304 -1;23397 -1;24252 -1;24\
    390 -1;26682 -1;26947 -1;27031 -1;27160 -1;31050 -1;31123 -1;24976 -1;25416 -1;27919 -1;29\
    066 -1;29158 -1;29302 -1;31792 -1;31867 -1;32738 -1;32816 -1;33861 -1;33916 -1;33962 -1;34\
    013 -1;34271 -1;34376 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06555 B07488.0;17011 B07488.99;17375 B07488.94;19487 B07488.3;19698 B07488.4;19577 B07488.35;1\
    9784 B07488.36;23304 B07488.7;23397 B07488.8;24252 B07488.117;24390 B07488.52;26682 B07488.11;\
    26947 B07488.12;27031 B07488.39;27160 B07488.40;31050 B07488.15;31123 B07488.16;24976 B07488.5\
    9;25416 B07488.60;27919 B07488.19;29066 B07488.20;29158 B07488.43;29302 B07488.44;31792 B07488\
    .23;31867 B07488.24;32738 B07488.55;32816 B07488.56;33861 B07488.27;33916 B07488.28;33962 B074\
    88.47;34013 B07488.48;34271 B07488.31;34376 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06550 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1451981) 67108864, degreeTerms% "06550 1;06\
    554 -1;18425 -1;18696 -1;19487 -1;19698 -1;22781 -1;23048 -1;23304 -1;23397 -1;25810 -1;25\
    940 -1;26682 -1;26947 -1;30549 -1;30610 -1;31050 -1;31123 -1;27748 -1;28397 -1;27919 -1;29\
    066 -1;31428 -1;31491 -1;31792 -1;31867 -1;33191 -1;33269 -1;33861 -1;33916 -1;34089 -1;34\
    180 -1;34271 -1;34376 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06554 B07488.0;18425 B07488.1;18696 B07488.115;19487 B07488.3;19698 B07488.4;22781 B07488\
      .5;23048 B07488.6;23304 B07488.7;23397 B07488.8;25810 B07488.9;25940 B07488.116;26682 B0\
      7488.11;26947 B07488.12;30549 B07488.13;30610 B07488.14;31050 B07488.15;31123 B07488.16;\
      27748 B07488.17;28397 B07488.18;27919 B07488.19;29066 B07488.20;31428 B07488.21;31491 B0\
      7488.22;31792 B07488.23;31867 B07488.24;33191 B07488.25;33269 B07488.26;33861 B07488.27;\
      33916 B07488.28;34089 B07488.29;34180 B07488.30;34271 B07488.31;34376 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06550 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1425369) 67108864, degreeTerms% "06550 1;06\
    553 -1;18536 -1;18770 -1;19577 -1;19784 -1;22781 -1;23048 -1;23304 -1;23397 -1;26188 -1;26\
    354 -1;27031 -1;27160 -1;30549 -1;30610 -1;31050 -1;31123 -1;28497 -1;28618 -1;29158 -1;29\
    302 -1;31428 -1;31491 -1;31792 -1;31867 -1;33404 -1;33482 -1;33962 -1;34013 -1;34089 -1;34\
    180 -1;34271 -1;34376 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06553 B07488.0;18536 B07488.33;18770 B07488.34;19577 B07488.35;19784 B07488.36;22781 B074\
      88.5;23048 B07488.6;23304 B07488.7;23397 B07488.8;26188 B07488.37;26354 B07488.38;27031 \
      B07488.39;27160 B07488.40;30549 B07488.13;30610 B07488.14;31050 B07488.15;31123 B07488.1\
      6;28497 B07488.41;28618 B07488.42;29158 B07488.43;29302 B07488.44;31428 B07488.21;31491 \
      B07488.22;31792 B07488.23;31867 B07488.24;33404 B07488.45;33482 B07488.46;33962 B07488.4\
      7;34013 B07488.48;34089 B07488.29;34180 B07488.30;34271 B07488.31;34376 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06550 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1038547) 67108864, degreeTerms% "06550 1;06\
    552 -1;21882 -1;22305 -1;24252 -1;24390 -1;25810 -1;25940 -1;26682 -1;26947 -1;26188 -1;26\
    354 -1;27031 -1;27160 -1;30549 -1;30610 -1;31050 -1;31123 -1;32237 -1;32303 -1;32738 -1;32\
    816 -1;33191 -1;33269 -1;33861 -1;33916 -1;33404 -1;33482 -1;33962 -1;34013 -1;34089 -1;34\
    180 -1;34271 -1;34376 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06552 B07488.0;21882 B07488.49;22305 B07488.50;24252 B07488.117;24390 B07488.52;25810 B07\
      488.9;25940 B07488.116;26682 B07488.11;26947 B07488.12;26188 B07488.37;26354 B07488.38;2\
      7031 B07488.39;27160 B07488.40;30549 B07488.13;30610 B07488.14;31050 B07488.15;31123 B07\
      488.16;32237 B07488.53;32303 B07488.54;32738 B07488.55;32816 B07488.56;33191 B07488.25;3\
      3269 B07488.26;33861 B07488.27;33916 B07488.28;33404 B07488.45;33482 B07488.46;33962 B07\
      488.47;34013 B07488.48;34089 B07488.29;34180 B07488.30;34271 B07488.31;34376 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06550 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1175711) 67108864, degreeTerms% "06550 1;06\
    551 -1;24741 -1;25201 -1;24976 -1;25416 -1;27748 -1;28397 -1;27919 -1;29066 -1;28497 -1;28\
    618 -1;29158 -1;29302 -1;31428 -1;31491 -1;31792 -1;31867 -1;32237 -1;32303 -1;32738 -1;32\
    816 -1;33191 -1;33269 -1;33861 -1;33916 -1;33404 -1;33482 -1;33962 -1;34013 -1;34089 -1;34\
    180 -1;34271 -1;34376 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06551 B07488.0;24741 B07488.57;25201 B07488.58;24976 B07488.59;25416 B07488.60;27748 B074\
      88.17;28397 B07488.18;27919 B07488.19;29066 B07488.20;28497 B07488.41;28618 B07488.42;29\
      158 B07488.43;29302 B07488.44;31428 B07488.21;31491 B07488.22;31792 B07488.23;31867 B074\
      88.24;32237 B07488.53;32303 B07488.54;32738 B07488.55;32816 B07488.56;33191 B07488.25;33\
      269 B07488.26;33861 B07488.27;33916 B07488.28;33404 B07488.45;33482 B07488.46;33962 B074\
      88.47;34013 B07488.48;34089 B07488.29;34180 B07488.30;34271 B07488.31;34376 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06557 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (56349) 16777216, degreeTerms% "06557 1;0656\
    3 -1;16602 -1;17376 -1;18697 -1;19699 -1;18772 -1;19786 -1;23049 -1;23398 -1;22308 -1;2439\
    1 -1;25941 -1;26948 -1;26357 -1;27163 -1;30611 -1;31125 -1;25205 -1;25404 -1;28399 -1;2905\
    2 -1;28621 -1;29306 -1;31493 -1;31870 -1;32306 -1;32820 -1;33273 -1;33918 -1;33487 -1;3401\
    6 -1;34181 -1;34377 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06563 B07488.0;16602 B07488.93;17376 B07488.94;18697 B07488.115;19699 B07488.4;18772 B074\
      88.34;19786 B07488.36;23049 B07488.6;23398 B07488.8;22308 B07488.50;24391 B07488.52;2594\
      1 B07488.116;26948 B07488.12;26357 B07488.38;27163 B07488.40;30611 B07488.14;31125 B0748\
      8.16;25205 B07488.58;25404 B07488.95;28399 B07488.18;29052 B07488.96;28621 B07488.42;293\
      06 B07488.44;31493 B07488.22;31870 B07488.24;32306 B07488.54;32820 B07488.56;33273 B0748\
      8.26;33918 B07488.28;33487 B07488.46;34016 B07488.48;34181 B07488.30;34377 B07488.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06557 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-438107) 33554432, degreeTerms% "06557 1;06562 -\
    1;16984 -1;17376 -1;19488 -1;19699 -1;19579 -1;19786 -1;23305 -1;23398 -1;24253 -1;24391 -1;26\
    683 -1;26948 -1;27033 -1;27163 -1;31052 -1;31125 -1;24946 -1;25404 -1;27884 -1;29052 -1;29162 \
    -1;29306 -1;31795 -1;31870 -1;32742 -1;32820 -1;33863 -1;33918 -1;33965 -1;34016 -1;34272 -1;3\
    4377 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06562 B07488.0;16984 B07488.99;17376 B07488.94;19488 B07488.3;19699 B07488.4;19579 B07488.35;1\
    9786 B07488.36;23305 B07488.7;23398 B07488.8;24253 B07488.117;24391 B07488.52;26683 B07488.11;\
    26948 B07488.12;27033 B07488.118;27163 B07488.40;31052 B07488.15;31125 B07488.16;24946 B07488.\
    59;25404 B07488.95;27884 B07488.19;29052 B07488.96;29162 B07488.43;29306 B07488.44;31795 B0748\
    8.23;31870 B07488.24;32742 B07488.55;32820 B07488.56;33863 B07488.27;33918 B07488.28;33965 B07\
    488.47;34016 B07488.48;34272 B07488.31;34377 B07488.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06557 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (37677) 8388608, degreeTerms% "06557 1;06561 \
    -1;18416 -1;18697 -1;19488 -1;19699 -1;22782 -1;23049 -1;23305 -1;23398 -1;25811 -1;25941 \
    -1;26683 -1;26948 -1;30550 -1;30611 -1;31052 -1;31125 -1;27733 -1;28399 -1;27884 -1;29052 \
    -1;31430 -1;31493 -1;31795 -1;31870 -1;33195 -1;33273 -1;33863 -1;33918 -1;34090 -1;34181 \
    -1;34272 -1;34377 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06561 B07488.0;18416 B07488.100;18697 B07488.115;19488 B07488.3;19699 B07488.4;22782 B07488.5;\
    23049 B07488.6;23305 B07488.7;23398 B07488.8;25811 B07488.9;25941 B07488.116;26683 B07488.11;2\
    6948 B07488.12;30550 B07488.13;30611 B07488.14;31052 B07488.15;31125 B07488.16;27733 B07488.10\
    1;28399 B07488.18;27884 B07488.19;29052 B07488.96;31430 B07488.21;31493 B07488.22;31795 B07488\
    .23;31870 B07488.24;33195 B07488.25;33273 B07488.26;33863 B07488.27;33918 B07488.28;34090 B074\
    88.29;34181 B07488.30;34272 B07488.31;34377 B07488.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06557 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (50407) 67108864, degreeTerms% "06557 1;0656\
    0 -1;18540 -1;18772 -1;19579 -1;19786 -1;22782 -1;23049 -1;23305 -1;23398 -1;26193 -1;2635\
    7 -1;27033 -1;27163 -1;30550 -1;30611 -1;31052 -1;31125 -1;28500 -1;28621 -1;29162 -1;2930\
    6 -1;31430 -1;31493 -1;31795 -1;31870 -1;33409 -1;33487 -1;33965 -1;34016 -1;34090 -1;3418\
    1 -1;34272 -1;34377 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06560 B07488.0;18540 B07488.33;18772 B07488.34;19579 B07488.35;19786 B07488.36;22782 B07488.5;\
    23049 B07488.6;23305 B07488.7;23398 B07488.8;26193 B07488.37;26357 B07488.38;27033 B07488.118;\
    27163 B07488.40;30550 B07488.13;30611 B07488.14;31052 B07488.15;31125 B07488.16;28500 B07488.4\
    1;28621 B07488.42;29162 B07488.43;29306 B07488.44;31430 B07488.21;31493 B07488.22;31795 B07488\
    .23;31870 B07488.24;33409 B07488.45;33487 B07488.46;33965 B07488.47;34016 B07488.48;34090 B074\
    88.29;34181 B07488.30;34272 B07488.31;34377 B07488.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06557 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (264333) 33554432, degreeTerms% "06557 1;06559 -\
    1;21885 -1;22308 -1;24253 -1;24391 -1;25811 -1;25941 -1;26683 -1;26948 -1;26193 -1;26357 -1;27\
    033 -1;27163 -1;30550 -1;30611 -1;31052 -1;31125 -1;32240 -1;32306 -1;32742 -1;32820 -1;33195 \
    -1;33273 -1;33863 -1;33918 -1;33409 -1;33487 -1;33965 -1;34016 -1;34090 -1;34181 -1;34272 -1;3\
    4377 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06559 B07488.0;21885 B07488.49;22308 B07488.50;24253 B07488.117;24391 B07488.52;25811 B07\
      488.9;25941 B07488.116;26683 B07488.11;26948 B07488.12;26193 B07488.37;26357 B07488.38;2\
      7033 B07488.118;27163 B07488.40;30550 B07488.13;30611 B07488.14;31052 B07488.15;31125 B0\
      7488.16;32240 B07488.53;32306 B07488.54;32742 B07488.55;32820 B07488.56;33195 B07488.25;\
      33273 B07488.26;33863 B07488.27;33918 B07488.28;33409 B07488.45;33487 B07488.46;33965 B0\
      7488.47;34016 B07488.48;34090 B07488.29;34181 B07488.30;34272 B07488.31;34377 B07488.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06557 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (1155679) 67108864, degreeTerms% "06557 1;06\
    558 -1;24723 -1;25205 -1;24946 -1;25404 -1;27733 -1;28399 -1;27884 -1;29052 -1;28500 -1;28\
    621 -1;29162 -1;29306 -1;31430 -1;31493 -1;31795 -1;31870 -1;32240 -1;32306 -1;32742 -1;32\
    820 -1;33195 -1;33273 -1;33863 -1;33918 -1;33409 -1;33487 -1;33965 -1;34016 -1;34090 -1;34\
    181 -1;34272 -1;34377 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06558 B07488.0;24723 B07488.57;25205 B07488.58;24946 B07488.59;25404 B07488.95;27733 B07488.10\
    1;28399 B07488.18;27884 B07488.19;29052 B07488.96;28500 B07488.41;28621 B07488.42;29162 B07488\
    .43;29306 B07488.44;31430 B07488.21;31493 B07488.22;31795 B07488.23;31870 B07488.24;32240 B074\
    88.53;32306 B07488.54;32742 B07488.55;32820 B07488.56;33195 B07488.25;33273 B07488.26;33863 B0\
    7488.27;33918 B07488.28;33409 B07488.45;33487 B07488.46;33965 B07488.47;34016 B07488.48;34090 \
    B07488.29;34181 B07488.30;34272 B07488.31;34377 B07488.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06564 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1049659) 67108864, degreeTerms% "06564 1;0\
    6570 -1;16603 -1;17377 -1;18698 -1;19701 -1;18771 -1;19785 -1;23050 -1;23399 -1;22309 -1;2\
    4393 -1;25943 -1;26951 -1;26355 -1;27162 -1;30612 -1;31126 -1;25206 -1;25418 -1;28400 -1;2\
    9068 -1;28620 -1;29305 -1;31494 -1;31871 -1;32307 -1;32821 -1;33274 -1;33919 -1;33486 -1;3\
    4015 -1;34182 -1;34378 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06570 B07488.0;16603 B07488.93;17377 B07488.94;18698 B07488.115;19701 B07488.4;18771 B074\
      88.34;19785 B07488.36;23050 B07488.6;23399 B07488.8;22309 B07488.50;24393 B07488.52;2594\
      3 B07488.116;26951 B07488.12;26355 B07488.38;27162 B07488.40;30612 B07488.14;31126 B0748\
      8.16;25206 B07488.58;25418 B07488.60;28400 B07488.18;29068 B07488.20;28620 B07488.42;293\
      05 B07488.44;31494 B07488.22;31871 B07488.24;32307 B07488.54;32821 B07488.56;33274 B0748\
      8.26;33919 B07488.28;33486 B07488.46;34015 B07488.48;34182 B07488.30;34378 B07488.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06564 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-980229) 67108864, degreeTerms% "06564 1;06\
    569 -1;16991 -1;17377 -1;19489 -1;19701 -1;19578 -1;19785 -1;23306 -1;23399 -1;24254 -1;24\
    393 -1;26686 -1;26951 -1;27032 -1;27162 -1;31053 -1;31126 -1;24961 -1;25418 -1;27901 -1;29\
    068 -1;29161 -1;29305 -1;31796 -1;31871 -1;32743 -1;32821 -1;33864 -1;33919 -1;33964 -1;34\
    015 -1;34273 -1;34378 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06569 B07488.0;16991 B07488.99;17377 B07488.94;19489 B07488.3;19701 B07488.4;19578 B07488\
      .35;19785 B07488.36;23306 B07488.7;23399 B07488.8;24254 B07488.51;24393 B07488.52;26686 \
      B07488.11;26951 B07488.12;27032 B07488.39;27162 B07488.40;31053 B07488.15;31126 B07488.1\
      6;24961 B07488.59;25418 B07488.60;27901 B07488.19;29068 B07488.20;29161 B07488.43;29305 \
      B07488.44;31796 B07488.23;31871 B07488.24;32743 B07488.55;32821 B07488.56;33864 B07488.2\
      7;33919 B07488.28;33964 B07488.47;34015 B07488.48;34273 B07488.31;34378 B07488.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06564 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-150025) 67108864, degreeTerms% "06564 1;06\
    568 -1;18427 -1;18698 -1;19489 -1;19701 -1;22783 -1;23050 -1;23306 -1;23399 -1;25815 -1;25\
    943 -1;26686 -1;26951 -1;30551 -1;30612 -1;31053 -1;31126 -1;27739 -1;28400 -1;27901 -1;29\
    068 -1;31431 -1;31494 -1;31796 -1;31871 -1;33196 -1;33274 -1;33864 -1;33919 -1;34091 -1;34\
    182 -1;34273 -1;34378 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06568 B07488.0;18427 B07488.1;18698 B07488.115;19489 B07488.3;19701 B07488.4;22783 B07488\
      .5;23050 B07488.6;23306 B07488.7;23399 B07488.8;25815 B07488.9;25943 B07488.116;26686 B0\
      7488.11;26951 B07488.12;30551 B07488.13;30612 B07488.14;31053 B07488.15;31126 B07488.16;\
      27739 B07488.17;28400 B07488.18;27901 B07488.19;29068 B07488.20;31431 B07488.21;31494 B0\
      7488.22;31796 B07488.23;31871 B07488.24;33196 B07488.25;33274 B07488.26;33864 B07488.27;\
      33919 B07488.28;34091 B07488.29;34182 B07488.30;34273 B07488.31;34378 B07488.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06564 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (1713269) 67108864, degreeTerms% "06564 1;06\
    567 -1;18537 -1;18771 -1;19578 -1;19785 -1;22783 -1;23050 -1;23306 -1;23399 -1;26189 -1;26\
    355 -1;27032 -1;27162 -1;30551 -1;30612 -1;31053 -1;31126 -1;28499 -1;28620 -1;29161 -1;29\
    305 -1;31431 -1;31494 -1;31796 -1;31871 -1;33408 -1;33486 -1;33964 -1;34015 -1;34091 -1;34\
    182 -1;34273 -1;34378 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06567 B07488.0;18537 B07488.33;18771 B07488.34;19578 B07488.35;19785 B07488.36;22783 B074\
      88.5;23050 B07488.6;23306 B07488.7;23399 B07488.8;26189 B07488.37;26355 B07488.38;27032 \
      B07488.39;27162 B07488.40;30551 B07488.13;30612 B07488.14;31053 B07488.15;31126 B07488.1\
      6;28499 B07488.41;28620 B07488.42;29161 B07488.43;29305 B07488.44;31431 B07488.21;31494 \
      B07488.22;31796 B07488.23;31871 B07488.24;33408 B07488.45;33486 B07488.46;33964 B07488.4\
      7;34015 B07488.48;34091 B07488.29;34182 B07488.30;34273 B07488.31;34378 B07488.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07536
end
end

/- ENReplay.Batches.Degree.B0118 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows07552


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06564 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-16831) 16777216, degreeTerms% "06564 1;0656\
    6 -1;21886 -1;22309 -1;24254 -1;24393 -1;25815 -1;25943 -1;26686 -1;26951 -1;26189 -1;2635\
    5 -1;27032 -1;27162 -1;30551 -1;30612 -1;31053 -1;31126 -1;32241 -1;32307 -1;32743 -1;3282\
    1 -1;33196 -1;33274 -1;33864 -1;33919 -1;33408 -1;33486 -1;33964 -1;34015 -1;34091 -1;3418\
    2 -1;34273 -1;34378 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06566 B07488.0;21886 B07488.49;22309 B07488.50;24254 B07488.51;24393 B07488.52;25815 B07488.9;\
    25943 B07488.116;26686 B07488.11;26951 B07488.12;26189 B07488.37;26355 B07488.38;27032 B07488.\
    39;27162 B07488.40;30551 B07488.13;30612 B07488.14;31053 B07488.15;31126 B07488.16;32241 B0748\
    8.53;32307 B07488.54;32743 B07488.55;32821 B07488.56;33196 B07488.25;33274 B07488.26;33864 B07\
    488.27;33919 B07488.28;33408 B07488.45;33486 B07488.46;33964 B07488.47;34015 B07488.48;34091 B\
    07488.29;34182 B07488.30;34273 B07488.31;34378 B07488.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06564 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (1485) 524288, degreeTerms% "06564 1;06565 -1;247\
    30 -1;25206 -1;24961 -1;25418 -1;27739 -1;28400 -1;27901 -1;29068 -1;28499 -1;28620 -1;29161 -\
    1;29305 -1;31431 -1;31494 -1;31796 -1;31871 -1;32241 -1;32307 -1;32743 -1;32821 -1;33196 -1;33\
    274 -1;33864 -1;33919 -1;33408 -1;33486 -1;33964 -1;34015 -1;34091 -1;34182 -1;34273 -1;34378 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06565 B07488.0;24730 B07488.57;25206 B07488.58;24961 B07488.59;25418 B07488.60;27739 B074\
      88.17;28400 B07488.18;27901 B07488.19;29068 B07488.20;28499 B07488.41;28620 B07488.42;29\
      161 B07488.43;29305 B07488.44;31431 B07488.21;31494 B07488.22;31796 B07488.23;31871 B074\
      88.24;32241 B07488.53;32307 B07488.54;32743 B07488.55;32821 B07488.56;33196 B07488.25;33\
      274 B07488.26;33864 B07488.27;33919 B07488.28;33408 B07488.45;33486 B07488.46;33964 B074\
      88.47;34015 B07488.48;34091 B07488.29;34182 B07488.30;34273 B07488.31;34378 B07488.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06571 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1280869) 33554432, degreeTerms% "06571 1;06\
    577 -1;16604 -1;17378 -1;18699 -1;19702 -1;18773 -1;19787 -1;23051 -1;23400 -1;22306 -1;24\
    392 -1;25942 -1;26950 -1;26356 -1;27164 -1;30613 -1;31127 -1;25207 -1;25419 -1;28401 -1;29\
    069 -1;28622 -1;29307 -1;31495 -1;31872 -1;32308 -1;32822 -1;33275 -1;33920 -1;33488 -1;34\
    017 -1;34183 -1;34379 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06577 B07488.0;16604 B07488.93;17378 B07488.94;18699 B07488.115;19702 B07488.4;18773 B074\
      88.34;19787 B07488.36;23051 B07488.6;23400 B07488.8;22306 B07488.50;24392 B07488.52;2594\
      2 B07488.116;26950 B07488.12;26356 B07488.38;27164 B07488.40;30613 B07488.14;31127 B0748\
      8.16;25207 B07488.58;25419 B07488.60;28401 B07488.18;29069 B07488.20;28622 B07488.42;293\
      07 B07488.44;31495 B07488.22;31872 B07488.24;32308 B07488.54;32822 B07488.56;33275 B0748\
      8.26;33920 B07488.28;33488 B07488.46;34017 B07488.48;34183 B07488.30;34379 B07488.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06571 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-231301) 16777216, degreeTerms% "06571 1;06576 -\
    1;16997 -1;17378 -1;19490 -1;19702 -1;19581 -1;19787 -1;23307 -1;23400 -1;24253 -1;24392 -1;26\
    685 -1;26950 -1;27033 -1;27164 -1;31054 -1;31127 -1;24967 -1;25419 -1;27908 -1;29069 -1;29163 \
    -1;29307 -1;31797 -1;31872 -1;32744 -1;32822 -1;33865 -1;33920 -1;33966 -1;34017 -1;34274 -1;3\
    4379 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06576 B07488.0;16997 B07488.99;17378 B07488.94;19490 B07488.3;19702 B07488.4;19581 B07488\
      .35;19787 B07488.36;23307 B07488.7;23400 B07488.8;24253 B07488.51;24392 B07488.52;26685 \
      B07488.11;26950 B07488.12;27033 B07488.39;27164 B07488.40;31054 B07488.15;31127 B07488.1\
      6;24967 B07488.59;25419 B07488.60;27908 B07488.19;29069 B07488.20;29163 B07488.43;29307 \
      B07488.44;31797 B07488.23;31872 B07488.24;32744 B07488.55;32822 B07488.56;33865 B07488.2\
      7;33920 B07488.28;33966 B07488.47;34017 B07488.48;34274 B07488.31;34379 B07488.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06571 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-421105) 33554432, degreeTerms% "06571 1;06575 -\
    1;18428 -1;18699 -1;19490 -1;19702 -1;22784 -1;23051 -1;23307 -1;23400 -1;25814 -1;25942 -1;26\
    685 -1;26950 -1;30552 -1;30613 -1;31054 -1;31127 -1;27741 -1;28401 -1;27908 -1;29069 -1;31432 \
    -1;31495 -1;31797 -1;31872 -1;33197 -1;33275 -1;33865 -1;33920 -1;34092 -1;34183 -1;34274 -1;3\
    4379 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06575 B07488.0;18428 B07488.1;18699 B07488.115;19490 B07488.3;19702 B07488.4;22784 B07488.5;23\
    051 B07488.6;23307 B07488.7;23400 B07488.8;25814 B07488.9;25942 B07488.116;26685 B07488.11;269\
    50 B07488.12;30552 B07488.13;30613 B07488.14;31054 B07488.15;31127 B07488.16;27741 B07488.101;\
    28401 B07488.18;27908 B07488.19;29069 B07488.20;31432 B07488.21;31495 B07488.22;31797 B07488.2\
    3;31872 B07488.24;33197 B07488.25;33275 B07488.26;33865 B07488.27;33920 B07488.28;34092 B07488\
    .29;34183 B07488.30;34274 B07488.31;34379 B07488.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06571 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-2383357) 67108864, degreeTerms% "06571 1;06\
    574 -1;18541 -1;18773 -1;19581 -1;19787 -1;22784 -1;23051 -1;23307 -1;23400 -1;26192 -1;26\
    356 -1;27033 -1;27164 -1;30552 -1;30613 -1;31054 -1;31127 -1;28501 -1;28622 -1;29163 -1;29\
    307 -1;31432 -1;31495 -1;31797 -1;31872 -1;33410 -1;33488 -1;33966 -1;34017 -1;34092 -1;34\
    183 -1;34274 -1;34379 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06574 B07488.0;18541 B07488.33;18773 B07488.34;19581 B07488.35;19787 B07488.36;22784 B074\
      88.5;23051 B07488.6;23307 B07488.7;23400 B07488.8;26192 B07488.37;26356 B07488.38;27033 \
      B07488.39;27164 B07488.40;30552 B07488.13;30613 B07488.14;31054 B07488.15;31127 B07488.1\
      6;28501 B07488.41;28622 B07488.42;29163 B07488.43;29307 B07488.44;31432 B07488.21;31495 \
      B07488.22;31797 B07488.23;31872 B07488.24;33410 B07488.45;33488 B07488.46;33966 B07488.4\
      7;34017 B07488.48;34092 B07488.29;34183 B07488.30;34274 B07488.31;34379 B07488.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06571 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-680109) 67108864, degreeTerms% "06571 1;06573 -\
    1;21883 -1;22306 -1;24253 -1;24392 -1;25814 -1;25942 -1;26685 -1;26950 -1;26192 -1;26356 -1;27\
    033 -1;27164 -1;30552 -1;30613 -1;31054 -1;31127 -1;32242 -1;32308 -1;32744 -1;32822 -1;33197 \
    -1;33275 -1;33865 -1;33920 -1;33410 -1;33488 -1;33966 -1;34017 -1;34092 -1;34183 -1;34274 -1;3\
    4379 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06573 B07488.0;21883 B07488.49;22306 B07488.50;24253 B07488.51;24392 B07488.52;25814 B07488.9;\
    25942 B07488.116;26685 B07488.11;26950 B07488.12;26192 B07488.37;26356 B07488.38;27033 B07488.\
    39;27164 B07488.40;30552 B07488.13;30613 B07488.14;31054 B07488.15;31127 B07488.16;32242 B0748\
    8.53;32308 B07488.54;32744 B07488.55;32822 B07488.56;33197 B07488.25;33275 B07488.26;33865 B07\
    488.27;33920 B07488.28;33410 B07488.45;33488 B07488.46;33966 B07488.47;34017 B07488.48;34092 B\
    07488.29;34183 B07488.30;34274 B07488.31;34379 B07488.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06571 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2295257) 67108864, degreeTerms% "06571 1;06\
    572 -1;24736 -1;25207 -1;24967 -1;25419 -1;27741 -1;28401 -1;27908 -1;29069 -1;28501 -1;28\
    622 -1;29163 -1;29307 -1;31432 -1;31495 -1;31797 -1;31872 -1;32242 -1;32308 -1;32744 -1;32\
    822 -1;33197 -1;33275 -1;33865 -1;33920 -1;33410 -1;33488 -1;33966 -1;34017 -1;34092 -1;34\
    183 -1;34274 -1;34379 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06572 B07488.0;24736 B07488.57;25207 B07488.58;24967 B07488.59;25419 B07488.60;27741 B07488.10\
    1;28401 B07488.18;27908 B07488.19;29069 B07488.20;28501 B07488.41;28622 B07488.42;29163 B07488\
    .43;29307 B07488.44;31432 B07488.21;31495 B07488.22;31797 B07488.23;31872 B07488.24;32242 B074\
    88.53;32308 B07488.54;32744 B07488.55;32822 B07488.56;33197 B07488.25;33275 B07488.26;33865 B0\
    7488.27;33920 B07488.28;33410 B07488.45;33488 B07488.46;33966 B07488.47;34017 B07488.48;34092 \
    B07488.29;34183 B07488.30;34274 B07488.31;34379 B07488.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06578 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-3934809) 67108864, degreeTerms% "06578 1;06\
    584 -1;16605 -1;17379 -1;18698 -1;19704 -1;18774 -1;19788 -1;23052 -1;23402 -1;22310 -1;24\
    394 -1;25943 -1;26953 -1;26359 -1;27167 -1;30614 -1;31128 -1;25209 -1;25421 -1;28404 -1;29\
    072 -1;28625 -1;29310 -1;31499 -1;31876 -1;32309 -1;32823 -1;33276 -1;33921 -1;33489 -1;34\
    018 -1;34184 -1;34380 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06584 B07488.0;16605 B07488.93;17379 B07488.94;18698 B07488.2;19704 B07488.4;18774 B07488\
      .34;19788 B07488.36;23052 B07488.6;23402 B07488.8;22310 B07488.50;24394 B07488.52;25943 \
      B07488.10;26953 B07488.12;26359 B07488.38;27167 B07488.40;30614 B07488.14;31128 B07488.1\
      6;25209 B07488.58;25421 B07488.60;28404 B07488.18;29072 B07488.20;28625 B07488.42;29310 \
      B07488.44;31499 B07488.22;31876 B07488.24;32309 B07488.54;32823 B07488.56;33276 B07488.2\
      6;33921 B07488.28;33489 B07488.46;34018 B07488.48;34184 B07488.30;34380 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06578 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-3894801) 67108864, degreeTerms% "06578 1;06\
    583 -1;17012 -1;17379 -1;19491 -1;19704 -1;19582 -1;19788 -1;23308 -1;23402 -1;24255 -1;24\
    394 -1;26688 -1;26953 -1;27035 -1;27167 -1;31058 -1;31128 -1;24978 -1;25421 -1;27922 -1;29\
    072 -1;29166 -1;29310 -1;31801 -1;31876 -1;32745 -1;32823 -1;33866 -1;33921 -1;33967 -1;34\
    018 -1;34275 -1;34380 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06583 B07488.0;17012 B07488.99;17379 B07488.94;19491 B07488.3;19704 B07488.4;19582 B07488.35;1\
    9788 B07488.36;23308 B07488.7;23402 B07488.8;24255 B07488.117;24394 B07488.52;26688 B07488.11;\
    26953 B07488.12;27035 B07488.39;27167 B07488.40;31058 B07488.15;31128 B07488.16;24978 B07488.5\
    9;25421 B07488.60;27922 B07488.19;29072 B07488.20;29166 B07488.43;29310 B07488.44;31801 B07488\
    .23;31876 B07488.24;32745 B07488.55;32823 B07488.56;33866 B07488.27;33921 B07488.28;33967 B074\
    88.47;34018 B07488.48;34275 B07488.31;34380 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06578 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (475805) 16777216, degreeTerms% "06578 1;06582 -\
    1;18422 -1;18698 -1;19491 -1;19704 -1;22785 -1;23052 -1;23308 -1;23402 -1;25813 -1;25943 -1;26\
    688 -1;26953 -1;30556 -1;30614 -1;31058 -1;31128 -1;27751 -1;28404 -1;27922 -1;29072 -1;31436 \
    -1;31499 -1;31801 -1;31876 -1;33198 -1;33276 -1;33866 -1;33921 -1;34093 -1;34184 -1;34275 -1;3\
    4380 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06582 B07488.0;18422 B07488.100;18698 B07488.2;19491 B07488.3;19704 B07488.4;22785 B07488.5;23\
    052 B07488.6;23308 B07488.7;23402 B07488.8;25813 B07488.9;25943 B07488.10;26688 B07488.11;2695\
    3 B07488.12;30556 B07488.13;30614 B07488.14;31058 B07488.15;31128 B07488.16;27751 B07488.17;28\
    404 B07488.18;27922 B07488.19;29072 B07488.20;31436 B07488.21;31499 B07488.22;31801 B07488.23;\
    31876 B07488.24;33198 B07488.25;33276 B07488.26;33866 B07488.27;33921 B07488.28;34093 B07488.2\
    9;34184 B07488.30;34275 B07488.31;34380 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06578 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-851253) 33554432, degreeTerms% "06578 1;06\
    581 -1;18538 -1;18774 -1;19582 -1;19788 -1;22785 -1;23052 -1;23308 -1;23402 -1;26191 -1;26\
    359 -1;27035 -1;27167 -1;30556 -1;30614 -1;31058 -1;31128 -1;28504 -1;28625 -1;29166 -1;29\
    310 -1;31436 -1;31499 -1;31801 -1;31876 -1;33411 -1;33489 -1;33967 -1;34018 -1;34093 -1;34\
    184 -1;34275 -1;34380 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06581 B07488.0;18538 B07488.33;18774 B07488.34;19582 B07488.35;19788 B07488.36;22785 B074\
      88.5;23052 B07488.6;23308 B07488.7;23402 B07488.8;26191 B07488.37;26359 B07488.38;27035 \
      B07488.39;27167 B07488.40;30556 B07488.13;30614 B07488.14;31058 B07488.15;31128 B07488.1\
      6;28504 B07488.41;28625 B07488.42;29166 B07488.43;29310 B07488.44;31436 B07488.21;31499 \
      B07488.22;31801 B07488.23;31876 B07488.24;33411 B07488.45;33489 B07488.46;33967 B07488.4\
      7;34018 B07488.48;34093 B07488.29;34184 B07488.30;34275 B07488.31;34380 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06578 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (331655) 67108864, degreeTerms% "06578 1;06580 -\
    1;21887 -1;22310 -1;24255 -1;24394 -1;25813 -1;25943 -1;26688 -1;26953 -1;26191 -1;26359 -1;27\
    035 -1;27167 -1;30556 -1;30614 -1;31058 -1;31128 -1;32243 -1;32309 -1;32745 -1;32823 -1;33198 \
    -1;33276 -1;33866 -1;33921 -1;33411 -1;33489 -1;33967 -1;34018 -1;34093 -1;34184 -1;34275 -1;3\
    4380 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06580 B07488.0;21887 B07488.49;22310 B07488.50;24255 B07488.117;24394 B07488.52;25813 B07\
      488.9;25943 B07488.10;26688 B07488.11;26953 B07488.12;26191 B07488.37;26359 B07488.38;27\
      035 B07488.39;27167 B07488.40;30556 B07488.13;30614 B07488.14;31058 B07488.15;31128 B074\
      88.16;32243 B07488.53;32309 B07488.54;32745 B07488.55;32823 B07488.56;33198 B07488.25;33\
      276 B07488.26;33866 B07488.27;33921 B07488.28;33411 B07488.45;33489 B07488.46;33967 B074\
      88.47;34018 B07488.48;34093 B07488.29;34184 B07488.30;34275 B07488.31;34380 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06578 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (312363) 33554432, degreeTerms% "06578 1;06579 -\
    1;24745 -1;25209 -1;24978 -1;25421 -1;27751 -1;28404 -1;27922 -1;29072 -1;28504 -1;28625 -1;29\
    166 -1;29310 -1;31436 -1;31499 -1;31801 -1;31876 -1;32243 -1;32309 -1;32745 -1;32823 -1;33198 \
    -1;33276 -1;33866 -1;33921 -1;33411 -1;33489 -1;33967 -1;34018 -1;34093 -1;34184 -1;34275 -1;3\
    4380 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06579 B07488.0;24745 B07488.57;25209 B07488.58;24978 B07488.59;25421 B07488.60;27751 B074\
      88.17;28404 B07488.18;27922 B07488.19;29072 B07488.20;28504 B07488.41;28625 B07488.42;29\
      166 B07488.43;29310 B07488.44;31436 B07488.21;31499 B07488.22;31801 B07488.23;31876 B074\
      88.24;32243 B07488.53;32309 B07488.54;32745 B07488.55;32823 B07488.56;33198 B07488.25;33\
      276 B07488.26;33866 B07488.27;33921 B07488.28;33411 B07488.45;33489 B07488.46;33967 B074\
      88.47;34018 B07488.48;34093 B07488.29;34184 B07488.30;34275 B07488.31;34380 B07488.32"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02791 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-78587) 16777216, degreeTerms% "02791 1;02794 -\
    1;06591 -1;07915 -1;10219 -1;10730 -1;10662 -1;11345 -1;13666 -1;14107 -1;12590 -1;13142 -1;13\
    626 -1;14054 -1;14785 -1;14959 -1;15129 -1;15291 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02794 B07488.61;06591 B07488.62;07915 B07488.63;10219 B07488.102;10730 B07488.65;12590 B07488.\
    66;13142 B07488.67;13626 B07488.103;14054 B07488.119;10662 B07488.70;11345 B07488.71;13666 B07\
    488.72;14107 B07488.73;14785 B07488.74;14959 B07488.75;15129 B07488.76;15291 B07488.77"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02791 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-382381) 67108864, degreeTerms% "02791 1;02803 \
    -1;05690 -1;07915 -1;07870 -1;10730 -1;10115 -1;11345 -1;13193 -1;14107 -1;10054 -1;13142 -1;1\
    1258 -1;14054 -1;14601 -1;14959 -1;14882 -1;15291 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02803 B07488.61;05690 B07488.78;07870 B07488.79;07915 B07488.63;10730 B07488.65;10054 B07488.8\
    0;11258 B07488.120;13142 B07488.67;14054 B07488.119;10115 B07488.107;13193 B07488.83;11345 B07\
    488.71;14107 B07488.73;14601 B07488.84;14882 B07488.85;14959 B07488.75;15291 B07488.77"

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

end EN.Certificate.ReplayDegreeRows.Rows07552
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07568


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02791 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-919275) 67108864, degreeTerms% "02791 1;02798 -\
    1;06407 -1;10219 -1;07870 -1;10730 -1;12648 -1;13666 -1;13193 -1;14107 -1;10414 -1;13626 -1;11\
    258 -1;14054 -1;14685 -1;15129 -1;14882 -1;15291 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02798 B07488.61;06407 B07488.86;07870 B07488.79;10219 B07488.102;10730 B07488.65;10414 B07488.\
    87;11258 B07488.120;13626 B07488.103;14054 B07488.119;12648 B07488.104;13193 B07488.83;13666 B\
    07488.72;14107 B07488.73;14685 B07488.89;14882 B07488.85;15129 B07488.76;15291 B07488.77"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02791 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-123297) 33554432, degreeTerms% "02791 1;02792 -\
    1;08842 -1;10662 -1;10115 -1;11345 -1;12648 -1;13666 -1;13193 -1;14107 -1;13601 -1;14785 -1;14\
    601 -1;14959 -1;14685 -1;15129 -1;14882 -1;15291 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02792 B07488.61;08842 B07488.90;10115 B07488.107;12648 B07488.104;13193 B07488.83;10662 B07488\
    .70;11345 B07488.71;13666 B07488.72;14107 B07488.73;13601 B07488.91;14601 B07488.84;14685 B074\
    88.89;14882 B07488.85;14785 B07488.74;14959 B07488.75;15129 B07488.76;15291 B07488.77"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02791 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1575939) 67108864, degreeTerms% "02791 1;02793 \
    -1;08806 -1;12590 -1;10054 -1;13142 -1;10414 -1;13626 -1;11258 -1;14054 -1;13601 -1;14785 -1;1\
    4601 -1;14959 -1;14685 -1;15129 -1;14882 -1;15291 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02793 B07488.61;08806 B07488.92;10054 B07488.80;10414 B07488.87;11258 B07488.120;12590 B07488.\
    66;13142 B07488.67;13626 B07488.103;14054 B07488.119;13601 B07488.91;14601 B07488.84;14685 B07\
    488.89;14882 B07488.85;14785 B07488.74;14959 B07488.75;15129 B07488.76;15291 B07488.77"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06585 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-8977) 1048576, degreeTerms% "06585 1;06591 \
    -1;16606 -1;17380 -1;18700 -1;19705 -1;18781 -1;19793 -1;23055 -1;23403 -1;22320 -1;24396 \
    -1;25945 -1;26955 -1;26372 -1;27181 -1;30615 -1;31134 -1;25223 -1;25398 -1;28412 -1;29046 \
    -1;28639 -1;29332 -1;31500 -1;31882 -1;32321 -1;32842 -1;33295 -1;33922 -1;33512 -1;34019 \
    -1;34185 -1;34381 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06591 B07488.0;16606 B07488.93;17380 B07488.94;18700 B07488.115;19705 B07488.4;18781 B074\
      88.34;19793 B07488.36;23055 B07488.6;23403 B07488.8;22320 B07488.50;24396 B07488.52;2594\
      5 B07488.116;26955 B07488.12;26372 B07488.38;27181 B07488.40;30615 B07488.14;31134 B0748\
      8.16;25223 B07488.58;25398 B07488.95;28412 B07488.18;29046 B07488.96;28639 B07488.42;293\
      32 B07488.44;31500 B07488.22;31882 B07488.24;32321 B07488.54;32842 B07488.56;33295 B0748\
      8.26;33922 B07488.28;33512 B07488.46;34019 B07488.121;34185 B07488.30;34381 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06585 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-226315) 33554432, degreeTerms% "06585 1;06590 -\
    1;16978 -1;17380 -1;19492 -1;19705 -1;19590 -1;19793 -1;23310 -1;23403 -1;24256 -1;24396 -1;26\
    690 -1;26955 -1;27043 -1;27181 -1;31067 -1;31134 -1;24941 -1;25398 -1;27879 -1;29046 -1;29188 \
    -1;29332 -1;31819 -1;31882 -1;32764 -1;32842 -1;33867 -1;33922 -1;33968 -1;34019 -1;34276 -1;3\
    4381 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06590 B07488.0;16978 B07488.99;17380 B07488.94;19492 B07488.3;19705 B07488.4;19590 B07488.35;1\
    9793 B07488.36;23310 B07488.7;23403 B07488.8;24256 B07488.117;24396 B07488.52;26690 B07488.11;\
    26955 B07488.12;27043 B07488.118;27181 B07488.40;31067 B07488.15;31134 B07488.16;24941 B07488.\
    59;25398 B07488.95;27879 B07488.19;29046 B07488.96;29188 B07488.43;29332 B07488.44;31819 B0748\
    8.23;31882 B07488.24;32764 B07488.55;32842 B07488.56;33867 B07488.27;33922 B07488.28;33968 B07\
    488.122;34019 B07488.121;34276 B07488.31;34381 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06585 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-523727) 67108864, degreeTerms% "06585 1;06589 -\
    1;18411 -1;18700 -1;19492 -1;19705 -1;22788 -1;23055 -1;23310 -1;23403 -1;25817 -1;25945 -1;26\
    690 -1;26955 -1;30557 -1;30615 -1;31067 -1;31134 -1;27726 -1;28412 -1;27879 -1;29046 -1;31445 \
    -1;31500 -1;31819 -1;31882 -1;33217 -1;33295 -1;33867 -1;33922 -1;34094 -1;34185 -1;34276 -1;3\
    4381 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06589 B07488.0;18411 B07488.100;18700 B07488.115;19492 B07488.3;19705 B07488.4;22788 B07488.5;\
    23055 B07488.6;23310 B07488.7;23403 B07488.8;25817 B07488.9;25945 B07488.116;26690 B07488.11;2\
    6955 B07488.12;30557 B07488.13;30615 B07488.14;31067 B07488.15;31134 B07488.16;27726 B07488.10\
    1;28412 B07488.18;27879 B07488.19;29046 B07488.96;31445 B07488.21;31500 B07488.22;31819 B07488\
    .23;31882 B07488.24;33217 B07488.25;33295 B07488.26;33867 B07488.27;33922 B07488.28;34094 B074\
    88.29;34185 B07488.30;34276 B07488.31;34381 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06585 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-177925) 33554432, degreeTerms% "06585 1;06588 -\
    1;18554 -1;18781 -1;19590 -1;19793 -1;22788 -1;23055 -1;23310 -1;23403 -1;26213 -1;26372 -1;27\
    043 -1;27181 -1;30557 -1;30615 -1;31067 -1;31134 -1;28518 -1;28639 -1;29188 -1;29332 -1;31445 \
    -1;31500 -1;31819 -1;31882 -1;33434 -1;33512 -1;33968 -1;34019 -1;34094 -1;34185 -1;34276 -1;3\
    4381 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06588 B07488.0;18554 B07488.33;18781 B07488.34;19590 B07488.35;19793 B07488.36;22788 B07488.5;\
    23055 B07488.6;23310 B07488.7;23403 B07488.8;26213 B07488.37;26372 B07488.38;27043 B07488.118;\
    27181 B07488.40;30557 B07488.13;30615 B07488.14;31067 B07488.15;31134 B07488.16;28518 B07488.4\
    1;28639 B07488.42;29188 B07488.43;29332 B07488.44;31445 B07488.21;31500 B07488.22;31819 B07488\
    .23;31882 B07488.24;33434 B07488.45;33512 B07488.46;33968 B07488.122;34019 B07488.121;34094 B0\
    7488.29;34185 B07488.30;34276 B07488.31;34381 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06585 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-7863) 33554432, degreeTerms% "06585 1;0658\
    7 -1;21897 -1;22320 -1;24256 -1;24396 -1;25817 -1;25945 -1;26690 -1;26955 -1;26213 -1;2637\
    2 -1;27043 -1;27181 -1;30557 -1;30615 -1;31067 -1;31134 -1;32255 -1;32321 -1;32764 -1;3284\
    2 -1;33217 -1;33295 -1;33867 -1;33922 -1;33434 -1;33512 -1;33968 -1;34019 -1;34094 -1;3418\
    5 -1;34276 -1;34381 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06587 B07488.0;21897 B07488.49;22320 B07488.50;24256 B07488.117;24396 B07488.52;25817 B07\
      488.9;25945 B07488.116;26690 B07488.11;26955 B07488.12;26213 B07488.37;26372 B07488.38;2\
      7043 B07488.118;27181 B07488.40;30557 B07488.13;30615 B07488.14;31067 B07488.15;31134 B0\
      7488.16;32255 B07488.53;32321 B07488.54;32764 B07488.55;32842 B07488.56;33217 B07488.25;\
      33295 B07488.26;33867 B07488.27;33922 B07488.28;33434 B07488.45;33512 B07488.46;33968 B0\
      7488.122;34019 B07488.121;34094 B07488.29;34185 B07488.30;34276 B07488.31;34381 B07488.3\
      2"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06585 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1379945) 67108864, degreeTerms% "06585 1;06\
    586 -1;24720 -1;25223 -1;24941 -1;25398 -1;27726 -1;28412 -1;27879 -1;29046 -1;28518 -1;28\
    639 -1;29188 -1;29332 -1;31445 -1;31500 -1;31819 -1;31882 -1;32255 -1;32321 -1;32764 -1;32\
    842 -1;33217 -1;33295 -1;33867 -1;33922 -1;33434 -1;33512 -1;33968 -1;34019 -1;34094 -1;34\
    185 -1;34276 -1;34381 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06586 B07488.0;24720 B07488.57;25223 B07488.58;24941 B07488.59;25398 B07488.95;27726 B07488.10\
    1;28412 B07488.18;27879 B07488.19;29046 B07488.96;28518 B07488.41;28639 B07488.42;29188 B07488\
    .43;29332 B07488.44;31445 B07488.21;31500 B07488.22;31819 B07488.23;31882 B07488.24;32255 B074\
    88.53;32321 B07488.54;32764 B07488.55;32842 B07488.56;33217 B07488.25;33295 B07488.26;33867 B0\
    7488.27;33922 B07488.28;33434 B07488.45;33512 B07488.46;33968 B07488.122;34019 B07488.121;3409\
    4 B07488.29;34185 B07488.30;34276 B07488.31;34381 B07488.32"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02846 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-618869) 16777216, degreeTerms% "02846 1;02849 -\
    1;06598 -1;07921 -1;10237 -1;10756 -1;10634 -1;11312 -1;13673 -1;14120 -1;12611 -1;13161 -1;13\
    646 -1;14073 -1;14732 -1;14965 -1;15148 -1;15310 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02849 B07488.61;06598 B07488.62;07921 B07488.63;10237 B07488.102;10756 B07488.65;12611 B07488.\
    66;13161 B07488.67;13646 B07488.103;14073 B07488.119;10634 B07488.70;11312 B07488.71;13673 B07\
    488.72;14120 B07488.73;14732 B07488.74;14965 B07488.75;15148 B07488.76;15310 B07488.77"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02846 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-34701) 16777216, degreeTerms% "02846 1;02858 -\
    1;05709 -1;07921 -1;07889 -1;10756 -1;10067 -1;11312 -1;13200 -1;14120 -1;10080 -1;13161 -1;11\
    277 -1;14073 -1;14611 -1;14965 -1;14908 -1;15310 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02858 B07488.61;05709 B07488.78;07889 B07488.79;07921 B07488.63;10756 B07488.65;10080 B07488.8\
    0;11277 B07488.120;13161 B07488.67;14073 B07488.119;10067 B07488.107;13200 B07488.83;11312 B07\
    488.71;14120 B07488.73;14611 B07488.84;14908 B07488.85;14965 B07488.75;15310 B07488.77"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02846 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (81289) 67108864, degreeTerms% "02846 1;0285\
    3 -1;06449 -1;10237 -1;07889 -1;10756 -1;12655 -1;13673 -1;13200 -1;14120 -1;10456 -1;1364\
    6 -1;11277 -1;14073 -1;14704 -1;15148 -1;14908 -1;15310 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02853 B07488.61;06449 B07488.86;07889 B07488.79;10237 B07488.102;10756 B07488.65;10456 B07488.\
    87;11277 B07488.120;13646 B07488.103;14073 B07488.119;12655 B07488.88;13200 B07488.83;13673 B0\
    7488.72;14120 B07488.73;14704 B07488.105;14908 B07488.85;15148 B07488.76;15310 B07488.77"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02846 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (75519) 16777216, degreeTerms% "02846 1;0284\
    7 -1;08688 -1;10634 -1;10067 -1;11312 -1;12655 -1;13673 -1;13200 -1;14120 -1;13508 -1;1473\
    2 -1;14611 -1;14965 -1;14704 -1;15148 -1;14908 -1;15310 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02847 B07488.61;08688 B07488.90;10067 B07488.107;12655 B07488.88;13200 B07488.83;10634 B07488.\
    70;11312 B07488.71;13673 B07488.72;14120 B07488.73;13508 B07488.123;14611 B07488.84;14704 B074\
    88.105;14908 B07488.85;14732 B07488.74;14965 B07488.75;15148 B07488.76;15310 B07488.77"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02846 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-5012911) 67108864, degreeTerms% "02846 1;0\
    2848 -1;08820 -1;12611 -1;10080 -1;13161 -1;10456 -1;13646 -1;11277 -1;14073 -1;13508 -1;1\
    4732 -1;14611 -1;14965 -1;14704 -1;15148 -1;14908 -1;15310 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02848 B07488.61;08820 B07488.92;10080 B07488.80;10456 B07488.87;11277 B07488.120;12611 B07488.\
    66;13161 B07488.67;13646 B07488.103;14073 B07488.119;13508 B07488.123;14611 B07488.84;14704 B0\
    7488.105;14908 B07488.85;14732 B07488.74;14965 B07488.75;15148 B07488.76;15310 B07488.77"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06592 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-409863) 33554432, degreeTerms% "06592 1;06\
    598 -1;16607 -1;17381 -1;18701 -1;19707 -1;18777 -1;19790 -1;23056 -1;23405 -1;22321 -1;24\
    398 -1;25947 -1;26958 -1;26363 -1;27176 -1;30616 -1;31135 -1;25224 -1;25400 -1;28413 -1;29\
    048 -1;28634 -1;29327 -1;31501 -1;31883 -1;32322 -1;32843 -1;33296 -1;33923 -1;33509 -1;34\
    020 -1;34186 -1;34382 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06598 B07488.0;16607 B07488.93;17381 B07488.94;18701 B07488.115;19707 B07488.4;18777 B074\
      88.34;19790 B07488.36;23056 B07488.6;23405 B07488.8;22321 B07488.50;24398 B07488.52;2594\
      7 B07488.116;26958 B07488.12;26363 B07488.38;27176 B07488.40;30616 B07488.14;31135 B0748\
      8.16;25224 B07488.58;25400 B07488.95;28413 B07488.18;29048 B07488.96;28634 B07488.42;293\
      27 B07488.44;31501 B07488.22;31883 B07488.24;32322 B07488.54;32843 B07488.56;33296 B0748\
      8.26;33923 B07488.28;33509 B07488.46;34020 B07488.48;34186 B07488.30;34382 B07488.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06592 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (565575) 67108864, degreeTerms% "06592 1;06597 -\
    1;16979 -1;17381 -1;19493 -1;19707 -1;19585 -1;19790 -1;23311 -1;23405 -1;24259 -1;24398 -1;26\
    693 -1;26958 -1;27039 -1;27176 -1;31068 -1;31135 -1;24943 -1;25400 -1;27881 -1;29048 -1;29183 \
    -1;29327 -1;31820 -1;31883 -1;32765 -1;32843 -1;33868 -1;33923 -1;33969 -1;34020 -1;34277 -1;3\
    4382 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06597 B07488.0;16979 B07488.99;17381 B07488.94;19493 B07488.3;19707 B07488.4;19585 B07488.35;1\
    9790 B07488.36;23311 B07488.7;23405 B07488.8;24259 B07488.117;24398 B07488.52;26693 B07488.11;\
    26958 B07488.12;27039 B07488.39;27176 B07488.40;31068 B07488.15;31135 B07488.16;24943 B07488.5\
    9;25400 B07488.95;27881 B07488.19;29048 B07488.96;29183 B07488.43;29327 B07488.44;31820 B07488\
    .23;31883 B07488.24;32765 B07488.55;32843 B07488.56;33868 B07488.27;33923 B07488.28;33969 B074\
    88.47;34020 B07488.48;34277 B07488.31;34382 B07488.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07568
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07584


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06592 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (59351) 67108864, degreeTerms% "06592 1;0659\
    6 -1;18418 -1;18701 -1;19493 -1;19707 -1;22789 -1;23056 -1;23311 -1;23405 -1;25821 -1;2594\
    7 -1;26693 -1;26958 -1;30558 -1;30616 -1;31068 -1;31135 -1;27729 -1;28413 -1;27881 -1;2904\
    8 -1;31446 -1;31501 -1;31820 -1;31883 -1;33218 -1;33296 -1;33868 -1;33923 -1;34095 -1;3418\
    6 -1;34277 -1;34382 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06596 B07488.0;18418 B07488.100;18701 B07488.115;19493 B07488.3;19707 B07488.4;22789 B07488.5;\
    23056 B07488.6;23311 B07488.7;23405 B07488.8;25821 B07488.9;25947 B07488.116;26693 B07488.11;2\
    6958 B07488.12;30558 B07488.13;30616 B07488.14;31068 B07488.15;31135 B07488.16;27729 B07488.10\
    1;28413 B07488.18;27881 B07488.19;29048 B07488.96;31446 B07488.21;31501 B07488.22;31820 B07488\
    .23;31883 B07488.24;33218 B07488.25;33296 B07488.26;33868 B07488.27;33923 B07488.28;34095 B074\
    88.29;34186 B07488.30;34277 B07488.31;34382 B07488.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06592 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-94383) 67108864, degreeTerms% "06592 1;0659\
    5 -1;18545 -1;18777 -1;19585 -1;19790 -1;22789 -1;23056 -1;23311 -1;23405 -1;26199 -1;2636\
    3 -1;27039 -1;27176 -1;30558 -1;30616 -1;31068 -1;31135 -1;28513 -1;28634 -1;29183 -1;2932\
    7 -1;31446 -1;31501 -1;31820 -1;31883 -1;33431 -1;33509 -1;33969 -1;34020 -1;34095 -1;3418\
    6 -1;34277 -1;34382 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06595 B07488.0;18545 B07488.33;18777 B07488.34;19585 B07488.35;19790 B07488.36;22789 B074\
      88.5;23056 B07488.6;23311 B07488.7;23405 B07488.8;26199 B07488.37;26363 B07488.38;27039 \
      B07488.39;27176 B07488.40;30558 B07488.13;30616 B07488.14;31068 B07488.15;31135 B07488.1\
      6;28513 B07488.41;28634 B07488.42;29183 B07488.43;29327 B07488.44;31446 B07488.21;31501 \
      B07488.22;31820 B07488.23;31883 B07488.24;33431 B07488.45;33509 B07488.46;33969 B07488.4\
      7;34020 B07488.48;34095 B07488.29;34186 B07488.30;34277 B07488.31;34382 B07488.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06592 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2107689) 67108864, degreeTerms% "06592 1;06\
    594 -1;21898 -1;22321 -1;24259 -1;24398 -1;25821 -1;25947 -1;26693 -1;26958 -1;26199 -1;26\
    363 -1;27039 -1;27176 -1;30558 -1;30616 -1;31068 -1;31135 -1;32256 -1;32322 -1;32765 -1;32\
    843 -1;33218 -1;33296 -1;33868 -1;33923 -1;33431 -1;33509 -1;33969 -1;34020 -1;34095 -1;34\
    186 -1;34277 -1;34382 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06594 B07488.0;21898 B07488.49;22321 B07488.50;24259 B07488.117;24398 B07488.52;25821 B07\
      488.9;25947 B07488.116;26693 B07488.11;26958 B07488.12;26199 B07488.37;26363 B07488.38;2\
      7039 B07488.39;27176 B07488.40;30558 B07488.13;30616 B07488.14;31068 B07488.15;31135 B07\
      488.16;32256 B07488.53;32322 B07488.54;32765 B07488.55;32843 B07488.56;33218 B07488.25;3\
      3296 B07488.26;33868 B07488.27;33923 B07488.28;33431 B07488.45;33509 B07488.46;33969 B07\
      488.47;34020 B07488.48;34095 B07488.29;34186 B07488.30;34277 B07488.31;34382 B07488.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06592 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (406595) 67108864, degreeTerms% "06592 1;0659\
    3 -1;24721 -1;25224 -1;24943 -1;25400 -1;27729 -1;28413 -1;27881 -1;29048 -1;28513 -1;2863\
    4 -1;29183 -1;29327 -1;31446 -1;31501 -1;31820 -1;31883 -1;32256 -1;32322 -1;32765 -1;3284\
    3 -1;33218 -1;33296 -1;33868 -1;33923 -1;33431 -1;33509 -1;33969 -1;34020 -1;34095 -1;3418\
    6 -1;34277 -1;34382 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06593 B07488.0;24721 B07488.57;25224 B07488.58;24943 B07488.59;25400 B07488.95;27729 B07488.10\
    1;28413 B07488.18;27881 B07488.19;29048 B07488.96;28513 B07488.41;28634 B07488.42;29183 B07488\
    .43;29327 B07488.44;31446 B07488.21;31501 B07488.22;31820 B07488.23;31883 B07488.24;32256 B074\
    88.53;32322 B07488.54;32765 B07488.55;32843 B07488.56;33218 B07488.25;33296 B07488.26;33868 B0\
    7488.27;33923 B07488.28;33431 B07488.45;33509 B07488.46;33969 B07488.47;34020 B07488.48;34095 \
    B07488.29;34186 B07488.30;34277 B07488.31;34382 B07488.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02825 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (216251) 67108864, degreeTerms% "02825 1;0282\
    8 -1;06605 -1;07928 -1;10230 -1;10749 -1;10669 -1;11358 -1;13680 -1;14127 -1;12604 -1;1315\
    5 -1;13639 -1;14067 -1;14792 -1;14971 -1;15141 -1;15303 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02828 B07488.61;06605 B07488.62;07928 B07488.63;10230 B07488.102;10749 B07488.65;12604 B07488.\
    66;13155 B07488.67;13639 B07488.103;14067 B07488.119;10669 B07488.70;11358 B07488.71;13680 B07\
    488.72;14127 B07488.73;14792 B07488.74;14971 B07488.75;15141 B07488.76;15303 B07488.77"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02825 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-526235) 67108864, degreeTerms% "02825 1;02837 -\
    1;05702 -1;07928 -1;07882 -1;10749 -1;10121 -1;11358 -1;13206 -1;14127 -1;10060 -1;13155 -1;11\
    264 -1;14067 -1;14606 -1;14971 -1;14894 -1;15303 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02837 B07488.61;05702 B07488.78;07882 B07488.79;07928 B07488.63;10749 B07488.65;10060 B07488.8\
    0;11264 B07488.120;13155 B07488.67;14067 B07488.119;10121 B07488.107;13206 B07488.83;11358 B07\
    488.71;14127 B07488.73;14606 B07488.124;14894 B07488.85;14971 B07488.75;15303 B07488.77"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02825 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-485985) 67108864, degreeTerms% "02825 1;02832 -\
    1;06442 -1;10230 -1;07882 -1;10749 -1;12662 -1;13680 -1;13206 -1;14127 -1;10442 -1;13639 -1;11\
    264 -1;14067 -1;14690 -1;15141 -1;14894 -1;15303 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02832 B07488.61;06442 B07488.86;07882 B07488.79;10230 B07488.102;10749 B07488.65;10442 B07488.\
    87;11264 B07488.120;13639 B07488.103;14067 B07488.119;12662 B07488.88;13206 B07488.83;13680 B0\
    7488.72;14127 B07488.73;14690 B07488.105;14894 B07488.85;15141 B07488.76;15303 B07488.77"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02825 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-645435) 67108864, degreeTerms% "02825 1;02826 -\
    1;08849 -1;10669 -1;10121 -1;11358 -1;12662 -1;13680 -1;13206 -1;14127 -1;13500 -1;14792 -1;14\
    606 -1;14971 -1;14690 -1;15141 -1;14894 -1;15303 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02826 B07488.61;08849 B07488.90;10121 B07488.107;12662 B07488.88;13206 B07488.83;10669 B07488.\
    70;11358 B07488.71;13680 B07488.72;14127 B07488.73;13500 B07488.91;14606 B07488.124;14690 B074\
    88.105;14894 B07488.85;14792 B07488.74;14971 B07488.75;15141 B07488.76;15303 B07488.77"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02825 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-545459) 67108864, degreeTerms% "02825 1;02827 -\
    1;08680 -1;12604 -1;10060 -1;13155 -1;10442 -1;13639 -1;11264 -1;14067 -1;13500 -1;14792 -1;14\
    606 -1;14971 -1;14690 -1;15141 -1;14894 -1;15303 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02827 B07488.61;08680 B07488.92;10060 B07488.80;10442 B07488.87;11264 B07488.120;12604 B07488.\
    66;13155 B07488.67;13639 B07488.103;14067 B07488.119;13500 B07488.91;14606 B07488.124;14690 B0\
    7488.105;14894 B07488.85;14792 B07488.74;14971 B07488.75;15141 B07488.76;15303 B07488.77"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06599 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-188967) 16777216, degreeTerms% "06599 1;06605 -\
    1;16608 -1;17382 -1;18702 -1;19708 -1;18782 -1;19795 -1;23057 -1;23406 -1;22313 -1;24397 -1;25\
    946 -1;26957 -1;26368 -1;27182 -1;30617 -1;31136 -1;25225 -1;25401 -1;28414 -1;29049 -1;28640 \
    -1;29333 -1;31502 -1;31884 -1;32323 -1;32844 -1;33297 -1;33924 -1;33513 -1;34021 -1;34187 -1;3\
    4383 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06605 B07488.0;16608 B07488.93;17382 B07488.94;18702 B07488.115;19708 B07488.4;18782 B074\
      88.34;19795 B07488.36;23057 B07488.6;23406 B07488.8;22313 B07488.50;24397 B07488.52;2594\
      6 B07488.116;26957 B07488.12;26368 B07488.38;27182 B07488.40;30617 B07488.14;31136 B0748\
      8.16;25225 B07488.58;25401 B07488.95;28414 B07488.18;29049 B07488.96;28640 B07488.42;293\
      33 B07488.44;31502 B07488.22;31884 B07488.24;32323 B07488.54;32844 B07488.56;33297 B0748\
      8.26;33924 B07488.28;33513 B07488.46;34021 B07488.121;34187 B07488.30;34383 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06599 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-255867) 16777216, degreeTerms% "06599 1;06\
    604 -1;16980 -1;17382 -1;19494 -1;19708 -1;19592 -1;19795 -1;23312 -1;23406 -1;24257 -1;24\
    397 -1;26692 -1;26957 -1;27044 -1;27182 -1;31069 -1;31136 -1;24944 -1;25401 -1;27882 -1;29\
    049 -1;29189 -1;29333 -1;31821 -1;31884 -1;32766 -1;32844 -1;33869 -1;33924 -1;33970 -1;34\
    021 -1;34278 -1;34383 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06604 B07488.0;16980 B07488.99;17382 B07488.94;19494 B07488.3;19708 B07488.4;19592 B07488.35;1\
    9795 B07488.36;23312 B07488.7;23406 B07488.8;24257 B07488.117;24397 B07488.52;26692 B07488.11;\
    26957 B07488.12;27044 B07488.39;27182 B07488.40;31069 B07488.15;31136 B07488.16;24944 B07488.5\
    9;25401 B07488.95;27882 B07488.19;29049 B07488.96;29189 B07488.43;29333 B07488.44;31821 B07488\
    .23;31884 B07488.24;32766 B07488.55;32844 B07488.56;33869 B07488.27;33924 B07488.28;33970 B074\
    88.122;34021 B07488.121;34278 B07488.31;34383 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06599 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-186927) 33554432, degreeTerms% "06599 1;06\
    603 -1;18417 -1;18702 -1;19494 -1;19708 -1;22790 -1;23057 -1;23312 -1;23406 -1;25820 -1;25\
    946 -1;26692 -1;26957 -1;30559 -1;30617 -1;31069 -1;31136 -1;27728 -1;28414 -1;27882 -1;29\
    049 -1;31447 -1;31502 -1;31821 -1;31884 -1;33219 -1;33297 -1;33869 -1;33924 -1;34096 -1;34\
    187 -1;34278 -1;34383 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06603 B07488.0;18417 B07488.100;18702 B07488.115;19494 B07488.3;19708 B07488.4;22790 B07488.5;\
    23057 B07488.6;23312 B07488.7;23406 B07488.8;25820 B07488.9;25946 B07488.116;26692 B07488.11;2\
    6957 B07488.12;30559 B07488.13;30617 B07488.14;31069 B07488.15;31136 B07488.16;27728 B07488.10\
    1;28414 B07488.18;27882 B07488.19;29049 B07488.96;31447 B07488.21;31502 B07488.22;31821 B07488\
    .23;31884 B07488.24;33219 B07488.25;33297 B07488.26;33869 B07488.27;33924 B07488.28;34096 B074\
    88.29;34187 B07488.30;34278 B07488.31;34383 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06599 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-769559) 67108864, degreeTerms% "06599 1;06\
    602 -1;18555 -1;18782 -1;19592 -1;19795 -1;22790 -1;23057 -1;23312 -1;23406 -1;26211 -1;26\
    368 -1;27044 -1;27182 -1;30559 -1;30617 -1;31069 -1;31136 -1;28519 -1;28640 -1;29189 -1;29\
    333 -1;31447 -1;31502 -1;31821 -1;31884 -1;33435 -1;33513 -1;33970 -1;34021 -1;34096 -1;34\
    187 -1;34278 -1;34383 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06602 B07488.0;18555 B07488.33;18782 B07488.34;19592 B07488.35;19795 B07488.36;22790 B074\
      88.5;23057 B07488.6;23312 B07488.7;23406 B07488.8;26211 B07488.37;26368 B07488.38;27044 \
      B07488.39;27182 B07488.40;30559 B07488.13;30617 B07488.14;31069 B07488.15;31136 B07488.1\
      6;28519 B07488.41;28640 B07488.42;29189 B07488.43;29333 B07488.44;31447 B07488.21;31502 \
      B07488.22;31821 B07488.23;31884 B07488.24;33435 B07488.45;33513 B07488.46;33970 B07488.1\
      22;34021 B07488.121;34096 B07488.29;34187 B07488.30;34278 B07488.31;34383 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06599 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-244839) 67108864, degreeTerms% "06599 1;06\
    601 -1;21890 -1;22313 -1;24257 -1;24397 -1;25820 -1;25946 -1;26692 -1;26957 -1;26211 -1;26\
    368 -1;27044 -1;27182 -1;30559 -1;30617 -1;31069 -1;31136 -1;32257 -1;32323 -1;32766 -1;32\
    844 -1;33219 -1;33297 -1;33869 -1;33924 -1;33435 -1;33513 -1;33970 -1;34021 -1;34096 -1;34\
    187 -1;34278 -1;34383 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06601 B07488.0;21890 B07488.49;22313 B07488.50;24257 B07488.117;24397 B07488.52;25820 B07\
      488.9;25946 B07488.116;26692 B07488.11;26957 B07488.12;26211 B07488.37;26368 B07488.38;2\
      7044 B07488.39;27182 B07488.40;30559 B07488.13;30617 B07488.14;31069 B07488.15;31136 B07\
      488.16;32257 B07488.53;32323 B07488.54;32766 B07488.55;32844 B07488.56;33219 B07488.25;3\
      3297 B07488.26;33869 B07488.27;33924 B07488.28;33435 B07488.45;33513 B07488.46;33970 B07\
      488.122;34021 B07488.121;34096 B07488.29;34187 B07488.30;34278 B07488.31;34383 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06599 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-925013) 67108864, degreeTerms% "06599 1;06\
    600 -1;24722 -1;25225 -1;24944 -1;25401 -1;27728 -1;28414 -1;27882 -1;29049 -1;28519 -1;28\
    640 -1;29189 -1;29333 -1;31447 -1;31502 -1;31821 -1;31884 -1;32257 -1;32323 -1;32766 -1;32\
    844 -1;33219 -1;33297 -1;33869 -1;33924 -1;33435 -1;33513 -1;33970 -1;34021 -1;34096 -1;34\
    187 -1;34278 -1;34383 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06600 B07488.0;24722 B07488.57;25225 B07488.58;24944 B07488.59;25401 B07488.95;27728 B07488.10\
    1;28414 B07488.18;27882 B07488.19;29049 B07488.96;28519 B07488.41;28640 B07488.42;29189 B07488\
    .43;29333 B07488.44;31447 B07488.21;31502 B07488.22;31821 B07488.23;31884 B07488.24;32257 B074\
    88.53;32323 B07488.54;32766 B07488.55;32844 B07488.56;33219 B07488.25;33297 B07488.26;33869 B0\
    7488.27;33924 B07488.28;33435 B07488.45;33513 B07488.46;33970 B07488.122;34021 B07488.121;3409\
    6 B07488.29;34187 B07488.30;34278 B07488.31;34383 B07488.32"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02888 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-946211) 33554432, degreeTerms% "02888 1;02891 \
    -1;06612 -1;07947 -1;10237 -1;10777 -1;10676 -1;11386 -1;13713 -1;14162 -1;12625 -1;13173 -1;1\
    3646 -1;14086 -1;14824 -1;15013 -1;15186 -1;15348 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02891 B07488.61;06612 B07488.62;07947 B07488.63;10237 B07488.64;10777 B07488.65;12625 B07488.6\
    6;13173 B07488.67;13646 B07488.68;14086 B07488.119;10676 B07488.70;11386 B07488.71;13713 B0748\
    8.72;14162 B07488.73;14824 B07488.74;15013 B07488.75;15186 B07488.76;15348 B07488.77"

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

end EN.Certificate.ReplayDegreeRows.Rows07584
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07600


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02888 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-119573) 67108864, degreeTerms% "02888 1;02900 -\
    1;05730 -1;07947 -1;07902 -1;10777 -1;10128 -1;11386 -1;13225 -1;14162 -1;10094 -1;13173 -1;11\
    290 -1;14086 -1;14616 -1;15013 -1;14929 -1;15348 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02900 B07488.61;05730 B07488.78;07902 B07488.79;07947 B07488.63;10777 B07488.65;10094 B07488.8\
    0;11290 B07488.120;13173 B07488.67;14086 B07488.119;10128 B07488.107;13225 B07488.83;11386 B07\
    488.71;14162 B07488.73;14616 B07488.84;14929 B07488.85;15013 B07488.75;15348 B07488.77"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02888 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-191303) 33554432, degreeTerms% "02888 1;02895 -\
    1;06421 -1;10237 -1;07902 -1;10777 -1;12596 -1;13713 -1;13225 -1;14162 -1;10435 -1;13646 -1;11\
    290 -1;14086 -1;14696 -1;15186 -1;14929 -1;15348 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02895 B07488.61;06421 B07488.86;07902 B07488.79;10237 B07488.64;10777 B07488.65;10435 B07488.8\
    7;11290 B07488.120;13646 B07488.68;14086 B07488.119;12596 B07488.104;13225 B07488.83;13713 B07\
    488.72;14162 B07488.73;14696 B07488.89;14929 B07488.85;15186 B07488.76;15348 B07488.77"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02888 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-826745) 67108864, degreeTerms% "02888 1;02889 -\
    1;08737 -1;10676 -1;10128 -1;11386 -1;12596 -1;13713 -1;13225 -1;14162 -1;13555 -1;14824 -1;14\
    616 -1;15013 -1;14696 -1;15186 -1;14929 -1;15348 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02889 B07488.61;08737 B07488.90;10128 B07488.107;12596 B07488.104;13225 B07488.83;10676 B07488\
    .70;11386 B07488.71;13713 B07488.72;14162 B07488.73;13555 B07488.123;14616 B07488.84;14696 B07\
    488.89;14929 B07488.85;14824 B07488.74;15013 B07488.75;15186 B07488.76;15348 B07488.77"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02888 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-4096203) 67108864, degreeTerms% "02888 1;02890 \
    -1;08834 -1;12625 -1;10094 -1;13173 -1;10435 -1;13646 -1;11290 -1;14086 -1;13555 -1;14824 -1;1\
    4616 -1;15013 -1;14696 -1;15186 -1;14929 -1;15348 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02890 B07488.61;08834 B07488.92;10094 B07488.80;10435 B07488.87;11290 B07488.120;12625 B07488.\
    66;13173 B07488.67;13646 B07488.68;14086 B07488.119;13555 B07488.123;14616 B07488.84;14696 B07\
    488.89;14929 B07488.85;14824 B07488.74;15013 B07488.75;15186 B07488.76;15348 B07488.77"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06606 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-593911) 33554432, degreeTerms% "06606 1;06612 -\
    1;16609 -1;17383 -1;18701 -1;19710 -1;18783 -1;19796 -1;23058 -1;23408 -1;22322 -1;24399 -1;25\
    947 -1;26960 -1;26374 -1;27185 -1;30621 -1;31140 -1;25227 -1;25406 -1;28417 -1;29055 -1;28643 \
    -1;29336 -1;31506 -1;31888 -1;32324 -1;32845 -1;33298 -1;33925 -1;33514 -1;34022 -1;34188 -1;3\
    4384 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06612 B07488.0;16609 B07488.93;17383 B07488.94;18701 B07488.2;19710 B07488.4;18783 B07488\
      .34;19796 B07488.36;23058 B07488.6;23408 B07488.8;22322 B07488.50;24399 B07488.52;25947 \
      B07488.10;26960 B07488.12;26374 B07488.38;27185 B07488.40;30621 B07488.14;31140 B07488.1\
      6;25227 B07488.58;25406 B07488.95;28417 B07488.18;29055 B07488.96;28643 B07488.42;29336 \
      B07488.44;31506 B07488.22;31888 B07488.24;32324 B07488.54;32845 B07488.56;33298 B07488.2\
      6;33925 B07488.28;33514 B07488.46;34022 B07488.121;34188 B07488.30;34384 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06606 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-51849) 4194304, degreeTerms% "06606 1;0661\
    1 -1;16985 -1;17383 -1;19495 -1;19710 -1;19593 -1;19796 -1;23313 -1;23408 -1;24260 -1;2439\
    9 -1;26695 -1;26960 -1;27047 -1;27185 -1;31073 -1;31140 -1;24948 -1;25406 -1;27887 -1;2905\
    5 -1;29192 -1;29336 -1;31825 -1;31888 -1;32767 -1;32845 -1;33870 -1;33925 -1;33971 -1;3402\
    2 -1;34279 -1;34384 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06611 B07488.0;16985 B07488.99;17383 B07488.94;19495 B07488.3;19710 B07488.4;19593 B07488.35;1\
    9796 B07488.36;23313 B07488.7;23408 B07488.8;24260 B07488.117;24399 B07488.52;26695 B07488.11;\
    26960 B07488.12;27047 B07488.118;27185 B07488.40;31073 B07488.15;31140 B07488.16;24948 B07488.\
    59;25406 B07488.95;27887 B07488.19;29055 B07488.96;29192 B07488.43;29336 B07488.44;31825 B0748\
    8.23;31888 B07488.24;32767 B07488.55;32845 B07488.56;33870 B07488.27;33925 B07488.28;33971 B07\
    488.122;34022 B07488.121;34279 B07488.31;34384 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06606 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-127127) 8388608, degreeTerms% "06606 1;0661\
    0 -1;18412 -1;18701 -1;19495 -1;19710 -1;22791 -1;23058 -1;23313 -1;23408 -1;25819 -1;2594\
    7 -1;26695 -1;26960 -1;30563 -1;30621 -1;31073 -1;31140 -1;27732 -1;28417 -1;27887 -1;2905\
    5 -1;31451 -1;31506 -1;31825 -1;31888 -1;33220 -1;33298 -1;33870 -1;33925 -1;34097 -1;3418\
    8 -1;34279 -1;34384 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06610 B07488.0;18412 B07488.100;18701 B07488.2;19495 B07488.3;19710 B07488.4;22791 B07488\
      .5;23058 B07488.6;23313 B07488.7;23408 B07488.8;25819 B07488.9;25947 B07488.10;26695 B07\
      488.11;26960 B07488.12;30563 B07488.13;30621 B07488.14;31073 B07488.15;31140 B07488.16;2\
      7732 B07488.101;28417 B07488.18;27887 B07488.19;29055 B07488.96;31451 B07488.21;31506 B0\
      7488.22;31825 B07488.23;31888 B07488.24;33220 B07488.25;33298 B07488.26;33870 B07488.27;\
      33925 B07488.28;34097 B07488.29;34188 B07488.30;34279 B07488.31;34384 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06606 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-659469) 67108864, degreeTerms% "06606 1;06609 -\
    1;18549 -1;18783 -1;19593 -1;19796 -1;22791 -1;23058 -1;23313 -1;23408 -1;26208 -1;26374 -1;27\
    047 -1;27185 -1;30563 -1;30621 -1;31073 -1;31140 -1;28522 -1;28643 -1;29192 -1;29336 -1;31451 \
    -1;31506 -1;31825 -1;31888 -1;33436 -1;33514 -1;33971 -1;34022 -1;34097 -1;34188 -1;34279 -1;3\
    4384 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06609 B07488.0;18549 B07488.33;18783 B07488.34;19593 B07488.35;19796 B07488.36;22791 B07488.5;\
    23058 B07488.6;23313 B07488.7;23408 B07488.8;26208 B07488.37;26374 B07488.38;27047 B07488.118;\
    27185 B07488.40;30563 B07488.13;30621 B07488.14;31073 B07488.15;31140 B07488.16;28522 B07488.4\
    1;28643 B07488.42;29192 B07488.43;29336 B07488.44;31451 B07488.21;31506 B07488.22;31825 B07488\
    .23;31888 B07488.24;33436 B07488.45;33514 B07488.46;33971 B07488.122;34022 B07488.121;34097 B0\
    7488.29;34188 B07488.30;34279 B07488.31;34384 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06606 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-953205) 67108864, degreeTerms% "06606 1;06608 -\
    1;21899 -1;22322 -1;24260 -1;24399 -1;25819 -1;25947 -1;26695 -1;26960 -1;26208 -1;26374 -1;27\
    047 -1;27185 -1;30563 -1;30621 -1;31073 -1;31140 -1;32258 -1;32324 -1;32767 -1;32845 -1;33220 \
    -1;33298 -1;33870 -1;33925 -1;33436 -1;33514 -1;33971 -1;34022 -1;34097 -1;34188 -1;34279 -1;3\
    4384 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06608 B07488.0;21899 B07488.49;22322 B07488.50;24260 B07488.117;24399 B07488.52;25819 B07\
      488.9;25947 B07488.10;26695 B07488.11;26960 B07488.12;26208 B07488.37;26374 B07488.38;27\
      047 B07488.118;27185 B07488.40;30563 B07488.13;30621 B07488.14;31073 B07488.15;31140 B07\
      488.16;32258 B07488.53;32324 B07488.54;32767 B07488.55;32845 B07488.56;33220 B07488.25;3\
      3298 B07488.26;33870 B07488.27;33925 B07488.28;33436 B07488.45;33514 B07488.46;33971 B07\
      488.122;34022 B07488.121;34097 B07488.29;34188 B07488.30;34279 B07488.31;34384 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06606 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1067333) 33554432, degreeTerms% "06606 1;06\
    607 -1;24727 -1;25227 -1;24948 -1;25406 -1;27732 -1;28417 -1;27887 -1;29055 -1;28522 -1;28\
    643 -1;29192 -1;29336 -1;31451 -1;31506 -1;31825 -1;31888 -1;32258 -1;32324 -1;32767 -1;32\
    845 -1;33220 -1;33298 -1;33870 -1;33925 -1;33436 -1;33514 -1;33971 -1;34022 -1;34097 -1;34\
    188 -1;34279 -1;34384 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06607 B07488.0;24727 B07488.57;25227 B07488.58;24948 B07488.59;25406 B07488.95;27732 B07488.10\
    1;28417 B07488.18;27887 B07488.19;29055 B07488.96;28522 B07488.41;28643 B07488.42;29192 B07488\
    .43;29336 B07488.44;31451 B07488.21;31506 B07488.22;31825 B07488.23;31888 B07488.24;32258 B074\
    88.53;32324 B07488.54;32767 B07488.55;32845 B07488.56;33220 B07488.25;33298 B07488.26;33870 B0\
    7488.27;33925 B07488.28;33436 B07488.45;33514 B07488.46;33971 B07488.122;34022 B07488.121;3409\
    7 B07488.29;34188 B07488.30;34279 B07488.31;34384 B07488.32"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02934 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-101009) 8388608, degreeTerms% "02934 1;02938 -\
    1;06619 -1;07953 -1;10252 -1;10830 -1;10627 -1;11305 -1;13727 -1;14175 -1;12714 -1;13291 -1;13\
    773 -1;14212 -1;14725 -1;14960 -1;15201 -1;15363 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02938 B07488.61;06619 B07488.86;07953 B07488.79;10252 B07488.102;10830 B07488.65;10627 B07488.\
    87;11305 B07488.81;13727 B07488.103;14175 B07488.69;12714 B07488.88;13291 B07488.83;13773 B074\
    88.72;14212 B07488.125;14725 B07488.105;14960 B07488.85;15201 B07488.76;15363 B07488.77"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02934 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-294147) 67108864, degreeTerms% "02934 1;02943 \
    -1;05745 -1;07953 -1;07985 -1;10830 -1;10055 -1;11305 -1;13238 -1;14175 -1;10141 -1;13291 -1;1\
    1397 -1;14212 -1;14602 -1;14960 -1;15018 -1;15363 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02943 B07488.61;05745 B07488.78;07953 B07488.79;07985 B07488.63;10830 B07488.65;10055 B07488.1\
    06;11305 B07488.81;13238 B07488.67;14175 B07488.69;10141 B07488.107;13291 B07488.83;11397 B074\
    88.126;14212 B07488.125;14602 B07488.108;14960 B07488.85;15018 B07488.109;15363 B07488.77"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02934 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-634009) 67108864, degreeTerms% "02934 1;02937 \
    -1;06638 -1;10252 -1;07985 -1;10830 -1;12676 -1;13727 -1;13238 -1;14175 -1;10687 -1;13773 -1;1\
    1397 -1;14212 -1;14828 -1;15201 -1;15018 -1;15363 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02937 B07488.61;06638 B07488.62;07985 B07488.63;10252 B07488.102;10830 B07488.65;12676 B07488.\
    66;13238 B07488.67;13727 B07488.103;14175 B07488.69;10687 B07488.70;11397 B07488.126;13773 B07\
    488.72;14212 B07488.125;14828 B07488.74;15018 B07488.109;15201 B07488.76;15363 B07488.77"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02934 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1136577) 67108864, degreeTerms% "02934 1;0\
    2936 -1;08660 -1;10627 -1;10055 -1;11305 -1;12676 -1;13727 -1;13238 -1;14175 -1;13461 -1;1\
    4725 -1;14602 -1;14960 -1;14828 -1;15201 -1;15018 -1;15363 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02936 B07488.61;08660 B07488.92;10055 B07488.106;10627 B07488.87;11305 B07488.81;12676 B07488.\
    66;13238 B07488.67;13727 B07488.103;14175 B07488.69;13461 B07488.91;14602 B07488.108;14725 B07\
    488.105;14960 B07488.85;14828 B07488.74;15018 B07488.109;15201 B07488.76;15363 B07488.77"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02934 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-442873) 67108864, degreeTerms% "02934 1;02935 \
    -1;08869 -1;12714 -1;10141 -1;13291 -1;10687 -1;13773 -1;11397 -1;14212 -1;13461 -1;14725 -1;1\
    4602 -1;14960 -1;14828 -1;15201 -1;15018 -1;15363 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02935 B07488.61;08869 B07488.90;10141 B07488.107;12714 B07488.88;13291 B07488.83;10687 B07488.\
    70;11397 B07488.126;13773 B07488.72;14212 B07488.125;13461 B07488.91;14602 B07488.108;14725 B0\
    7488.105;14960 B07488.85;14828 B07488.74;15018 B07488.109;15201 B07488.76;15363 B07488.77"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06613 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1562361) 67108864, degreeTerms% "06613 1;0\
    6619 -1;16610 -1;17384 -1;18703 -1;19716 -1;18776 -1;19789 -1;23061 -1;23410 -1;22323 -1;2\
    4406 -1;25954 -1;26973 -1;26361 -1;27175 -1;30622 -1;31141 -1;25228 -1;25416 -1;28418 -1;2\
    9066 -1;28633 -1;29326 -1;31507 -1;31889 -1;32325 -1;32846 -1;33299 -1;33926 -1;33508 -1;3\
    4019 -1;34189 -1;34385 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06619 B07488.0;16610 B07488.93;17384 B07488.94;18703 B07488.115;19716 B07488.4;18776 B074\
      88.34;19789 B07488.36;23061 B07488.6;23410 B07488.8;22323 B07488.50;24406 B07488.52;2595\
      4 B07488.116;26973 B07488.12;26361 B07488.38;27175 B07488.40;30622 B07488.14;31141 B0748\
      8.16;25228 B07488.58;25416 B07488.95;28418 B07488.18;29066 B07488.96;28633 B07488.42;293\
      26 B07488.44;31507 B07488.22;31889 B07488.24;32325 B07488.54;32846 B07488.56;33299 B0748\
      8.26;33926 B07488.28;33508 B07488.46;34019 B07488.48;34189 B07488.30;34385 B07488.32"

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

end EN.Certificate.ReplayDegreeRows.Rows07600
end
end

/- ENReplay.Batches.Degree.B0119 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows07616


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06613 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-624911) 67108864, degreeTerms% "06613 1;06618 -\
    1;16986 -1;17384 -1;19496 -1;19716 -1;19584 -1;19789 -1;23315 -1;23410 -1;24262 -1;24406 -1;26\
    708 -1;26973 -1;27036 -1;27175 -1;31074 -1;31141 -1;24958 -1;25416 -1;27898 -1;29066 -1;29182 \
    -1;29326 -1;31826 -1;31889 -1;32768 -1;32846 -1;33871 -1;33926 -1;33968 -1;34019 -1;34280 -1;3\
    4385 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06618 B07488.0;16986 B07488.99;17384 B07488.94;19496 B07488.3;19716 B07488.4;19584 B07488\
      .35;19789 B07488.36;23315 B07488.7;23410 B07488.8;24262 B07488.51;24406 B07488.52;26708 \
      B07488.11;26973 B07488.12;27036 B07488.39;27175 B07488.40;31074 B07488.15;31141 B07488.1\
      6;24958 B07488.59;25416 B07488.95;27898 B07488.19;29066 B07488.96;29182 B07488.43;29326 \
      B07488.44;31826 B07488.23;31889 B07488.24;32768 B07488.55;32846 B07488.56;33871 B07488.2\
      7;33926 B07488.28;33968 B07488.47;34019 B07488.48;34280 B07488.31;34385 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06613 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-36233) 4194304, degreeTerms% "06613 1;0661\
    7 -1;18429 -1;18703 -1;19496 -1;19716 -1;22794 -1;23061 -1;23315 -1;23410 -1;25835 -1;2595\
    4 -1;26708 -1;26973 -1;30564 -1;30622 -1;31074 -1;31141 -1;27736 -1;28418 -1;27898 -1;2906\
    6 -1;31452 -1;31507 -1;31826 -1;31889 -1;33221 -1;33299 -1;33871 -1;33926 -1;34098 -1;3418\
    9 -1;34280 -1;34385 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06617 B07488.0;18429 B07488.1;18703 B07488.115;19496 B07488.3;19716 B07488.4;22794 B07488\
      .5;23061 B07488.6;23315 B07488.7;23410 B07488.8;25835 B07488.9;25954 B07488.116;26708 B0\
      7488.11;26973 B07488.12;30564 B07488.13;30622 B07488.14;31074 B07488.15;31141 B07488.16;\
      27736 B07488.17;28418 B07488.18;27898 B07488.19;29066 B07488.96;31452 B07488.21;31507 B0\
      7488.22;31826 B07488.23;31889 B07488.24;33221 B07488.25;33299 B07488.26;33871 B07488.27;\
      33926 B07488.28;34098 B07488.29;34189 B07488.30;34280 B07488.31;34385 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06613 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-105303) 16777216, degreeTerms% "06613 1;06616 -\
    1;18542 -1;18776 -1;19584 -1;19789 -1;22794 -1;23061 -1;23315 -1;23410 -1;26195 -1;26361 -1;27\
    036 -1;27175 -1;30564 -1;30622 -1;31074 -1;31141 -1;28512 -1;28633 -1;29182 -1;29326 -1;31452 \
    -1;31507 -1;31826 -1;31889 -1;33430 -1;33508 -1;33968 -1;34019 -1;34098 -1;34189 -1;34280 -1;3\
    4385 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06616 B07488.0;18542 B07488.33;18776 B07488.34;19584 B07488.35;19789 B07488.36;22794 B074\
      88.5;23061 B07488.6;23315 B07488.7;23410 B07488.8;26195 B07488.37;26361 B07488.38;27036 \
      B07488.39;27175 B07488.40;30564 B07488.13;30622 B07488.14;31074 B07488.15;31141 B07488.1\
      6;28512 B07488.41;28633 B07488.42;29182 B07488.43;29326 B07488.44;31452 B07488.21;31507 \
      B07488.22;31826 B07488.23;31889 B07488.24;33430 B07488.45;33508 B07488.46;33968 B07488.4\
      7;34019 B07488.48;34098 B07488.29;34189 B07488.30;34280 B07488.31;34385 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06613 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (11503) 4194304, degreeTerms% "06613 1;06615 \
    -1;21900 -1;22323 -1;24262 -1;24406 -1;25835 -1;25954 -1;26708 -1;26973 -1;26195 -1;26361 \
    -1;27036 -1;27175 -1;30564 -1;30622 -1;31074 -1;31141 -1;32259 -1;32325 -1;32768 -1;32846 \
    -1;33221 -1;33299 -1;33871 -1;33926 -1;33430 -1;33508 -1;33968 -1;34019 -1;34098 -1;34189 \
    -1;34280 -1;34385 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06615 B07488.0;21900 B07488.49;22323 B07488.50;24262 B07488.51;24406 B07488.52;25835 B07488.9;\
    25954 B07488.116;26708 B07488.11;26973 B07488.12;26195 B07488.37;26361 B07488.38;27036 B07488.\
    39;27175 B07488.40;30564 B07488.13;30622 B07488.14;31074 B07488.15;31141 B07488.16;32259 B0748\
    8.53;32325 B07488.54;32768 B07488.55;32846 B07488.56;33221 B07488.25;33299 B07488.26;33871 B07\
    488.27;33926 B07488.28;33430 B07488.45;33508 B07488.46;33968 B07488.47;34019 B07488.48;34098 B\
    07488.29;34189 B07488.30;34280 B07488.31;34385 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06613 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (11583) 2097152, degreeTerms% "06613 1;06614 \
    -1;24728 -1;25228 -1;24958 -1;25416 -1;27736 -1;28418 -1;27898 -1;29066 -1;28512 -1;28633 \
    -1;29182 -1;29326 -1;31452 -1;31507 -1;31826 -1;31889 -1;32259 -1;32325 -1;32768 -1;32846 \
    -1;33221 -1;33299 -1;33871 -1;33926 -1;33430 -1;33508 -1;33968 -1;34019 -1;34098 -1;34189 \
    -1;34280 -1;34385 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06614 B07488.0;24728 B07488.57;25228 B07488.58;24958 B07488.59;25416 B07488.95;27736 B074\
      88.17;28418 B07488.18;27898 B07488.19;29066 B07488.96;28512 B07488.41;28633 B07488.42;29\
      182 B07488.43;29326 B07488.44;31452 B07488.21;31507 B07488.22;31826 B07488.23;31889 B074\
      88.24;32259 B07488.53;32325 B07488.54;32768 B07488.55;32846 B07488.56;33221 B07488.25;33\
      299 B07488.26;33871 B07488.27;33926 B07488.28;33430 B07488.45;33508 B07488.46;33968 B074\
      88.47;34019 B07488.48;34098 B07488.29;34189 B07488.30;34280 B07488.31;34385 B07488.32"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02949 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-536039) 16777216, degreeTerms% "02949 1;02952 -\
    1;06626 -1;07960 -1;10257 -1;10835 -1;10641 -1;11318 -1;13734 -1;14181 -1;12682 -1;13250 -1;13\
    733 -1;14180 -1;14739 -1;14972 -1;15206 -1;15368 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02952 B07488.61;06626 B07488.62;07960 B07488.63;10257 B07488.102;10835 B07488.65;12682 B07488.\
    66;13250 B07488.67;13733 B07488.103;14180 B07488.119;10641 B07488.70;11318 B07488.71;13734 B07\
    488.72;14181 B07488.73;14739 B07488.74;14972 B07488.109;15206 B07488.76;15368 B07488.77"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02949 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-334617) 33554432, degreeTerms% "02949 1;02956 -\
    1;05750 -1;07960 -1;07959 -1;10835 -1;10074 -1;11318 -1;13251 -1;14181 -1;10073 -1;13250 -1;11\
    316 -1;14180 -1;14607 -1;14972 -1;14969 -1;15368 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02956 B07488.61;05750 B07488.78;07959 B07488.79;07960 B07488.63;10835 B07488.65;10073 B07488.1\
    06;11316 B07488.120;13250 B07488.67;14180 B07488.119;10074 B07488.107;13251 B07488.83;11318 B0\
    7488.71;14181 B07488.73;14607 B07488.108;14969 B07488.85;14972 B07488.109;15368 B07488.77"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02949 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2354857) 67108864, degreeTerms% "02949 1;02953 \
    -1;06624 -1;10257 -1;07959 -1;10835 -1;12683 -1;13734 -1;13251 -1;14181 -1;10638 -1;13733 -1;1\
    1316 -1;14180 -1;14736 -1;15206 -1;14969 -1;15368 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02953 B07488.114;06624 B07488.86;07959 B07488.79;10257 B07488.102;10835 B07488.65;10638 B07488\
    .87;11316 B07488.120;13733 B07488.103;14180 B07488.119;12683 B07488.88;13251 B07488.83;13734 B\
    07488.72;14181 B07488.73;14736 B07488.105;14969 B07488.85;15206 B07488.76;15368 B07488.77"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02949 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1825189) 67108864, degreeTerms% "02949 1;02950 \
    -1;08695 -1;10641 -1;10074 -1;11318 -1;12683 -1;13734 -1;13251 -1;14181 -1;13481 -1;14739 -1;1\
    4607 -1;14972 -1;14736 -1;15206 -1;14969 -1;15368 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02950 B07488.61;08695 B07488.90;10074 B07488.107;12683 B07488.88;13251 B07488.83;10641 B07488.\
    70;11318 B07488.71;13734 B07488.72;14181 B07488.73;13481 B07488.91;14607 B07488.108;14736 B074\
    88.105;14969 B07488.85;14739 B07488.74;14972 B07488.109;15206 B07488.76;15368 B07488.77"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02949 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-168615) 67108864, degreeTerms% "02949 1;02951 -\
    1;08694 -1;12682 -1;10073 -1;13250 -1;10638 -1;13733 -1;11316 -1;14180 -1;13481 -1;14739 -1;14\
    607 -1;14972 -1;14736 -1;15206 -1;14969 -1;15368 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02951 B07488.61;08694 B07488.92;10073 B07488.106;10638 B07488.87;11316 B07488.120;12682 B07488\
    .66;13250 B07488.67;13733 B07488.103;14180 B07488.119;13481 B07488.91;14607 B07488.108;14736 B\
    07488.105;14969 B07488.85;14739 B07488.74;14972 B07488.109;15206 B07488.76;15368 B07488.77"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06620 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1708195) 67108864, degreeTerms% "06620 1;0\
    6626 -1;16611 -1;17385 -1;18704 -1;19717 -1;18778 -1;19791 -1;23062 -1;23411 -1;22314 -1;2\
    4403 -1;25950 -1;26969 -1;26362 -1;27177 -1;30623 -1;31142 -1;25229 -1;25417 -1;28419 -1;2\
    9067 -1;28635 -1;29328 -1;31508 -1;31890 -1;32326 -1;32847 -1;33300 -1;33927 -1;33510 -1;3\
    4021 -1;34190 -1;34386 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06626 B07488.0;16611 B07488.93;17385 B07488.94;18704 B07488.115;19717 B07488.4;18778 B074\
      88.34;19791 B07488.36;23062 B07488.6;23411 B07488.8;22314 B07488.50;24403 B07488.52;2595\
      0 B07488.116;26969 B07488.12;26362 B07488.38;27177 B07488.40;30623 B07488.14;31142 B0748\
      8.16;25229 B07488.58;25417 B07488.95;28419 B07488.18;29067 B07488.96;28635 B07488.42;293\
      28 B07488.44;31508 B07488.22;31890 B07488.24;32326 B07488.54;32847 B07488.56;33300 B0748\
      8.26;33927 B07488.28;33510 B07488.46;34021 B07488.48;34190 B07488.30;34386 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06620 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (422501) 67108864, degreeTerms% "06620 1;06625 -\
    1;16987 -1;17385 -1;19498 -1;19717 -1;19587 -1;19791 -1;23317 -1;23411 -1;24258 -1;24403 -1;26\
    704 -1;26969 -1;27038 -1;27177 -1;31075 -1;31142 -1;24959 -1;25417 -1;27899 -1;29067 -1;29184 \
    -1;29328 -1;31827 -1;31890 -1;32769 -1;32847 -1;33872 -1;33927 -1;33970 -1;34021 -1;34281 -1;3\
    4386 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06625 B07488.0;16987 B07488.99;17385 B07488.94;19498 B07488.3;19717 B07488.4;19587 B07488\
      .35;19791 B07488.36;23317 B07488.7;23411 B07488.8;24258 B07488.51;24403 B07488.52;26704 \
      B07488.11;26969 B07488.12;27038 B07488.39;27177 B07488.40;31075 B07488.15;31142 B07488.1\
      6;24959 B07488.59;25417 B07488.95;27899 B07488.19;29067 B07488.96;29184 B07488.43;29328 \
      B07488.44;31827 B07488.23;31890 B07488.24;32769 B07488.55;32847 B07488.56;33872 B07488.2\
      7;33927 B07488.28;33970 B07488.47;34021 B07488.48;34281 B07488.31;34386 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06620 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-721857) 33554432, degreeTerms% "06620 1;06\
    624 -1;18430 -1;18704 -1;19498 -1;19717 -1;22795 -1;23062 -1;23317 -1;23411 -1;25833 -1;25\
    950 -1;26704 -1;26969 -1;30565 -1;30623 -1;31075 -1;31142 -1;27737 -1;28419 -1;27899 -1;29\
    067 -1;31453 -1;31508 -1;31827 -1;31890 -1;33222 -1;33300 -1;33872 -1;33927 -1;34099 -1;34\
    190 -1;34281 -1;34386 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06624 B07488.0;18430 B07488.1;18704 B07488.115;19498 B07488.3;19717 B07488.4;22795 B07488\
      .5;23062 B07488.6;23317 B07488.7;23411 B07488.8;25833 B07488.9;25950 B07488.116;26704 B0\
      7488.11;26969 B07488.12;30565 B07488.13;30623 B07488.14;31075 B07488.15;31142 B07488.16;\
      27737 B07488.17;28419 B07488.18;27899 B07488.19;29067 B07488.96;31453 B07488.21;31508 B0\
      7488.22;31827 B07488.23;31890 B07488.24;33222 B07488.25;33300 B07488.26;33872 B07488.27;\
      33927 B07488.28;34099 B07488.29;34190 B07488.30;34281 B07488.31;34386 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06620 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-170121) 8388608, degreeTerms% "06620 1;06623 -\
    1;18546 -1;18778 -1;19587 -1;19791 -1;22795 -1;23062 -1;23317 -1;23411 -1;26198 -1;26362 -1;27\
    038 -1;27177 -1;30565 -1;30623 -1;31075 -1;31142 -1;28514 -1;28635 -1;29184 -1;29328 -1;31453 \
    -1;31508 -1;31827 -1;31890 -1;33432 -1;33510 -1;33970 -1;34021 -1;34099 -1;34190 -1;34281 -1;3\
    4386 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06623 B07488.0;18546 B07488.33;18778 B07488.34;19587 B07488.35;19791 B07488.36;22795 B074\
      88.5;23062 B07488.6;23317 B07488.7;23411 B07488.8;26198 B07488.37;26362 B07488.38;27038 \
      B07488.39;27177 B07488.40;30565 B07488.13;30623 B07488.14;31075 B07488.15;31142 B07488.1\
      6;28514 B07488.41;28635 B07488.42;29184 B07488.43;29328 B07488.44;31453 B07488.21;31508 \
      B07488.22;31827 B07488.23;31890 B07488.24;33432 B07488.45;33510 B07488.46;33970 B07488.4\
      7;34021 B07488.48;34099 B07488.29;34190 B07488.30;34281 B07488.31;34386 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06620 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (595473) 67108864, degreeTerms% "06620 1;06622 -\
    1;21891 -1;22314 -1;24258 -1;24403 -1;25833 -1;25950 -1;26704 -1;26969 -1;26198 -1;26362 -1;27\
    038 -1;27177 -1;30565 -1;30623 -1;31075 -1;31142 -1;32260 -1;32326 -1;32769 -1;32847 -1;33222 \
    -1;33300 -1;33872 -1;33927 -1;33432 -1;33510 -1;33970 -1;34021 -1;34099 -1;34190 -1;34281 -1;3\
    4386 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06622 B07488.0;21891 B07488.49;22314 B07488.50;24258 B07488.51;24403 B07488.52;25833 B07488.9;\
    25950 B07488.116;26704 B07488.11;26969 B07488.12;26198 B07488.37;26362 B07488.38;27038 B07488.\
    39;27177 B07488.40;30565 B07488.13;30623 B07488.14;31075 B07488.15;31142 B07488.16;32260 B0748\
    8.53;32326 B07488.54;32769 B07488.55;32847 B07488.56;33222 B07488.25;33300 B07488.26;33872 B07\
    488.27;33927 B07488.28;33432 B07488.45;33510 B07488.46;33970 B07488.47;34021 B07488.48;34099 B\
    07488.29;34190 B07488.30;34281 B07488.31;34386 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06620 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (550689) 67108864, degreeTerms% "06620 1;06621 -\
    1;24729 -1;25229 -1;24959 -1;25417 -1;27737 -1;28419 -1;27899 -1;29067 -1;28514 -1;28635 -1;29\
    184 -1;29328 -1;31453 -1;31508 -1;31827 -1;31890 -1;32260 -1;32326 -1;32769 -1;32847 -1;33222 \
    -1;33300 -1;33872 -1;33927 -1;33432 -1;33510 -1;33970 -1;34021 -1;34099 -1;34190 -1;34281 -1;3\
    4386 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06621 B07488.0;24729 B07488.57;25229 B07488.58;24959 B07488.59;25417 B07488.95;27737 B074\
      88.17;28419 B07488.18;27899 B07488.19;29067 B07488.96;28514 B07488.41;28635 B07488.42;29\
      184 B07488.43;29328 B07488.44;31453 B07488.21;31508 B07488.22;31827 B07488.23;31890 B074\
      88.24;32260 B07488.53;32326 B07488.54;32769 B07488.55;32847 B07488.56;33222 B07488.25;33\
      300 B07488.26;33872 B07488.27;33927 B07488.28;33432 B07488.45;33510 B07488.46;33970 B074\
      88.47;34021 B07488.48;34099 B07488.29;34190 B07488.30;34281 B07488.31;34386 B07488.32"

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

end EN.Certificate.ReplayDegreeRows.Rows07616
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07632


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03010 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-685135) 33554432, degreeTerms% "03010 1;03014 -\
    1;06633 -1;07979 -1;10275 -1;10870 -1;10648 -1;11338 -1;13760 -1;14207 -1;12721 -1;13303 -1;13\
    779 -1;14225 -1;14778 -1;15014 -1;15237 -1;15399 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03014 B07488.61;06633 B07488.86;07979 B07488.79;10275 B07488.102;10870 B07488.65;10648 B07488.\
    87;11338 B07488.81;13760 B07488.103;14207 B07488.69;12721 B07488.88;13303 B07488.83;13779 B074\
    88.72;14225 B07488.125;14778 B07488.105;15014 B07488.85;15237 B07488.76;15399 B07488.77"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03010 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-101575) 16777216, degreeTerms% "03010 1;03019 -\
    1;05778 -1;07979 -1;08005 -1;10870 -1;10088 -1;11338 -1;13272 -1;14207 -1;10174 -1;13303 -1;11\
    410 -1;14225 -1;14618 -1;15014 -1;15035 -1;15399 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03019 B07488.61;05778 B07488.78;07979 B07488.79;08005 B07488.63;10870 B07488.65;10088 B07488.1\
    06;11338 B07488.81;13272 B07488.67;14207 B07488.69;10174 B07488.107;13303 B07488.83;11410 B074\
    88.126;14225 B07488.125;14618 B07488.108;15014 B07488.85;15035 B07488.109;15399 B07488.77"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03010 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1137231) 67108864, degreeTerms% "03010 1;03013 \
    -1;06540 -1;10275 -1;08005 -1;10870 -1;12617 -1;13760 -1;13272 -1;14207 -1;10603 -1;13779 -1;1\
    1410 -1;14225 -1;14795 -1;15237 -1;15035 -1;15399 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03013 B07488.61;06540 B07488.62;08005 B07488.63;10275 B07488.102;10870 B07488.65;12617 B07488.\
    110;13272 B07488.67;13760 B07488.103;14207 B07488.69;10603 B07488.70;11410 B07488.126;13779 B0\
    7488.72;14225 B07488.125;14795 B07488.111;15035 B07488.109;15237 B07488.76;15399 B07488.77"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03010 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1147539) 67108864, degreeTerms% "03010 1;03012 \
    -1;08667 -1;10648 -1;10088 -1;11338 -1;12617 -1;13760 -1;13272 -1;14207 -1;13468 -1;14778 -1;1\
    4618 -1;15014 -1;14795 -1;15237 -1;15035 -1;15399 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03012 B07488.61;08667 B07488.92;10088 B07488.106;10648 B07488.87;11338 B07488.81;12617 B07488.\
    110;13272 B07488.67;13760 B07488.103;14207 B07488.69;13468 B07488.91;14618 B07488.108;14778 B0\
    7488.105;15014 B07488.85;14795 B07488.111;15035 B07488.109;15237 B07488.76;15399 B07488.77"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03010 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-498813) 16777216, degreeTerms% "03010 1;03011 -\
    1;08883 -1;12721 -1;10174 -1;13303 -1;10603 -1;13779 -1;11410 -1;14225 -1;13468 -1;14778 -1;14\
    618 -1;15014 -1;14795 -1;15237 -1;15035 -1;15399 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03011 B07488.61;08883 B07488.90;10174 B07488.107;12721 B07488.88;13303 B07488.83;10603 B07488.\
    70;11410 B07488.126;13779 B07488.72;14225 B07488.125;13468 B07488.91;14618 B07488.108;14778 B0\
    7488.105;15014 B07488.85;14795 B07488.111;15035 B07488.109;15237 B07488.76;15399 B07488.77"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06627 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-282631) 8388608, degreeTerms% "06627 1;0663\
    3 -1;16612 -1;17386 -1;18705 -1;19719 -1;18779 -1;19792 -1;23063 -1;23413 -1;22324 -1;2440\
    7 -1;25955 -1;26975 -1;26365 -1;27180 -1;30626 -1;31145 -1;25231 -1;25420 -1;28422 -1;2907\
    1 -1;28638 -1;29331 -1;31511 -1;31893 -1;32327 -1;32848 -1;33301 -1;33928 -1;33511 -1;3402\
    2 -1;34191 -1;34387 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06633 B07488.0;16612 B07488.93;17386 B07488.94;18705 B07488.115;19719 B07488.4;18779 B074\
      88.34;19792 B07488.36;23063 B07488.6;23413 B07488.8;22324 B07488.50;24407 B07488.52;2595\
      5 B07488.116;26975 B07488.12;26365 B07488.38;27180 B07488.40;30626 B07488.14;31145 B0748\
      8.16;25231 B07488.58;25420 B07488.95;28422 B07488.18;29071 B07488.96;28638 B07488.42;293\
      31 B07488.44;31511 B07488.22;31893 B07488.24;32327 B07488.54;32848 B07488.56;33301 B0748\
      8.26;33928 B07488.28;33511 B07488.46;34022 B07488.48;34191 B07488.30;34387 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06627 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-501629) 67108864, degreeTerms% "06627 1;06632 -\
    1;16992 -1;17386 -1;19499 -1;19719 -1;19588 -1;19792 -1;23318 -1;23413 -1;24265 -1;24407 -1;26\
    710 -1;26975 -1;27041 -1;27180 -1;31079 -1;31145 -1;24963 -1;25420 -1;27904 -1;29071 -1;29187 \
    -1;29331 -1;31831 -1;31893 -1;32770 -1;32848 -1;33873 -1;33928 -1;33971 -1;34022 -1;34282 -1;3\
    4387 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06632 B07488.0;16992 B07488.99;17386 B07488.94;19499 B07488.3;19719 B07488.4;19588 B07488\
      .35;19792 B07488.36;23318 B07488.7;23413 B07488.8;24265 B07488.51;24407 B07488.52;26710 \
      B07488.11;26975 B07488.12;27041 B07488.39;27180 B07488.40;31079 B07488.15;31145 B07488.1\
      6;24963 B07488.59;25420 B07488.95;27904 B07488.19;29071 B07488.96;29187 B07488.43;29331 \
      B07488.44;31831 B07488.23;31893 B07488.24;32770 B07488.55;32848 B07488.56;33873 B07488.2\
      7;33928 B07488.28;33971 B07488.47;34022 B07488.48;34282 B07488.31;34387 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06627 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-648931) 16777216, degreeTerms% "06627 1;06631 -\
    1;18424 -1;18705 -1;19499 -1;19719 -1;22796 -1;23063 -1;23318 -1;23413 -1;25830 -1;25955 -1;26\
    710 -1;26975 -1;30569 -1;30626 -1;31079 -1;31145 -1;27742 -1;28422 -1;27904 -1;29071 -1;31457 \
    -1;31511 -1;31831 -1;31893 -1;33223 -1;33301 -1;33873 -1;33928 -1;34100 -1;34191 -1;34282 -1;3\
    4387 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06631 B07488.0;18424 B07488.100;18705 B07488.115;19499 B07488.3;19719 B07488.4;22796 B074\
      88.5;23063 B07488.6;23318 B07488.7;23413 B07488.8;25830 B07488.9;25955 B07488.116;26710 \
      B07488.11;26975 B07488.12;30569 B07488.13;30626 B07488.14;31079 B07488.15;31145 B07488.1\
      6;27742 B07488.17;28422 B07488.18;27904 B07488.19;29071 B07488.96;31457 B07488.21;31511 \
      B07488.22;31831 B07488.23;31893 B07488.24;33223 B07488.25;33301 B07488.26;33873 B07488.2\
      7;33928 B07488.28;34100 B07488.29;34191 B07488.30;34282 B07488.31;34387 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06627 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-131091) 8388608, degreeTerms% "06627 1;0663\
    0 -1;18543 -1;18779 -1;19588 -1;19792 -1;22796 -1;23063 -1;23318 -1;23413 -1;26197 -1;2636\
    5 -1;27041 -1;27180 -1;30569 -1;30626 -1;31079 -1;31145 -1;28517 -1;28638 -1;29187 -1;2933\
    1 -1;31457 -1;31511 -1;31831 -1;31893 -1;33433 -1;33511 -1;33971 -1;34022 -1;34100 -1;3419\
    1 -1;34282 -1;34387 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06630 B07488.0;18543 B07488.33;18779 B07488.34;19588 B07488.35;19792 B07488.36;22796 B074\
      88.5;23063 B07488.6;23318 B07488.7;23413 B07488.8;26197 B07488.37;26365 B07488.38;27041 \
      B07488.39;27180 B07488.40;30569 B07488.13;30626 B07488.14;31079 B07488.15;31145 B07488.1\
      6;28517 B07488.41;28638 B07488.42;29187 B07488.43;29331 B07488.44;31457 B07488.21;31511 \
      B07488.22;31831 B07488.23;31893 B07488.24;33433 B07488.45;33511 B07488.46;33971 B07488.4\
      7;34022 B07488.48;34100 B07488.29;34191 B07488.30;34282 B07488.31;34387 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06627 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-230123) 67108864, degreeTerms% "06627 1;06629 -\
    1;21901 -1;22324 -1;24265 -1;24407 -1;25830 -1;25955 -1;26710 -1;26975 -1;26197 -1;26365 -1;27\
    041 -1;27180 -1;30569 -1;30626 -1;31079 -1;31145 -1;32261 -1;32327 -1;32770 -1;32848 -1;33223 \
    -1;33301 -1;33873 -1;33928 -1;33433 -1;33511 -1;33971 -1;34022 -1;34100 -1;34191 -1;34282 -1;3\
    4387 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06629 B07488.0;21901 B07488.49;22324 B07488.50;24265 B07488.51;24407 B07488.52;25830 B07488.9;\
    25955 B07488.116;26710 B07488.11;26975 B07488.12;26197 B07488.37;26365 B07488.38;27041 B07488.\
    39;27180 B07488.40;30569 B07488.13;30626 B07488.14;31079 B07488.15;31145 B07488.16;32261 B0748\
    8.53;32327 B07488.54;32770 B07488.55;32848 B07488.56;33223 B07488.25;33301 B07488.26;33873 B07\
    488.27;33928 B07488.28;33433 B07488.45;33511 B07488.46;33971 B07488.47;34022 B07488.48;34100 B\
    07488.29;34191 B07488.30;34282 B07488.31;34387 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06627 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-370739) 67108864, degreeTerms% "06627 1;06\
    628 -1;24734 -1;25231 -1;24963 -1;25420 -1;27742 -1;28422 -1;27904 -1;29071 -1;28517 -1;28\
    638 -1;29187 -1;29331 -1;31457 -1;31511 -1;31831 -1;31893 -1;32261 -1;32327 -1;32770 -1;32\
    848 -1;33223 -1;33301 -1;33873 -1;33928 -1;33433 -1;33511 -1;33971 -1;34022 -1;34100 -1;34\
    191 -1;34282 -1;34387 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06628 B07488.0;24734 B07488.57;25231 B07488.58;24963 B07488.59;25420 B07488.95;27742 B074\
      88.17;28422 B07488.18;27904 B07488.19;29071 B07488.96;28517 B07488.41;28638 B07488.42;29\
      187 B07488.43;29331 B07488.44;31457 B07488.21;31511 B07488.22;31831 B07488.23;31893 B074\
      88.24;32261 B07488.53;32327 B07488.54;32770 B07488.55;32848 B07488.56;33223 B07488.25;33\
      301 B07488.26;33873 B07488.27;33928 B07488.28;33433 B07488.45;33511 B07488.46;33971 B074\
      88.47;34022 B07488.48;34100 B07488.29;34191 B07488.30;34282 B07488.31;34387 B07488.32"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02930 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-82403) 33554432, degreeTerms% "02930 1;02933 -\
    1;06640 -1;07986 -1;10251 -1;10829 -1;10690 -1;11399 -1;13774 -1;14213 -1;12675 -1;13237 -1;13\
    726 -1;14174 -1;14831 -1;15019 -1;15200 -1;15362 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02933 B07488.61;06640 B07488.62;07986 B07488.63;10251 B07488.102;10829 B07488.65;12675 B07488.\
    66;13237 B07488.67;13726 B07488.103;14174 B07488.119;10690 B07488.70;11399 B07488.71;13774 B07\
    488.72;14213 B07488.73;14831 B07488.74;15019 B07488.75;15200 B07488.76;15362 B07488.77"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02930 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-197093) 67108864, degreeTerms% "02930 1;02942 \
    -1;05744 -1;07986 -1;07952 -1;10829 -1;10142 -1;11399 -1;13292 -1;14213 -1;10054 -1;13237 -1;1\
    1303 -1;14174 -1;14601 -1;15019 -1;14957 -1;15362 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02942 B07488.61;05744 B07488.78;07952 B07488.79;07986 B07488.63;10829 B07488.65;10054 B07488.1\
    06;11303 B07488.120;13237 B07488.67;14174 B07488.119;10142 B07488.107;13292 B07488.83;11399 B0\
    7488.71;14213 B07488.73;14601 B07488.124;14957 B07488.85;15019 B07488.75;15362 B07488.77"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02930 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-710579) 67108864, degreeTerms% "02930 1;02937 \
    -1;06617 -1;10251 -1;07952 -1;10829 -1;12715 -1;13774 -1;13292 -1;14213 -1;10624 -1;13726 -1;1\
    1303 -1;14174 -1;14722 -1;15200 -1;14957 -1;15362 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02937 B07488.61;06617 B07488.86;07952 B07488.79;10251 B07488.102;10829 B07488.65;10624 B07488.\
    87;11303 B07488.120;13726 B07488.103;14174 B07488.119;12715 B07488.88;13292 B07488.83;13774 B0\
    7488.72;14213 B07488.73;14722 B07488.105;14957 B07488.85;15200 B07488.76;15362 B07488.77"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02930 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-37159) 4194304, degreeTerms% "02930 1;0293\
    1 -1;08870 -1;10690 -1;10142 -1;11399 -1;12715 -1;13774 -1;13292 -1;14213 -1;13460 -1;1483\
    1 -1;14601 -1;15019 -1;14722 -1;15200 -1;14957 -1;15362 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02931 B07488.61;08870 B07488.90;10142 B07488.107;12715 B07488.88;13292 B07488.83;10690 B07488.\
    70;11399 B07488.71;13774 B07488.72;14213 B07488.73;13460 B07488.91;14601 B07488.124;14722 B074\
    88.105;14957 B07488.85;14831 B07488.74;15019 B07488.75;15200 B07488.76;15362 B07488.77"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02930 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-227013) 33554432, degreeTerms% "02930 1;02932 \
    -1;08659 -1;12675 -1;10054 -1;13237 -1;10624 -1;13726 -1;11303 -1;14174 -1;13460 -1;14831 -1;1\
    4601 -1;15019 -1;14722 -1;15200 -1;14957 -1;15362 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02932 B07488.61;08659 B07488.92;10054 B07488.106;10624 B07488.87;11303 B07488.120;12675 B07488\
    .66;13237 B07488.67;13726 B07488.103;14174 B07488.119;13460 B07488.91;14601 B07488.124;14722 B\
    07488.105;14957 B07488.85;14831 B07488.74;15019 B07488.75;15200 B07488.76;15362 B07488.77"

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

end EN.Certificate.ReplayDegreeRows.Rows07632
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07648


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06634 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-628647) 67108864, degreeTerms% "06634 1;06640 -\
    1;16613 -1;17387 -1;18707 -1;19720 -1;18785 -1;19798 -1;23066 -1;23414 -1;22311 -1;24401 -1;25\
    949 -1;26968 -1;26367 -1;27186 -1;30627 -1;31146 -1;25232 -1;25422 -1;28423 -1;29073 -1;28644 \
    -1;29337 -1;31512 -1;31894 -1;32328 -1;32849 -1;33302 -1;33929 -1;33515 -1;34023 -1;34192 -1;3\
    4388 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06640 B07488.0;16613 B07488.93;17387 B07488.94;18707 B07488.115;19720 B07488.4;18785 B074\
      88.34;19798 B07488.36;23066 B07488.6;23414 B07488.8;22311 B07488.50;24401 B07488.52;2594\
      9 B07488.116;26968 B07488.12;26367 B07488.38;27186 B07488.40;30627 B07488.14;31146 B0748\
      8.16;25232 B07488.58;25422 B07488.95;28423 B07488.18;29073 B07488.96;28644 B07488.42;293\
      37 B07488.44;31512 B07488.22;31894 B07488.24;32328 B07488.54;32849 B07488.56;33302 B0748\
      8.26;33929 B07488.28;33515 B07488.46;34023 B07488.48;34192 B07488.30;34388 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06634 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-853219) 67108864, degreeTerms% "06634 1;06639 -\
    1;16993 -1;17387 -1;19501 -1;19720 -1;19599 -1;19798 -1;23321 -1;23414 -1;24256 -1;24401 -1;26\
    703 -1;26968 -1;27043 -1;27186 -1;31080 -1;31146 -1;24965 -1;25422 -1;27906 -1;29073 -1;29193 \
    -1;29337 -1;31832 -1;31894 -1;32771 -1;32849 -1;33874 -1;33929 -1;33972 -1;34023 -1;34283 -1;3\
    4388 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06639 B07488.0;16993 B07488.99;17387 B07488.94;19501 B07488.3;19720 B07488.4;19599 B07488\
      .35;19798 B07488.36;23321 B07488.7;23414 B07488.8;24256 B07488.51;24401 B07488.52;26703 \
      B07488.11;26968 B07488.12;27043 B07488.39;27186 B07488.40;31080 B07488.15;31146 B07488.1\
      6;24965 B07488.59;25422 B07488.95;27906 B07488.19;29073 B07488.96;29193 B07488.43;29337 \
      B07488.44;31832 B07488.23;31894 B07488.24;32771 B07488.55;32849 B07488.56;33874 B07488.2\
      7;33929 B07488.28;33972 B07488.47;34023 B07488.48;34283 B07488.31;34388 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06634 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-630655) 33554432, degreeTerms% "06634 1;06638 -\
    1;18429 -1;18707 -1;19501 -1;19720 -1;22799 -1;23066 -1;23321 -1;23414 -1;25832 -1;25949 -1;26\
    703 -1;26968 -1;30570 -1;30627 -1;31080 -1;31146 -1;27736 -1;28423 -1;27906 -1;29073 -1;31458 \
    -1;31512 -1;31832 -1;31894 -1;33224 -1;33302 -1;33874 -1;33929 -1;34101 -1;34192 -1;34283 -1;3\
    4388 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06638 B07488.0;18429 B07488.100;18707 B07488.115;19501 B07488.3;19720 B07488.4;22799 B07488.5;\
    23066 B07488.6;23321 B07488.7;23414 B07488.8;25832 B07488.9;25949 B07488.116;26703 B07488.11;2\
    6968 B07488.12;30570 B07488.13;30627 B07488.14;31080 B07488.15;31146 B07488.16;27736 B07488.10\
    1;28423 B07488.18;27906 B07488.19;29073 B07488.96;31458 B07488.21;31512 B07488.22;31832 B07488\
    .23;31894 B07488.24;33224 B07488.25;33302 B07488.26;33874 B07488.27;33929 B07488.28;34101 B074\
    88.29;34192 B07488.30;34283 B07488.31;34388 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06634 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-104531) 4194304, degreeTerms% "06634 1;0663\
    7 -1;18556 -1;18785 -1;19599 -1;19798 -1;22799 -1;23066 -1;23321 -1;23414 -1;26210 -1;2636\
    7 -1;27043 -1;27186 -1;30570 -1;30627 -1;31080 -1;31146 -1;28523 -1;28644 -1;29193 -1;2933\
    7 -1;31458 -1;31512 -1;31832 -1;31894 -1;33437 -1;33515 -1;33972 -1;34023 -1;34101 -1;3419\
    2 -1;34283 -1;34388 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06637 B07488.0;18556 B07488.33;18785 B07488.34;19599 B07488.35;19798 B07488.36;22799 B074\
      88.5;23066 B07488.6;23321 B07488.7;23414 B07488.8;26210 B07488.37;26367 B07488.38;27043 \
      B07488.39;27186 B07488.40;30570 B07488.13;30627 B07488.14;31080 B07488.15;31146 B07488.1\
      6;28523 B07488.41;28644 B07488.42;29193 B07488.43;29337 B07488.44;31458 B07488.21;31512 \
      B07488.22;31832 B07488.23;31894 B07488.24;33437 B07488.45;33515 B07488.46;33972 B07488.4\
      7;34023 B07488.48;34101 B07488.29;34192 B07488.30;34283 B07488.31;34388 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06634 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-720597) 67108864, degreeTerms% "06634 1;06636 -\
    1;21888 -1;22311 -1;24256 -1;24401 -1;25832 -1;25949 -1;26703 -1;26968 -1;26210 -1;26367 -1;27\
    043 -1;27186 -1;30570 -1;30627 -1;31080 -1;31146 -1;32262 -1;32328 -1;32771 -1;32849 -1;33224 \
    -1;33302 -1;33874 -1;33929 -1;33437 -1;33515 -1;33972 -1;34023 -1;34101 -1;34192 -1;34283 -1;3\
    4388 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06636 B07488.0;21888 B07488.49;22311 B07488.50;24256 B07488.51;24401 B07488.52;25832 B07488.9;\
    25949 B07488.116;26703 B07488.11;26968 B07488.12;26210 B07488.37;26367 B07488.38;27043 B07488.\
    39;27186 B07488.40;30570 B07488.13;30627 B07488.14;31080 B07488.15;31146 B07488.16;32262 B0748\
    8.53;32328 B07488.54;32771 B07488.55;32849 B07488.56;33224 B07488.25;33302 B07488.26;33874 B07\
    488.27;33929 B07488.28;33437 B07488.45;33515 B07488.46;33972 B07488.47;34023 B07488.48;34101 B\
    07488.29;34192 B07488.30;34283 B07488.31;34388 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06634 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-645781) 33554432, degreeTerms% "06634 1;06635 -\
    1;24735 -1;25232 -1;24965 -1;25422 -1;27736 -1;28423 -1;27906 -1;29073 -1;28523 -1;28644 -1;29\
    193 -1;29337 -1;31458 -1;31512 -1;31832 -1;31894 -1;32262 -1;32328 -1;32771 -1;32849 -1;33224 \
    -1;33302 -1;33874 -1;33929 -1;33437 -1;33515 -1;33972 -1;34023 -1;34101 -1;34192 -1;34283 -1;3\
    4388 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06635 B07488.0;24735 B07488.57;25232 B07488.58;24965 B07488.59;25422 B07488.95;27736 B07488.10\
    1;28423 B07488.18;27906 B07488.19;29073 B07488.96;28523 B07488.41;28644 B07488.42;29193 B07488\
    .43;29337 B07488.44;31458 B07488.21;31512 B07488.22;31832 B07488.23;31894 B07488.24;32262 B074\
    88.53;32328 B07488.54;32771 B07488.55;32849 B07488.56;33224 B07488.25;33302 B07488.26;33874 B0\
    7488.27;33929 B07488.28;33437 B07488.45;33515 B07488.46;33972 B07488.47;34023 B07488.48;34101 \
    B07488.29;34192 B07488.30;34283 B07488.31;34388 B07488.32"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02985 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-3881073) 67108864, degreeTerms% "02985 1;02988 \
    -1;06647 -1;08020 -1;10268 -1;10855 -1;10697 -1;11419 -1;13793 -1;14239 -1;12693 -1;13264 -1;1\
    3745 -1;14193 -1;14856 -1;15043 -1;15229 -1;15391 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02988 B07488.61;06647 B07488.62;08020 B07488.63;10268 B07488.102;10855 B07488.65;12693 B07488.\
    66;13264 B07488.67;13745 B07488.103;14193 B07488.119;10697 B07488.70;11419 B07488.71;13793 B07\
    488.72;14239 B07488.73;14856 B07488.74;15043 B07488.75;15229 B07488.76;15391 B07488.77"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02985 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-261731) 67108864, degreeTerms% "02985 1;02997 -\
    1;05770 -1;08020 -1;07972 -1;10855 -1;10154 -1;11419 -1;13311 -1;14239 -1;10108 -1;13264 -1;11\
    329 -1;14193 -1;14623 -1;15043 -1;14990 -1;15391 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02997 B07488.61;05770 B07488.78;07972 B07488.79;08020 B07488.63;10855 B07488.65;10108 B07488.1\
    06;11329 B07488.120;13264 B07488.67;14193 B07488.119;10154 B07488.107;13311 B07488.83;11419 B0\
    7488.71;14239 B07488.73;14623 B07488.124;14990 B07488.85;15043 B07488.75;15391 B07488.77"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02985 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-652971) 33554432, degreeTerms% "02985 1;02992 -\
    1;06533 -1;10268 -1;07972 -1;10855 -1;12635 -1;13793 -1;13311 -1;14239 -1;10589 -1;13745 -1;11\
    329 -1;14193 -1;14754 -1;15229 -1;14990 -1;15391 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02992 B07488.61;06533 B07488.86;07972 B07488.79;10268 B07488.102;10855 B07488.65;10589 B07488.\
    87;11329 B07488.120;13745 B07488.103;14193 B07488.119;12635 B07488.104;13311 B07488.83;13793 B\
    07488.72;14239 B07488.73;14754 B07488.105;14990 B07488.85;15229 B07488.76;15391 B07488.77"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02985 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-318385) 16777216, degreeTerms% "02985 1;02986 -\
    1;08744 -1;10697 -1;10154 -1;11419 -1;12635 -1;13793 -1;13311 -1;14239 -1;13486 -1;14856 -1;14\
    623 -1;15043 -1;14754 -1;15229 -1;14990 -1;15391 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02986 B07488.61;08744 B07488.90;10154 B07488.107;12635 B07488.104;13311 B07488.83;10697 B07488\
    .70;11419 B07488.71;13793 B07488.72;14239 B07488.73;13486 B07488.91;14623 B07488.124;14754 B07\
    488.105;14990 B07488.85;14856 B07488.74;15043 B07488.75;15229 B07488.76;15391 B07488.77"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02985 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (378077) 67108864, degreeTerms% "02985 1;02987 -\
    1;08708 -1;12693 -1;10108 -1;13264 -1;10589 -1;13745 -1;11329 -1;14193 -1;13486 -1;14856 -1;14\
    623 -1;15043 -1;14754 -1;15229 -1;14990 -1;15391 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02987 B07488.61;08708 B07488.92;10108 B07488.106;10589 B07488.87;11329 B07488.120;12693 B07488\
    .66;13264 B07488.67;13745 B07488.103;14193 B07488.119;13486 B07488.91;14623 B07488.124;14754 B\
    07488.105;14990 B07488.85;14856 B07488.74;15043 B07488.75;15229 B07488.76;15391 B07488.77"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06641 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-23459) 1048576, degreeTerms% "06641 1;0664\
    7 -1;16614 -1;17389 -1;18706 -1;19722 -1;18786 -1;19799 -1;23067 -1;23416 -1;22315 -1;2440\
    4 -1;25952 -1;26971 -1;26370 -1;27189 -1;30629 -1;31148 -1;25234 -1;25424 -1;28426 -1;2907\
    6 -1;28647 -1;29340 -1;31514 -1;31896 -1;32329 -1;32850 -1;33303 -1;33930 -1;33516 -1;3402\
    4 -1;34193 -1;34389 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06647 B07488.0;16614 B07488.93;17389 B07488.94;18706 B07488.2;19722 B07488.4;18786 B07488.34;1\
    9799 B07488.36;23067 B07488.6;23416 B07488.8;22315 B07488.50;24404 B07488.52;25952 B07488.116;\
    26971 B07488.12;26370 B07488.38;27189 B07488.40;30629 B07488.14;31148 B07488.16;25234 B07488.5\
    8;25424 B07488.95;28426 B07488.18;29076 B07488.96;28647 B07488.42;29340 B07488.44;31514 B07488\
    .22;31896 B07488.24;32329 B07488.54;32850 B07488.56;33303 B07488.26;33930 B07488.28;33516 B074\
    88.46;34024 B07488.48;34193 B07488.30;34389 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06641 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1611499) 67108864, degreeTerms% "06641 1;0\
    6646 -1;16998 -1;17389 -1;19502 -1;19722 -1;19600 -1;19799 -1;23322 -1;23416 -1;24261 -1;2\
    4404 -1;26706 -1;26971 -1;27046 -1;27189 -1;31084 -1;31148 -1;24969 -1;25424 -1;27911 -1;2\
    9076 -1;29196 -1;29340 -1;31836 -1;31896 -1;32772 -1;32850 -1;33875 -1;33930 -1;33973 -1;3\
    4024 -1;34284 -1;34389 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06646 B07488.0;16998 B07488.99;17389 B07488.94;19502 B07488.3;19722 B07488.4;19600 B07488\
      .35;19799 B07488.36;23322 B07488.7;23416 B07488.8;24261 B07488.51;24404 B07488.52;26706 \
      B07488.11;26971 B07488.12;27046 B07488.39;27189 B07488.40;31084 B07488.15;31148 B07488.1\
      6;24969 B07488.59;25424 B07488.95;27911 B07488.19;29076 B07488.96;29196 B07488.43;29340 \
      B07488.44;31836 B07488.23;31896 B07488.24;32772 B07488.55;32850 B07488.56;33875 B07488.2\
      7;33930 B07488.28;33973 B07488.47;34024 B07488.48;34284 B07488.31;34389 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06641 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (367167) 33554432, degreeTerms% "06641 1;06645 -\
    1;18423 -1;18706 -1;19502 -1;19722 -1;22800 -1;23067 -1;23322 -1;23416 -1;25829 -1;25952 -1;26\
    706 -1;26971 -1;30574 -1;30629 -1;31084 -1;31148 -1;27740 -1;28426 -1;27911 -1;29076 -1;31462 \
    -1;31514 -1;31836 -1;31896 -1;33225 -1;33303 -1;33875 -1;33930 -1;34102 -1;34193 -1;34284 -1;3\
    4389 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06645 B07488.0;18423 B07488.100;18706 B07488.2;19502 B07488.3;19722 B07488.4;22800 B07488.5;23\
    067 B07488.6;23322 B07488.7;23416 B07488.8;25829 B07488.9;25952 B07488.116;26706 B07488.11;269\
    71 B07488.12;30574 B07488.13;30629 B07488.14;31084 B07488.15;31148 B07488.16;27740 B07488.101;\
    28426 B07488.18;27911 B07488.19;29076 B07488.96;31462 B07488.21;31514 B07488.22;31836 B07488.2\
    3;31896 B07488.24;33225 B07488.25;33303 B07488.26;33875 B07488.27;33930 B07488.28;34102 B07488\
    .29;34193 B07488.30;34284 B07488.31;34389 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06641 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (31343) 16777216, degreeTerms% "06641 1;0664\
    4 -1;18550 -1;18786 -1;19600 -1;19799 -1;22800 -1;23067 -1;23322 -1;23416 -1;26207 -1;2637\
    0 -1;27046 -1;27189 -1;30574 -1;30629 -1;31084 -1;31148 -1;28526 -1;28647 -1;29196 -1;2934\
    0 -1;31462 -1;31514 -1;31836 -1;31896 -1;33438 -1;33516 -1;33973 -1;34024 -1;34102 -1;3419\
    3 -1;34284 -1;34389 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06644 B07488.0;18550 B07488.33;18786 B07488.34;19600 B07488.35;19799 B07488.36;22800 B074\
      88.5;23067 B07488.6;23322 B07488.7;23416 B07488.8;26207 B07488.37;26370 B07488.38;27046 \
      B07488.39;27189 B07488.40;30574 B07488.13;30629 B07488.14;31084 B07488.15;31148 B07488.1\
      6;28526 B07488.41;28647 B07488.42;29196 B07488.43;29340 B07488.44;31462 B07488.21;31514 \
      B07488.22;31836 B07488.23;31896 B07488.24;33438 B07488.45;33516 B07488.46;33973 B07488.4\
      7;34024 B07488.48;34102 B07488.29;34193 B07488.30;34284 B07488.31;34389 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06641 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1165389) 67108864, degreeTerms% "06641 1;0\
    6643 -1;21892 -1;22315 -1;24261 -1;24404 -1;25829 -1;25952 -1;26706 -1;26971 -1;26207 -1;2\
    6370 -1;27046 -1;27189 -1;30574 -1;30629 -1;31084 -1;31148 -1;32263 -1;32329 -1;32772 -1;3\
    2850 -1;33225 -1;33303 -1;33875 -1;33930 -1;33438 -1;33516 -1;33973 -1;34024 -1;34102 -1;3\
    4193 -1;34284 -1;34389 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06643 B07488.0;21892 B07488.49;22315 B07488.50;24261 B07488.51;24404 B07488.52;25829 B07488.9;\
    25952 B07488.116;26706 B07488.11;26971 B07488.12;26207 B07488.37;26370 B07488.38;27046 B07488.\
    39;27189 B07488.40;30574 B07488.13;30629 B07488.14;31084 B07488.15;31148 B07488.16;32263 B0748\
    8.53;32329 B07488.54;32772 B07488.55;32850 B07488.56;33225 B07488.25;33303 B07488.26;33875 B07\
    488.27;33930 B07488.28;33438 B07488.45;33516 B07488.46;33973 B07488.47;34024 B07488.48;34102 B\
    07488.29;34193 B07488.30;34284 B07488.31;34389 B07488.32"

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

end EN.Certificate.ReplayDegreeRows.Rows07648
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07664


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06641 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-2167179) 67108864, degreeTerms% "06641 1;06\
    642 -1;24740 -1;25234 -1;24969 -1;25424 -1;27740 -1;28426 -1;27911 -1;29076 -1;28526 -1;28\
    647 -1;29196 -1;29340 -1;31462 -1;31514 -1;31836 -1;31896 -1;32263 -1;32329 -1;32772 -1;32\
    850 -1;33225 -1;33303 -1;33875 -1;33930 -1;33438 -1;33516 -1;33973 -1;34024 -1;34102 -1;34\
    193 -1;34284 -1;34389 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06642 B07488.0;24740 B07488.57;25234 B07488.58;24969 B07488.59;25424 B07488.95;27740 B07488.10\
    1;28426 B07488.18;27911 B07488.19;29076 B07488.96;28526 B07488.41;28647 B07488.42;29196 B07488\
    .43;29340 B07488.44;31462 B07488.21;31514 B07488.22;31836 B07488.23;31896 B07488.24;32263 B074\
    88.53;32329 B07488.54;32772 B07488.55;32850 B07488.56;33225 B07488.25;33303 B07488.26;33875 B0\
    7488.27;33930 B07488.28;33438 B07488.45;33516 B07488.46;33973 B07488.47;34024 B07488.48;34102 \
    B07488.29;34193 B07488.30;34284 B07488.31;34389 B07488.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03061 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-32453) 4194304, degreeTerms% "03061 1;03064 -1;\
    06654 -1;08065 -1;10252 -1;10921 -1;10711 -1;11473 -1;13808 -1;14319 -1;12739 -1;13347 -1;1377\
    3 -1;14285 -1;14875 -1;15124 -1;15253 -1;15415 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03064 B07488.61;06654 B07488.62;08065 B07488.63;10252 B07488.112;10921 B07488.65;12739 B07488.\
    66;13347 B07488.67;13773 B07488.68;14285 B07488.119;10711 B07488.70;11473 B07488.71;13808 B074\
    88.113;14319 B07488.73;14875 B07488.111;15124 B07488.75;15253 B07488.76;15415 B07488.77"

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
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03061 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-243863) 16777216, degreeTerms% "03061 1;03073 -\
    1;05813 -1;08065 -1;08045 -1;10921 -1;10182 -1;11473 -1;13368 -1;14319 -1;10207 -1;13347 -1;11\
    457 -1;14285 -1;14635 -1;15124 -1;15104 -1;15415 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03073 B07488.61;05813 B07488.78;08045 B07488.79;08065 B07488.63;10921 B07488.65;10207 B07488.8\
    0;11457 B07488.120;13347 B07488.67;14285 B07488.119;10182 B07488.107;13368 B07488.83;11473 B07\
    488.71;14319 B07488.73;14635 B07488.84;15104 B07488.85;15124 B07488.75;15415 B07488.77"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03061 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-567867) 33554432, degreeTerms% "03061 1;03068 -\
    1;06512 -1;10252 -1;08045 -1;10921 -1;12589 -1;13808 -1;13368 -1;14319 -1;10582 -1;13773 -1;11\
    457 -1;14285 -1;14781 -1;15253 -1;15104 -1;15415 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03068 B07488.61;06512 B07488.86;08045 B07488.79;10252 B07488.112;10921 B07488.65;10582 B07488.\
    87;11457 B07488.120;13773 B07488.68;14285 B07488.119;12589 B07488.104;13368 B07488.83;13808 B0\
    7488.113;14319 B07488.73;14781 B07488.89;15104 B07488.85;15253 B07488.76;15415 B07488.77"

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
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03061 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-735027) 67108864, degreeTerms% "03061 1;03062 -\
    1;08716 -1;10711 -1;10182 -1;11473 -1;12589 -1;13808 -1;13368 -1;14319 -1;13522 -1;14875 -1;14\
    635 -1;15124 -1;14781 -1;15253 -1;15104 -1;15415 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03062 B07488.61;08716 B07488.90;10182 B07488.107;12589 B07488.104;13368 B07488.83;10711 B07488\
    .70;11473 B07488.71;13808 B07488.113;14319 B07488.73;13522 B07488.123;14635 B07488.84;14781 B0\
    7488.89;15104 B07488.85;14875 B07488.111;15124 B07488.75;15253 B07488.76;15415 B07488.77"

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
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03061 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1519133) 67108864, degreeTerms% "03061 1;03063 \
    -1;08904 -1;12739 -1;10207 -1;13347 -1;10582 -1;13773 -1;11457 -1;14285 -1;13522 -1;14875 -1;1\
    4635 -1;15124 -1;14781 -1;15253 -1;15104 -1;15415 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03063 B07488.61;08904 B07488.92;10207 B07488.80;10582 B07488.87;11457 B07488.120;12739 B07488.\
    66;13347 B07488.67;13773 B07488.68;14285 B07488.119;13522 B07488.123;14635 B07488.84;14781 B07\
    488.89;15104 B07488.85;14875 B07488.111;15124 B07488.75;15253 B07488.76;15415 B07488.77"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06648 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-436529) 67108864, degreeTerms% "06648 1;06654 -\
    1;16615 -1;17390 -1;18703 -1;19725 -1;18788 -1;19800 -1;23070 -1;23419 -1;22325 -1;24409 -1;25\
    954 -1;26980 -1;26379 -1;27195 -1;30630 -1;31149 -1;25237 -1;25426 -1;28432 -1;29080 -1;28653 \
    -1;29346 -1;31515 -1;31897 -1;32330 -1;32851 -1;33304 -1;33931 -1;33517 -1;34025 -1;34194 -1;3\
    4390 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06654 B07488.0;16615 B07488.93;17390 B07488.94;18703 B07488.2;19725 B07488.4;18788 B07488\
      .34;19800 B07488.36;23070 B07488.6;23419 B07488.8;22325 B07488.50;24409 B07488.52;25954 \
      B07488.10;26980 B07488.12;26379 B07488.38;27195 B07488.40;30630 B07488.14;31149 B07488.1\
      6;25237 B07488.58;25426 B07488.95;28432 B07488.18;29080 B07488.96;28653 B07488.42;29346 \
      B07488.44;31515 B07488.22;31897 B07488.24;32330 B07488.54;32851 B07488.56;33304 B07488.2\
      6;33931 B07488.28;33517 B07488.46;34025 B07488.48;34194 B07488.30;34390 B07488.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06648 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-305303) 16777216, degreeTerms% "06648 1;06653 -\
    1;17013 -1;17390 -1;19503 -1;19725 -1;19602 -1;19800 -1;23324 -1;23419 -1;24266 -1;24409 -1;26\
    715 -1;26980 -1;27050 -1;27195 -1;31094 -1;31149 -1;24983 -1;25426 -1;27931 -1;29080 -1;29202 \
    -1;29346 -1;31846 -1;31897 -1;32773 -1;32851 -1;33876 -1;33931 -1;33974 -1;34025 -1;34285 -1;3\
    4390 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06653 B07488.0;17013 B07488.99;17390 B07488.94;19503 B07488.3;19725 B07488.4;19602 B07488.35;1\
    9800 B07488.36;23324 B07488.7;23419 B07488.8;24266 B07488.117;24409 B07488.52;26715 B07488.11;\
    26980 B07488.12;27050 B07488.39;27195 B07488.40;31094 B07488.15;31149 B07488.16;24983 B07488.5\
    9;25426 B07488.95;27931 B07488.19;29080 B07488.96;29202 B07488.43;29346 B07488.44;31846 B07488\
    .23;31897 B07488.24;32773 B07488.55;32851 B07488.56;33876 B07488.27;33931 B07488.28;33974 B074\
    88.47;34025 B07488.48;34285 B07488.31;34390 B07488.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06648 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-16047) 2097152, degreeTerms% "06648 1;0665\
    2 -1;18419 -1;18703 -1;19503 -1;19725 -1;22803 -1;23070 -1;23324 -1;23419 -1;25828 -1;2595\
    4 -1;26715 -1;26980 -1;30584 -1;30630 -1;31094 -1;31149 -1;27753 -1;28432 -1;27931 -1;2908\
    0 -1;31472 -1;31515 -1;31846 -1;31897 -1;33226 -1;33304 -1;33876 -1;33931 -1;34103 -1;3419\
    4 -1;34285 -1;34390 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06652 B07488.0;18419 B07488.100;18703 B07488.2;19503 B07488.3;19725 B07488.4;22803 B07488\
      .5;23070 B07488.6;23324 B07488.7;23419 B07488.8;25828 B07488.9;25954 B07488.10;26715 B07\
      488.11;26980 B07488.12;30584 B07488.13;30630 B07488.14;31094 B07488.15;31149 B07488.16;2\
      7753 B07488.101;28432 B07488.18;27931 B07488.19;29080 B07488.96;31472 B07488.21;31515 B0\
      7488.22;31846 B07488.23;31897 B07488.24;33226 B07488.25;33304 B07488.26;33876 B07488.27;\
      33931 B07488.28;34103 B07488.29;34194 B07488.30;34285 B07488.31;34390 B07488.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06648 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-996645) 67108864, degreeTerms% "06648 1;06651 -\
    1;18547 -1;18788 -1;19602 -1;19800 -1;22803 -1;23070 -1;23324 -1;23419 -1;26206 -1;26379 -1;27\
    050 -1;27195 -1;30584 -1;30630 -1;31094 -1;31149 -1;28532 -1;28653 -1;29202 -1;29346 -1;31472 \
    -1;31515 -1;31846 -1;31897 -1;33439 -1;33517 -1;33974 -1;34025 -1;34103 -1;34194 -1;34285 -1;3\
    4390 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06651 B07488.0;18547 B07488.33;18788 B07488.34;19602 B07488.35;19800 B07488.36;22803 B074\
      88.5;23070 B07488.6;23324 B07488.7;23419 B07488.8;26206 B07488.37;26379 B07488.38;27050 \
      B07488.39;27195 B07488.40;30584 B07488.13;30630 B07488.14;31094 B07488.15;31149 B07488.1\
      6;28532 B07488.41;28653 B07488.42;29202 B07488.43;29346 B07488.44;31472 B07488.21;31515 \
      B07488.22;31846 B07488.23;31897 B07488.24;33439 B07488.45;33517 B07488.46;33974 B07488.4\
      7;34025 B07488.48;34103 B07488.29;34194 B07488.30;34285 B07488.31;34390 B07488.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06648 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-2029779) 33554432, degreeTerms% "06648 1;0\
    6650 -1;21902 -1;22325 -1;24266 -1;24409 -1;25828 -1;25954 -1;26715 -1;26980 -1;26206 -1;2\
    6379 -1;27050 -1;27195 -1;30584 -1;30630 -1;31094 -1;31149 -1;32264 -1;32330 -1;32773 -1;3\
    2851 -1;33226 -1;33304 -1;33876 -1;33931 -1;33439 -1;33517 -1;33974 -1;34025 -1;34103 -1;3\
    4194 -1;34285 -1;34390 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06650 B07488.0;21902 B07488.49;22325 B07488.50;24266 B07488.117;24409 B07488.52;25828 B07\
      488.9;25954 B07488.10;26715 B07488.11;26980 B07488.12;26206 B07488.37;26379 B07488.38;27\
      050 B07488.39;27195 B07488.40;30584 B07488.13;30630 B07488.14;31094 B07488.15;31149 B074\
      88.16;32264 B07488.53;32330 B07488.54;32773 B07488.55;32851 B07488.56;33226 B07488.25;33\
      304 B07488.26;33876 B07488.27;33931 B07488.28;33439 B07488.45;33517 B07488.46;33974 B074\
      88.47;34025 B07488.48;34103 B07488.29;34194 B07488.30;34285 B07488.31;34390 B07488.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06648 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-298461) 16777216, degreeTerms% "06648 1;06\
    649 -1;24755 -1;25237 -1;24983 -1;25426 -1;27753 -1;28432 -1;27931 -1;29080 -1;28532 -1;28\
    653 -1;29202 -1;29346 -1;31472 -1;31515 -1;31846 -1;31897 -1;32264 -1;32330 -1;32773 -1;32\
    851 -1;33226 -1;33304 -1;33876 -1;33931 -1;33439 -1;33517 -1;33974 -1;34025 -1;34103 -1;34\
    194 -1;34285 -1;34390 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06649 B07488.0;24755 B07488.57;25237 B07488.58;24983 B07488.59;25426 B07488.95;27753 B07488.10\
    1;28432 B07488.18;27931 B07488.19;29080 B07488.96;28532 B07488.41;28653 B07488.42;29202 B07488\
    .43;29346 B07488.44;31472 B07488.21;31515 B07488.22;31846 B07488.23;31897 B07488.24;32264 B074\
    88.53;32330 B07488.54;32773 B07488.55;32851 B07488.56;33226 B07488.25;33304 B07488.26;33876 B0\
    7488.27;33931 B07488.28;33439 B07488.45;33517 B07488.46;33974 B07488.47;34025 B07488.48;34103 \
    B07488.29;34194 B07488.30;34285 B07488.31;34390 B07488.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03104 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-606389) 33554432, degreeTerms% "03104 1;03109 \
    -1;06661 -1;08072 -1;10417 -1;11486 -1;10480 -1;11531 -1;13832 -1;14332 -1;12880 -1;14496 -1;1\
    4687 -1;15132 -1;14832 -1;15203 -1;15457 -1;15637 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03109 B07488.127;06661 B07488.128;08072 B07488.129;10417 B07488.130;11486 B07488.131;10480 B07\
    488.132;11531 B07488.133;13832 B07488.134;14332 B07488.135;12880 B07488.136;14496 B07488.137;1\
    4687 B07488.138;15132 B07488.139;14832 B07488.140;15203 B07488.141;15457 B07488.142;15637 B074\
    88.143"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03104 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-252259) 33554432, degreeTerms% "03104 1;03108 \
    -1;06771 -1;08072 -1;10625 -1;11486 -1;10709 -1;11531 -1;13970 -1;14332 -1;13008 -1;14496 -1;1\
    4723 -1;15132 -1;14873 -1;15203 -1;15486 -1;15637 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03108 B07488.127;06771 B07488.144;08072 B07488.129;10625 B07488.145;11486 B07488.131;10709 B07\
    488.146;11531 B07488.133;13970 B07488.147;14332 B07488.135;13008 B07488.148;14496 B07488.137;1\
    4723 B07488.149;15132 B07488.139;14873 B07488.150;15203 B07488.141;15486 B07488.151;15637 B074\
    88.143"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03104 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1135965) 33554432, degreeTerms% "03104 1;0\
    3107 -1;08342 -1;10417 -1;10625 -1;11486 -1;10998 -1;13832 -1;13970 -1;14332 -1;11118 -1;1\
    4687 -1;14723 -1;15132 -1;11789 -1;15457 -1;15486 -1;15637 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03107 B07488.127;08342 B07488.152;10417 B07488.130;10625 B07488.145;11486 B07488.131;10998 B07\
    488.153;13832 B07488.134;13970 B07488.147;14332 B07488.135;11118 B07488.154;14687 B07488.138;1\
    4723 B07488.149;15132 B07488.139;11789 B07488.155;15457 B07488.142;15486 B07488.151;15637 B074\
    88.143"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03104 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-190639) 16777216, degreeTerms% "03104 1;03106 \
    -1;08443 -1;10480 -1;10709 -1;11531 -1;10998 -1;13832 -1;13970 -1;14332 -1;11246 -1;14832 -1;1\
    4873 -1;15203 -1;11789 -1;15457 -1;15486 -1;15637 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03106 B07488.127;08443 B07488.156;10480 B07488.132;10709 B07488.146;11531 B07488.133;10998 B07\
    488.153;13832 B07488.134;13970 B07488.147;14332 B07488.135;11246 B07488.157;14832 B07488.140;1\
    4873 B07488.150;15203 B07488.141;11789 B07488.155;15457 B07488.142;15486 B07488.151;15637 B074\
    88.143"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07664
end
end
