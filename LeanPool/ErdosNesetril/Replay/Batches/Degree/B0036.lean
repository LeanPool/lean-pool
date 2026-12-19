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
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.Extensions
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.P001
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.P002
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.P005
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreePattern
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedTerms
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeDirect
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum3
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum4
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part006
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Replay.Keys.P001
public import LeanPool.ErdosNesetril.Replay.Keys.P002
public import LeanPool.ErdosNesetril.Replay.Keys.P003
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part004
public import LeanPool.ErdosNesetril.Replay.Keys.P021

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section

/- ENReplay.Batches.Degree.B0036 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows02304


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00910 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-28061) 8388608, degreeTerms% "00910 1;00911 -1;\
    04798 -1;04870 -1;05593 -1;05756 -1;05513 -1;05714 -1;06678 -1;06878 -1;07229 -1;07339 -1;0775\
    9 -1;07959 -1;07726 -1;07926 -1;08081 -1;08171 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00911 P001.0523;04798 P001.0579;04870 P001.0546;05513 P001.0558;05714 P001.0547;05593 P001.056\
    4;05756 P001.0548;06678 P001.0559;06878 P001.0549;07229 P001.0568;07339 P001.0550;07726 P001.0\
    560;07926 P001.0551;07759 P001.0565;07959 P001.0552;08081 P001.0561;08171 P001.0553"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04004 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-157545) 33554432, degreeTerms% "04004 1;04010 -\
    1;15981 -1;16053 -1;16313 -1;16493 -1;16361 -1;16595 -1;17707 -1;17833 -1;16753 -1;16987 -1;18\
    173 -1;18577 -1;18262 -1;18689 -1;19163 -1;19682 -1;16759 -1;16994 -1;18174 -1;18578 -1;18263 \
    -1;18690 -1;19164 -1;19683 -1;19428 -1;19498 -1;20080 -1;20400 -1;20182 -1;20450 -1;20540 -1;2\
    0646 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04010 P002.0652;15981 P005.1612;16053 P005.1613;16313 P005.1614;16493 P005.1615;16361 P005.161\
    6;16595 P005.1617;17707 P005.1618;17833 P005.1619;16753 P005.1620;16987 P005.1621;18173 P005.1\
    622;18577 P005.1623;18262 P005.1624;18689 P005.1625;19163 P005.1626;19682 P005.1627;16759 P005\
    .1628;16994 P005.1629;18174 P005.1630;18578 P005.1631;18263 P005.1683;18690 P005.1684;19164 P0\
    05.1634;19683 P005.1635;19428 P005.1636;19498 P005.1637;20080 P005.1638;20400 P005.1639;20182 \
    P005.1640;20450 P005.1641;20540 P005.1642;20646 P005.1643"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.DegreeTransfer.Extensions.x4Mask123At0
      witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04004 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (90379) 67108864, degreeTerms% "04004 1;0400\
    9 -1;16026 -1;16053 -1;16445 -1;16493 -1;16534 -1;16595 -1;17795 -1;17833 -1;16918 -1;1698\
    7 -1;18477 -1;18577 -1;18643 -1;18689 -1;19616 -1;19682 -1;16925 -1;16994 -1;18478 -1;1857\
    8 -1;18651 -1;18690 -1;19617 -1;19683 -1;19010 -1;19498 -1;20371 -1;20400 -1;20423 -1;2045\
    0 -1;20588 -1;20646 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04009 P002.0652;16026 P005.1644;16053 P005.1613;16445 P005.1645;16493 P005.1615;16534 P005.164\
    6;16595 P005.1617;17795 P005.1647;17833 P005.1619;16918 P005.1648;16987 P005.1621;18477 P005.1\
    649;18577 P005.1623;18643 P005.1650;18689 P005.1625;19616 P005.1651;19682 P005.1627;16925 P005\
    .1652;16994 P005.1629;18478 P005.1653;18578 P005.1631;18651 P005.1654;18690 P005.1684;19617 P0\
    05.1655;19683 P005.1635;19010 P005.1656;19498 P005.1637;20371 P005.1657;20400 P005.1639;20423 \
    P005.1658;20450 P005.1641;20588 P005.1659;20646 P005.1643"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.DegreeTransfer.Extensions.x4Mask123At1
      witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04004 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-559451) 33554432, degreeTerms% "04004 1;04008 -\
    1;16232 -1;16313 -1;16445 -1;16493 -1;17681 -1;17707 -1;17795 -1;17833 -1;18092 -1;18173 -1;18\
    477 -1;18577 -1;19108 -1;19163 -1;19616 -1;19682 -1;18093 -1;18174 -1;18478 -1;18578 -1;19109 \
    -1;19164 -1;19617 -1;19683 -1;20041 -1;20080 -1;20371 -1;20400 -1;20492 -1;20540 -1;20588 -1;2\
    0646 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04008 P002.0652;16232 P005.1685;16313 P005.1614;16445 P005.1645;16493 P005.1615;17681 P005.168\
    6;17707 P005.1618;17795 P005.1647;17833 P005.1619;18092 P005.1662;18173 P005.1622;18477 P005.1\
    649;18577 P005.1623;19108 P005.1663;19163 P005.1626;19616 P005.1651;19682 P005.1627;18093 P005\
    .1664;18174 P005.1630;18478 P005.1653;18578 P005.1631;19109 P005.1665;19164 P005.1634;19617 P0\
    05.1655;19683 P005.1635;20041 P005.1666;20080 P005.1638;20371 P005.1657;20400 P005.1639;20492 \
    P005.1667;20540 P005.1642;20588 P005.1659;20646 P005.1643"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.DegreeTransfer.Extensions.x4Mask123At2
      witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04004 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-322471) 33554432, degreeTerms% "04004 1;04007 -\
    1;16289 -1;16361 -1;16534 -1;16595 -1;17681 -1;17707 -1;17795 -1;17833 -1;18225 -1;18262 -1;18\
    643 -1;18689 -1;19108 -1;19163 -1;19616 -1;19682 -1;18232 -1;18263 -1;18651 -1;18690 -1;19109 \
    -1;19164 -1;19617 -1;19683 -1;20143 -1;20182 -1;20423 -1;20450 -1;20492 -1;20540 -1;20588 -1;2\
    0646 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04007 P002.0652;16289 P005.1668;16361 P005.1616;16534 P005.1646;16595 P005.1617;17681 P005.168\
    6;17707 P005.1618;17795 P005.1647;17833 P005.1619;18225 P005.1669;18262 P005.1624;18643 P005.1\
    650;18689 P005.1625;19108 P005.1663;19163 P005.1626;19616 P005.1651;19682 P005.1627;18232 P005\
    .1670;18263 P005.1683;18651 P005.1654;18690 P005.1684;19109 P005.1665;19164 P005.1634;19617 P0\
    05.1655;19683 P005.1635;20143 P005.1671;20182 P005.1640;20423 P005.1658;20450 P005.1641;20492 \
    P005.1667;20540 P005.1642;20588 P005.1659;20646 P005.1643"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.DegreeTransfer.Extensions.x4Mask123At3
      witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04004 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-849271) 33554432, degreeTerms% "04004 1;04006 -\
    1;16702 -1;16753 -1;16918 -1;16987 -1;18092 -1;18173 -1;18477 -1;18577 -1;18225 -1;18262 -1;18\
    643 -1;18689 -1;19108 -1;19163 -1;19616 -1;19682 -1;18955 -1;19428 -1;19010 -1;19498 -1;20041 \
    -1;20080 -1;20371 -1;20400 -1;20143 -1;20182 -1;20423 -1;20450 -1;20492 -1;20540 -1;20588 -1;2\
    0646 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04006 P002.0652;16702 P005.1673;16753 P005.1620;16918 P005.1648;16987 P005.1621;18092 P005.166\
    2;18173 P005.1622;18477 P005.1649;18577 P005.1623;18225 P005.1669;18262 P005.1624;18643 P005.1\
    650;18689 P005.1625;19108 P005.1663;19163 P005.1626;19616 P005.1651;19682 P005.1627;18955 P005\
    .1674;19428 P005.1636;19010 P005.1656;19498 P005.1637;20041 P005.1666;20080 P005.1638;20371 P0\
    05.1657;20400 P005.1639;20143 P005.1671;20182 P005.1640;20423 P005.1658;20450 P005.1641;20492 \
    P005.1667;20540 P005.1642;20588 P005.1659;20646 P005.1643"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.DegreeTransfer.Extensions.x4Mask123At4
      witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04004 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-354271) 67108864, degreeTerms% "04004 1;04005 -\
    1;16708 -1;16759 -1;16925 -1;16994 -1;18093 -1;18174 -1;18478 -1;18578 -1;18232 -1;18263 -1;18\
    651 -1;18690 -1;19109 -1;19164 -1;19617 -1;19683 -1;18955 -1;19428 -1;19010 -1;19498 -1;20041 \
    -1;20080 -1;20371 -1;20400 -1;20143 -1;20182 -1;20423 -1;20450 -1;20492 -1;20540 -1;20588 -1;2\
    0646 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04005 P002.0652;16708 P005.1675;16759 P005.1628;16925 P005.1652;16994 P005.1629;18093 P005.166\
    4;18174 P005.1630;18478 P005.1653;18578 P005.1631;18232 P005.1670;18263 P005.1683;18651 P005.1\
    654;18690 P005.1684;19109 P005.1665;19164 P005.1634;19617 P005.1655;19683 P005.1635;18955 P005\
    .1674;19428 P005.1636;19010 P005.1656;19498 P005.1637;20041 P005.1666;20080 P005.1638;20371 P0\
    05.1657;20400 P005.1639;20143 P005.1671;20182 P005.1640;20423 P005.1658;20450 P005.1641;20492 \
    P005.1667;20540 P005.1642;20588 P005.1659;20646 P005.1643"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.DegreeTransfer.Extensions.x4Mask123At5
      witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[0, 1, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00097 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (270851) 16777216, degreeTerms% "00097 1;0009\
    8 -1;00395 -1;00657 -1;00558 -1;00705 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00098 P001.0443;00395 P001.0483;00558 P001.0482;00657 P001.0479;00705 P001.0480"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[0, 1, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00097 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (18789) 16777216, degreeTerms% "00097 1;00099 -1;\
    00388 -1;00657 -1;00555 -1;00705 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00099 P001.0443;00388 P001.0477;00555 P001.0478;00657 P001.0479;00705 P001.0480"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[0, 1, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00097 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1100527) 67108864, degreeTerms% "00097 1;00105 \
    -1;00316 -1;00558 -1;00555 -1;00705 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00105 P001.0443;00316 P001.0481;00555 P001.0478;00558 P001.0482;00705 P001.0480"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00370 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-654281) 67108864, degreeTerms% "00370 1;00372 \
    -1;01215 -1;01592 -1;02095 -1;02333 -1;02749 -1;03009 -1;03202 -1;03448 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00372 P001.0481;01215 P001.0535;01592 P001.0525;02095 P001.0532;02333 P001.0526;02749 P001.053\
    6;03009 P001.0529;03202 P001.0534;03448 P001.0530"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00370 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-12893) 2097152, degreeTerms% "00370 1;0038\
    8 -1;00931 -1;01592 -1;01508 -1;02333 -1;02463 -1;03009 -1;02884 -1;03448 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00388 P001.0481;00931 P001.0523;01508 P001.0524;01592 P001.0525;02333 P001.0526;02463 P001.052\
    7;02884 P001.0528;03009 P001.0529;03448 P001.0530"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00370 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (786079) 33554432, degreeTerms% "00370 1;00378 -\
    1;01129 -1;02095 -1;01508 -1;02333 -1;02588 -1;03202 -1;02884 -1;03448 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00378 P001.0481;01129 P001.0531;01508 P001.0524;02095 P001.0532;02333 P001.0526;02588 P001.053\
    3;02884 P001.0528;03202 P001.0534;03448 P001.0530"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00370 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-34961) 67108864, degreeTerms% "00370 1;00371 -\
    1;01996 -1;02749 -1;02463 -1;03009 -1;02588 -1;03202 -1;02884 -1;03448 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00371 P001.0481;01996 P001.0537;02463 P001.0527;02588 P001.0533;02884 P001.0528;02749 P001.053\
    6;03009 P001.0529;03202 P001.0534;03448 P001.0530"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00386 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-420755) 33554432, degreeTerms% "00386 1;00395 \
    -1;00938 -1;01597 -1;01517 -1;02342 -1;02473 -1;03018 -1;02898 -1;03460 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00395 P001.0481;00938 P001.0523;01517 P001.0524;01597 P001.0525;02342 P001.0526;02473 P001.052\
    7;02898 P001.0528;03018 P001.0529;03460 P001.0530"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00386 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-873411) 33554432, degreeTerms% "00386 1;00388 \
    -1;01216 -1;01597 -1;02104 -1;02342 -1;02750 -1;03018 -1;03214 -1;03460 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00388 P001.0481;01216 P001.0535;01597 P001.0525;02104 P001.0532;02342 P001.0526;02750 P001.053\
    6;03018 P001.0529;03214 P001.0534;03460 P001.0530"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02304
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02320


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00386 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1377197) 67108864, degreeTerms% "00386 1;00391 \
    -1;01133 -1;01517 -1;02104 -1;02342 -1;02597 -1;02898 -1;03214 -1;03460 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00391 P001.0481;01133 P001.0531;01517 P001.0524;02104 P001.0532;02342 P001.0526;02597 P001.053\
    3;02898 P001.0528;03214 P001.0534;03460 P001.0530"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00386 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (14401) 67108864, degreeTerms% "00386 1;00387 -1;\
    02003 -1;02473 -1;02750 -1;03018 -1;02597 -1;02898 -1;03214 -1;03460 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00387 P001.0481;02003 P001.0537;02473 P001.0527;02597 P001.0533;02898 P001.0528;02750 P001.053\
    6;03018 P001.0529;03214 P001.0534;03460 P001.0530"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01211 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-303035) 67108864, degreeTerms% "01211 1;01215 -\
    1;04016 -1;04296 -1;05289 -1;05929 -1;05608 -1;06542 -1;08410 -1;08994 -1;06129 -1;06541 -1;08\
    738 -1;08993 -1;09705 -1;10274 -1;10675 -1;10908 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01215 P002.0680;04016 P002.0681;04296 P002.0653;05289 P002.0669;05929 P002.0655;06129 P002.067\
    7;06541 P002.0657;08738 P002.0671;08993 P002.0659;05608 P002.0682;06542 P002.0661;08410 P002.0\
    673;08994 P002.0663;09705 P002.0692;10274 P002.0687;10675 P002.0675;10908 P002.0667"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01211 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (505993) 33554432, degreeTerms% "01211 1;0121\
    6 -1;04015 -1;04296 -1;05288 -1;05929 -1;06130 -1;06542 -1;08739 -1;08994 -1;05607 -1;0654\
    1 -1;08409 -1;08993 -1;09703 -1;10274 -1;10674 -1;10908 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01216 P002.0651;04015 P002.0652;04296 P002.0653;05288 P002.0654;05929 P002.0655;05607 P002.065\
    6;06541 P002.0657;08409 P002.0658;08993 P002.0659;06130 P002.0660;06542 P002.0661;08739 P002.0\
    662;08994 P002.0663;09703 P002.0686;10274 P002.0687;10674 P002.0666;10908 P002.0667"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01211 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-61505) 16777216, degreeTerms% "01211 1;0121\
    4 -1;04912 -1;05289 -1;05288 -1;05929 -1;08252 -1;08410 -1;08739 -1;08994 -1;08249 -1;0873\
    8 -1;08409 -1;08993 -1;10390 -1;10675 -1;10674 -1;10908 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01214 P002.0680;04912 P002.0690;05288 P002.0654;05289 P002.0669;05929 P002.0655;08249 P002.068\
    9;08409 P002.0658;08738 P002.0671;08993 P002.0659;08252 P002.0691;08739 P002.0662;08410 P002.0\
    673;08994 P002.0663;10390 P002.0674;10674 P002.0666;10675 P002.0675;10908 P002.0667"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01211 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-2379383) 67108864, degreeTerms% "01211 1;01212 \
    -1;05142 -1;05608 -1;06130 -1;06542 -1;08252 -1;08410 -1;08739 -1;08994 -1;09585 -1;09705 -1;0\
    9703 -1;10274 -1;10390 -1;10675 -1;10674 -1;10908 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01212 P002.0680;05142 P002.0683;06130 P002.0660;05608 P002.0682;06542 P002.0661;08252 P002.069\
    1;08739 P002.0662;08410 P002.0673;08994 P002.0663;09585 P002.0678;09703 P002.0686;09705 P002.0\
    692;10274 P002.0687;10390 P002.0674;10674 P002.0666;10675 P002.0675;10908 P002.0667"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01211 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-201933) 33554432, degreeTerms% "01211 1;01213 -\
    1;05140 -1;06129 -1;05607 -1;06541 -1;08249 -1;08738 -1;08409 -1;08993 -1;09585 -1;09705 -1;09\
    703 -1;10274 -1;10390 -1;10675 -1;10674 -1;10908 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01213 P002.0680;05140 P002.0676;05607 P002.0656;06129 P002.0677;06541 P002.0657;08249 P002.068\
    9;08409 P002.0658;08738 P002.0671;08993 P002.0659;09585 P002.0678;09703 P002.0686;09705 P002.0\
    692;10274 P002.0687;10390 P002.0674;10674 P002.0666;10675 P002.0675;10908 P002.0667"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00929 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-59679) 16777216, degreeTerms% "00929 1;0093\
    8 -1;03851 -1;04172 -1;04147 -1;04661 -1;04876 -2;05777 -2;05728 -2;06906 -2;07352 -1;0797\
    8 -1;07945 -1;08193 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00938 P001.0523;03851 P001.0538;04147 P001.0539;04172 P001.0540;04661 P001.0541;04876 P001.054\
    2;05728 P001.0543;05777 P001.0544;06906 P001.0545;04876 P001.0546;05728 P001.0547;05777 P001.0\
    548;06906 P001.0549;07352 P001.0550;07945 P001.0551;07978 P001.0552;08193 P001.0553"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00929 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-504211) 67108864, degreeTerms% "00929 1;00931 -\
    1;04015 -1;04172 -1;04581 -1;04661 -1;05607 -2;05777 -2;06706 -2;06906 -2;07778 -1;07978 -1;08\
    103 -1;08193 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00931 P001.0523;04015 P001.0562;04172 P001.0540;04581 P001.0555;04661 P001.0541;05607 P001.056\
    3;05777 P001.0544;06706 P001.0557;06906 P001.0545;05607 P001.0564;05777 P001.0548;06706 P001.0\
    559;06906 P001.0549;07778 P001.0565;07978 P001.0552;08103 P001.0561;08193 P001.0553"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00929 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (1473793) 67108864, degreeTerms% "00929 1;00934 -\
    1;03989 -1;04147 -1;04581 -1;04661 -1;05527 -2;05728 -2;06706 -2;06906 -2;07745 -1;07945 -1;08\
    103 -1;08193 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00934 P001.0523;03989 P001.0554;04147 P001.0539;04581 P001.0555;04661 P001.0541;05527 P001.055\
    6;05728 P001.0543;06706 P001.0557;06906 P001.0545;05527 P001.0558;05728 P001.0547;06706 P001.0\
    559;06906 P001.0549;07745 P001.0560;07945 P001.0551;08103 P001.0561;08193 P001.0553"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00929 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (8475) 4194304, degreeTerms% "00929 1;00930 -1;0\
    4812 -1;04876 -1;05607 -1;05777 -1;05527 -1;05728 -1;06706 -1;06906 -1;07242 -1;07352 -1;0777\
    8 -1;07978 -1;07745 -1;07945 -1;08103 -1;08193 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00930 P001.0566;04812 P001.0567;04876 P001.0542;05527 P001.0556;05728 P001.0543;05607 P001.056\
    3;05777 P001.0544;06706 P001.0557;06906 P001.0545;07242 P001.0568;07352 P001.0550;07745 P001.0\
    560;07945 P001.0551;07778 P001.0565;07978 P001.0552;08103 P001.0561;08193 P001.0553"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (8475) 4194304, degreeTerms% "00929 1;00930 -1;0\
    4812 -1;04876 -1;05607 -1;05777 -1;05527 -1;05728 -1;06706 -1;06906 -1;07242 -1;07352 -1;0777\
    8 -1;07978 -1;07745 -1;07945 -1;08103 -1;08193 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04011 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-725113) 67108864, degreeTerms% "04011 1;04016 \
    -1;15982 -1;16054 -1;16314 -1;16494 -1;16363 -1;16598 -1;17708 -1;17835 -1;16760 -2;16996 -2;1\
    8175 -2;18580 -2;18267 -2;18695 -2;19168 -2;19688 -2;19415 -1;19485 -1;20083 -1;20403 -1;2018\
    6 -1;20454 -1;20541 -1;20647 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04016 P002.0652;15982 P005.1612;16054 P005.1613;16314 P005.1614;16494 P005.1615;16363 P005.161\
    6;16598 P005.1617;17708 P005.1618;17835 P005.1619;16760 P005.1620;16996 P005.1621;18175 P005.1\
    622;18580 P005.1623;18267 P005.1681;18695 P005.1682;19168 P005.1626;19688 P005.1627;16760 P005\
    .1628;16996 P005.1629;18175 P005.1630;18580 P005.1631;18267 P005.1683;18695 P005.1684;19168 P0\
    05.1634;19688 P005.1635;19415 P005.1636;19485 P005.1637;20083 P005.1638;20403 P005.1639;20186 \
    P005.1640;20454 P005.1641;20541 P005.1642;20647 P005.1643"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.DegreeTransfer.Extensions.x4Mask123At0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04011 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-97305) 67108864, degreeTerms% "04011 1;04015 -\
    1;16027 -1;16054 -1;16446 -1;16494 -1;16536 -1;16598 -1;17797 -1;17835 -1;16926 -2;16996 -2;18\
    480 -2;18580 -2;18654 -2;18695 -2;19622 -2;19688 -2;19002 -1;19485 -1;20374 -1;20403 -1;20427 \
    -1;20454 -1;20589 -1;20647 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04015 P002.0652;16027 P005.1644;16054 P005.1613;16446 P005.1645;16494 P005.1615;16536 P005.164\
    6;16598 P005.1617;17797 P005.1647;17835 P005.1619;16926 P005.1648;16996 P005.1621;18480 P005.1\
    649;18580 P005.1623;18654 P005.1650;18695 P005.1682;19622 P005.1651;19688 P005.1627;16926 P005\
    .1652;16996 P005.1629;18480 P005.1653;18580 P005.1631;18654 P005.1654;18695 P005.1684;19622 P0\
    05.1655;19688 P005.1635;19002 P005.1656;19485 P005.1637;20374 P005.1657;20403 P005.1639;20427 \
    P005.1658;20454 P005.1641;20589 P005.1659;20647 P005.1643"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.DegreeTransfer.Extensions.x4Mask123At1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04011 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (567905) 67108864, degreeTerms% "04011 1;04014 -\
    1;16233 -1;16314 -1;16446 -1;16494 -1;17682 -1;17708 -1;17797 -1;17835 -1;18094 -2;18175 -2;18\
    480 -2;18580 -2;19113 -2;19168 -2;19622 -2;19688 -2;20044 -1;20083 -1;20374 -1;20403 -1;20493 \
    -1;20541 -1;20589 -1;20647 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04014 P002.0652;16233 P005.1685;16314 P005.1614;16446 P005.1645;16494 P005.1615;17682 P005.168\
    6;17708 P005.1618;17797 P005.1647;17835 P005.1619;18094 P005.1662;18175 P005.1622;18480 P005.1\
    649;18580 P005.1623;19113 P005.1663;19168 P005.1626;19622 P005.1651;19688 P005.1627;18094 P005\
    .1664;18175 P005.1630;18480 P005.1653;18580 P005.1631;19113 P005.1665;19168 P005.1634;19622 P0\
    05.1655;19688 P005.1635;20044 P005.1666;20083 P005.1638;20374 P005.1657;20403 P005.1639;20493 \
    P005.1667;20541 P005.1642;20589 P005.1659;20647 P005.1643"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.DegreeTransfer.Extensions.x4Mask123At2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04011 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (82703) 33554432, degreeTerms% "04011 1;0401\
    3 -1;16292 -1;16363 -1;16536 -1;16598 -1;17682 -1;17708 -1;17797 -1;17835 -1;18234 -2;1826\
    7 -2;18654 -2;18695 -2;19113 -2;19168 -2;19622 -2;19688 -2;20147 -1;20186 -1;20427 -1;2045\
    4 -1;20493 -1;20541 -1;20589 -1;20647 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04013 P002.0652;16292 P005.1668;16363 P005.1616;16536 P005.1646;16598 P005.1617;17682 P005.168\
    6;17708 P005.1618;17797 P005.1647;17835 P005.1619;18234 P005.1669;18267 P005.1681;18654 P005.1\
    650;18695 P005.1682;19113 P005.1663;19168 P005.1626;19622 P005.1651;19688 P005.1627;18234 P005\
    .1670;18267 P005.1683;18654 P005.1654;18695 P005.1684;19113 P005.1665;19168 P005.1634;19622 P0\
    05.1655;19688 P005.1635;20147 P005.1671;20186 P005.1640;20427 P005.1658;20454 P005.1641;20493 \
    P005.1667;20541 P005.1642;20589 P005.1659;20647 P005.1643"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.DegreeTransfer.Extensions.x4Mask123At3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02320
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02336


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04011 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (1199) 8388608, degreeTerms% "04011 1;04012 -1;16\
    709 -1;16760 -1;16926 -1;16996 -1;18094 -1;18175 -1;18480 -1;18580 -1;18234 -1;18267 -1;18654 \
    -1;18695 -1;19113 -1;19168 -1;19622 -1;19688 -1;18947 -1;19415 -1;19002 -1;19485 -1;20044 -1;2\
    0083 -1;20374 -1;20403 -1;20147 -1;20186 -1;20427 -1;20454 -1;20493 -1;20541 -1;20589 -1;2064\
    7 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04012 P005.1672;16709 P005.1673;16760 P005.1620;16926 P005.1648;16996 P005.1621;18094 P005.166\
    2;18175 P005.1622;18480 P005.1649;18580 P005.1623;18234 P005.1669;18267 P005.1681;18654 P005.1\
    650;18695 P005.1682;19113 P005.1663;19168 P005.1626;19622 P005.1651;19688 P005.1627;18947 P005\
    .1674;19415 P005.1636;19002 P005.1656;19485 P005.1637;20044 P005.1666;20083 P005.1638;20374 P0\
    05.1657;20403 P005.1639;20147 P005.1671;20186 P005.1640;20427 P005.1658;20454 P005.1641;20493 \
    P005.1667;20541 P005.1642;20589 P005.1659;20647 P005.1643"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.DegreeTransfer.Extensions.x4Mask123At4
      witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (1199) 8388608, degreeTerms% "04011 1;04012 -1;16\
    709 -1;16760 -1;16926 -1;16996 -1;18094 -1;18175 -1;18480 -1;18580 -1;18234 -1;18267 -1;18654 \
    -1;18695 -1;19113 -1;19168 -1;19622 -1;19688 -1;18947 -1;19415 -1;19002 -1;19485 -1;20044 -1;2\
    0083 -1;20374 -1;20403 -1;20147 -1;20186 -1;20427 -1;20454 -1;20493 -1;20541 -1;20589 -1;2064\
    7 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00429 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (725115) 16777216, degreeTerms% "00429 1;0043\
    1 -1;01237 -1;01650 -1;02174 -1;02381 -1;02689 -1;02993 -1;03251 -1;03497 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00431 P001.0481;01237 P001.0580;01650 P001.0525;02174 P001.0532;02381 P001.0526;02689 P001.053\
    6;02993 P001.0570;03251 P001.0534;03497 P001.0530"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00429 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (789341) 67108864, degreeTerms% "00429 1;0044\
    0 -1;00978 -1;01650 -1;01645 -1;02381 -1;02482 -1;02993 -1;02981 -1;03497 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00440 P001.0481;00978 P001.0523;01645 P001.0524;01650 P001.0525;02381 P001.0526;02482 P001.057\
    7;02981 P001.0528;02993 P001.0570;03497 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00429 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (6305057) 67108864, degreeTerms% "00429 1;00434 -\
    1;01226 -1;02174 -1;01645 -1;02381 -1;02677 -1;03251 -1;02981 -1;03497 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00434 P001.0481;01226 P001.0531;01645 P001.0524;02174 P001.0532;02381 P001.0526;02677 P001.057\
    3;02981 P001.0528;03251 P001.0534;03497 P001.0530"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00429 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (503377) 8388608, degreeTerms% "00429 1;00430 -1;\
    01890 -1;02689 -1;02482 -1;02993 -1;02677 -1;03251 -1;02981 -1;03497 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00430 P001.0481;01890 P001.0537;02482 P001.0577;02677 P001.0573;02981 P001.0528;02689 P001.053\
    6;02993 P001.0570;03251 P001.0534;03497 P001.0530"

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
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01232 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-284055) 16777216, degreeTerms% "01232 1;01237 -\
    1;04022 -1;04307 -1;05296 -1;05940 -1;05601 -1;06535 -1;08417 -1;09001 -1;06154 -1;06576 -1;08\
    780 -1;09019 -1;09698 -1;10269 -1;10682 -1;10915 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01237 P002.0680;04022 P002.0652;04307 P002.0653;05296 P002.0654;05940 P002.0655;05601 P002.065\
    6;06535 P002.0657;08417 P002.0658;09001 P002.0659;06154 P002.0660;06576 P002.0661;08780 P002.0\
    662;09019 P002.0663;09698 P002.0686;10269 P002.0693;10682 P002.0666;10915 P002.0667"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01232 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-733249) 33554432, degreeTerms% "01232 1;01236 -\
    1;04041 -1;04307 -1;05351 -1;05940 -1;06124 -1;06535 -1;08746 -1;09001 -1;05635 -1;06576 -1;08\
    429 -1;09019 -1;09690 -1;10269 -1;10695 -1;10915 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01236 P002.0680;04041 P002.0681;04307 P002.0653;05351 P002.0669;05940 P002.0655;06124 P002.067\
    7;06535 P002.0657;08746 P002.0671;09001 P002.0659;05635 P002.0682;06576 P002.0661;08429 P002.0\
    673;09019 P002.0663;09690 P002.0679;10269 P002.0693;10695 P002.0675;10915 P002.0667"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01232 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-3693815) 67108864, degreeTerms% "01232 1;01235 \
    -1;04925 -1;05296 -1;05351 -1;05940 -1;08266 -1;08417 -1;08746 -1;09001 -1;08282 -1;08780 -1;0\
    8429 -1;09019 -1;10397 -1;10682 -1;10695 -1;10915 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01235 P002.0680;04925 P002.0690;05296 P002.0654;05351 P002.0669;05940 P002.0655;08266 P002.068\
    9;08417 P002.0658;08746 P002.0671;09001 P002.0659;08282 P002.0691;08780 P002.0662;08429 P002.0\
    673;09019 P002.0663;10397 P002.0674;10682 P002.0666;10695 P002.0675;10915 P002.0667"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01232 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-120367) 33554432, degreeTerms% "01232 1;01234 -\
    1;05128 -1;05601 -1;06124 -1;06535 -1;08266 -1;08417 -1;08746 -1;09001 -1;09558 -1;09698 -1;09\
    690 -1;10269 -1;10397 -1;10682 -1;10695 -1;10915 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01234 P002.0680;05128 P002.0676;05601 P002.0656;06124 P002.0677;06535 P002.0657;08266 P002.068\
    9;08417 P002.0658;08746 P002.0671;09001 P002.0659;09558 P002.0694;09698 P002.0686;09690 P002.0\
    679;10269 P002.0693;10397 P002.0674;10682 P002.0666;10695 P002.0675;10915 P002.0667"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01232 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-508257) 67108864, degreeTerms% "01232 1;01233 \
    -1;05168 -1;06154 -1;05635 -1;06576 -1;08282 -1;08780 -1;08429 -1;09019 -1;09558 -1;09698 -1;0\
    9690 -1;10269 -1;10397 -1;10682 -1;10695 -1;10915 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01233 P002.0680;05168 P002.0683;06154 P002.0660;05635 P002.0682;06576 P002.0661;08282 P002.069\
    1;08780 P002.0662;08429 P002.0673;09019 P002.0663;09558 P002.0694;09698 P002.0686;09690 P002.0\
    679;10269 P002.0693;10397 P002.0674;10682 P002.0666;10695 P002.0675;10915 P002.0667"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04017 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1099347) 33554432, degreeTerms% "04017 1;0\
    4022 -1;15983 -1;16056 -1;16315 -1;16496 -1;16362 -1;16597 -1;17709 -1;17836 -1;16761 -2;1\
    6997 -2;18176 -2;18581 -2;18266 -2;18694 -2;19169 -2;19689 -2;19420 -1;19490 -1;20084 -1;2\
    0404 -1;20185 -1;20453 -1;20542 -1;20648 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04022 P002.0652;15983 P005.1612;16056 P005.1613;16315 P005.1614;16496 P005.1615;16362 P005.161\
    6;16597 P005.1617;17709 P005.1618;17836 P005.1619;16761 P005.1620;16997 P005.1621;18176 P005.1\
    622;18581 P005.1623;18266 P005.1681;18694 P005.1682;19169 P005.1626;19689 P005.1627;16761 P005\
    .1628;16997 P005.1629;18176 P005.1630;18581 P005.1631;18266 P005.1683;18694 P005.1684;19169 P0\
    05.1634;19689 P005.1635;19420 P005.1636;19490 P005.1637;20084 P005.1638;20404 P005.1639;20185 \
    P005.1640;20453 P005.1641;20542 P005.1642;20648 P005.1643"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.DegreeTransfer.Extensions.x4Mask123At0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04017 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (158975) 67108864, degreeTerms% "04017 1;04021 -\
    1;16028 -1;16056 -1;16448 -1;16496 -1;16535 -1;16597 -1;17798 -1;17836 -1;16927 -2;16997 -2;18\
    481 -2;18581 -2;18653 -2;18694 -2;19623 -2;19689 -2;19006 -1;19490 -1;20375 -1;20404 -1;20426 \
    -1;20453 -1;20590 -1;20648 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04021 P002.0652;16028 P005.1644;16056 P005.1613;16448 P005.1645;16496 P005.1615;16535 P005.164\
    6;16597 P005.1617;17798 P005.1647;17836 P005.1619;16927 P005.1648;16997 P005.1621;18481 P005.1\
    649;18581 P005.1623;18653 P005.1650;18694 P005.1682;19623 P005.1651;19689 P005.1627;16927 P005\
    .1652;16997 P005.1629;18481 P005.1653;18581 P005.1631;18653 P005.1654;18694 P005.1684;19623 P0\
    05.1655;19689 P005.1635;19006 P005.1656;19490 P005.1637;20375 P005.1657;20404 P005.1639;20426 \
    P005.1658;20453 P005.1641;20590 P005.1659;20648 P005.1643"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.DegreeTransfer.Extensions.x4Mask123At1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04017 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (1402609) 67108864, degreeTerms% "04017 1;04020 \
    -1;16235 -1;16315 -1;16448 -1;16496 -1;17684 -1;17709 -1;17798 -1;17836 -1;18095 -2;18176 -2;1\
    8481 -2;18581 -2;19114 -2;19169 -2;19623 -2;19689 -2;20045 -1;20084 -1;20375 -1;20404 -1;2049\
    4 -1;20542 -1;20590 -1;20648 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04020 P002.0652;16235 P005.1685;16315 P005.1614;16448 P005.1645;16496 P005.1615;17684 P005.168\
    6;17709 P005.1618;17798 P005.1647;17836 P005.1619;18095 P005.1662;18176 P005.1622;18481 P005.1\
    649;18581 P005.1623;19114 P005.1663;19169 P005.1626;19623 P005.1651;19689 P005.1627;18095 P005\
    .1664;18176 P005.1630;18481 P005.1653;18581 P005.1631;19114 P005.1665;19169 P005.1634;19623 P0\
    05.1655;19689 P005.1635;20045 P005.1666;20084 P005.1638;20375 P005.1657;20404 P005.1639;20494 \
    P005.1667;20542 P005.1642;20590 P005.1659;20648 P005.1643"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.DegreeTransfer.Extensions.x4Mask123At2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04017 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (858815) 67108864, degreeTerms% "04017 1;04019 -\
    1;16290 -1;16362 -1;16535 -1;16597 -1;17684 -1;17709 -1;17798 -1;17836 -1;18233 -2;18266 -2;18\
    653 -2;18694 -2;19114 -2;19169 -2;19623 -2;19689 -2;20146 -1;20185 -1;20426 -1;20453 -1;20494 \
    -1;20542 -1;20590 -1;20648 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04019 P002.0652;16290 P005.1668;16362 P005.1616;16535 P005.1646;16597 P005.1617;17684 P005.168\
    6;17709 P005.1618;17798 P005.1647;17836 P005.1619;18233 P005.1669;18266 P005.1681;18653 P005.1\
    650;18694 P005.1682;19114 P005.1663;19169 P005.1626;19623 P005.1651;19689 P005.1627;18233 P005\
    .1670;18266 P005.1683;18653 P005.1654;18694 P005.1684;19114 P005.1665;19169 P005.1634;19623 P0\
    05.1655;19689 P005.1635;20146 P005.1671;20185 P005.1640;20426 P005.1658;20453 P005.1641;20494 \
    P005.1667;20542 P005.1642;20590 P005.1659;20648 P005.1643"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.DegreeTransfer.Extensions.x4Mask123At3 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04017 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (2815049) 67108864, degreeTerms% "04017 1;04\
    018 -1;16710 -1;16761 -1;16927 -1;16997 -1;18095 -1;18176 -1;18481 -1;18581 -1;18233 -1;18\
    266 -1;18653 -1;18694 -1;19114 -1;19169 -1;19623 -1;19689 -1;18951 -1;19420 -1;19006 -1;19\
    490 -1;20045 -1;20084 -1;20375 -1;20404 -1;20146 -1;20185 -1;20426 -1;20453 -1;20494 -1;20\
    542 -1;20590 -1;20648 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04018 P005.1672;16710 P005.1673;16761 P005.1620;16927 P005.1648;16997 P005.1621;18095 P005.166\
    2;18176 P005.1622;18481 P005.1649;18581 P005.1623;18233 P005.1669;18266 P005.1681;18653 P005.1\
    650;18694 P005.1682;19114 P005.1663;19169 P005.1626;19623 P005.1651;19689 P005.1627;18951 P005\
    .1674;19420 P005.1636;19006 P005.1656;19490 P005.1637;20045 P005.1666;20084 P005.1638;20375 P0\
    05.1657;20404 P005.1639;20146 P005.1671;20185 P005.1640;20426 P005.1658;20453 P005.1641;20494 \
    P005.1667;20542 P005.1642;20590 P005.1659;20648 P005.1643"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.DegreeTransfer.Extensions.x4Mask123At4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02336
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02352


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04017 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (2815049) 67108864, degreeTerms% "04017 1;04018 -\
    1;16710 -1;16761 -1;16927 -1;16997 -1;18095 -1;18176 -1;18481 -1;18581 -1;18233 -1;18266 -1;18\
    653 -1;18694 -1;19114 -1;19169 -1;19623 -1;19689 -1;18951 -1;19420 -1;19006 -1;19490 -1;20045 \
    -1;20084 -1;20375 -1;20404 -1;20146 -1;20185 -1;20426 -1;20453 -1;20494 -1;20542 -1;20590 -1;2\
    0648 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04018 P005.1672;16710 P005.1673;16761 P005.1620;16927 P005.1648;16997 P005.1621;18095 P005.166\
    2;18176 P005.1622;18481 P005.1649;18581 P005.1623;18233 P005.1669;18266 P005.1681;18653 P005.1\
    650;18694 P005.1682;19114 P005.1663;19169 P005.1626;19623 P005.1651;19689 P005.1627;18951 P005\
    .1674;19420 P005.1636;19006 P005.1656;19490 P005.1637;20045 P005.1666;20084 P005.1638;20375 P0\
    05.1657;20404 P005.1639;20146 P005.1671;20185 P005.1640;20426 P005.1658;20453 P005.1641;20494 \
    P005.1667;20542 P005.1642;20590 P005.1659;20648 P005.1643"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.DegreeTransfer.Extensions.x4Mask123At4
      witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00414 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-209603) 67108864, degreeTerms% "00414 1;00420 -\
    1;00955 -1;01634 -1;01633 -1;02370 -1;02433 -1;02943 -1;02940 -1;03477 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00420 P001.0481;00955 P001.0523;01633 P002.0684;01634 P001.0525;02370 P002.0685;02433 P001.057\
    7;02940 P001.0528;02943 P001.0570;03477 P001.0530"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00414 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (57507) 67108864, degreeTerms% "00414 1;00416 -1;\
    01257 -1;01634 -1;02163 -1;02370 -1;02639 -1;02943 -1;03231 -1;03477 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00416 P001.0481;01257 P001.0535;01634 P001.0525;02163 P001.0532;02370 P002.0685;02639 P001.053\
    6;02943 P001.0570;03231 P001.0534;03477 P001.0530"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00414 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (14473) 33554432, degreeTerms% "00414 1;00417 -1;\
    01256 -1;01633 -1;02163 -1;02370 -1;02636 -1;02940 -1;03231 -1;03477 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00417 P001.0481;01256 P001.0572;01633 P002.0684;02163 P001.0532;02370 P002.0685;02636 P001.057\
    3;02940 P001.0528;03231 P001.0534;03477 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00414 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-517595) 33554432, degreeTerms% "00414 1;00415 -\
    1;01841 -1;02433 -1;02639 -1;02943 -1;02636 -1;02940 -1;03231 -1;03477 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00415 P001.0481;01841 P001.0537;02433 P001.0577;02636 P001.0573;02940 P001.0528;02639 P001.053\
    6;02943 P001.0570;03231 P001.0534;03477 P001.0530"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01253 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-126815) 8388608, degreeTerms% "01253 1;0125\
    8 -1;04029 -1;04313 -1;05345 -1;05953 -1;05622 -1;06556 -1;08423 -1;09007 -1;06167 -1;0661\
    8 -1;08871 -1;09080 -1;09672 -1;10253 -1;10689 -1;10922 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01258 P002.0680;04029 P002.0652;04313 P002.0653;05345 P002.0654;05953 P002.0655;05622 P002.065\
    6;06556 P002.0657;08423 P002.0658;09007 P002.0659;06167 P002.0660;06618 P002.0661;08871 P002.0\
    662;09080 P002.0663;09672 P002.0664;10253 P002.0665;10689 P002.0666;10922 P002.0667"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01253 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (1550407) 67108864, degreeTerms% "01253 1;01257 -\
    1;04066 -1;04313 -1;05393 -1;05953 -1;06142 -1;06556 -1;08767 -1;09007 -1;05649 -1;06618 -1;08\
    470 -1;09080 -1;09711 -1;10253 -1;10723 -1;10922 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01257 P002.0680;04066 P002.0681;04313 P002.0653;05393 P002.0669;05953 P002.0655;06142 P002.067\
    7;06556 P002.0657;08767 P002.0671;09007 P002.0659;05649 P002.0682;06618 P002.0661;08470 P002.0\
    673;09080 P002.0663;09711 P002.0679;10253 P002.0665;10723 P002.0675;10922 P002.0667"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01253 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-685763) 33554432, degreeTerms% "01253 1;01256 -\
    1;04930 -1;05345 -1;05393 -1;05953 -1;08278 -1;08423 -1;08767 -1;09007 -1;08318 -1;08871 -1;08\
    470 -1;09080 -1;10404 -1;10689 -1;10723 -1;10922 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01256 P002.0680;04930 P002.0668;05345 P002.0654;05393 P002.0669;05953 P002.0655;08278 P002.067\
    0;08423 P002.0658;08767 P002.0671;09007 P002.0659;08318 P002.0672;08871 P002.0662;08470 P002.0\
    673;09080 P002.0663;10404 P002.0674;10689 P002.0666;10723 P002.0675;10922 P002.0667"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01253 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (261701) 8388608, degreeTerms% "01253 1;01255 -1;\
    05149 -1;05622 -1;06142 -1;06556 -1;08278 -1;08423 -1;08767 -1;09007 -1;09540 -1;09672 -1;0971\
    1 -1;10253 -1;10404 -1;10689 -1;10723 -1;10922 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01255 P002.0680;05149 P002.0676;05622 P002.0656;06142 P002.0677;06556 P002.0657;08278 P002.067\
    0;08423 P002.0658;08767 P002.0671;09007 P002.0659;09540 P002.0678;09672 P002.0664;09711 P002.0\
    679;10253 P002.0665;10404 P002.0674;10689 P002.0666;10723 P002.0675;10922 P002.0667"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01253 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (276255) 16777216, degreeTerms% "01253 1;0125\
    4 -1;05175 -1;06167 -1;05649 -1;06618 -1;08318 -1;08871 -1;08470 -1;09080 -1;09540 -1;0967\
    2 -1;09711 -1;10253 -1;10404 -1;10689 -1;10723 -1;10922 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01254 P002.0680;05175 P002.0683;06167 P002.0660;05649 P002.0682;06618 P002.0661;08318 P002.067\
    2;08871 P002.0662;08470 P002.0673;09080 P002.0663;09540 P002.0678;09672 P002.0664;09711 P002.0\
    679;10253 P002.0665;10404 P002.0674;10689 P002.0666;10723 P002.0675;10922 P002.0667"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00947 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-936341) 67108864, degreeTerms% "00947 1;00955 \
    -1;03857 -1;04184 -1;04183 -1;04672 -1;04855 -1;05745 -1;05742 -1;06913 -1;04888 -1;05783 -1;0\
    5782 -1;06944 -1;07359 -1;07985 -1;07984 -1;08200 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00955 P001.0523;03857 P001.0538;04183 P005.1679;04184 P001.0540;04672 P005.1680;04855 P001.057\
    8;05742 P001.0543;05745 P001.0574;06913 P001.0545;04888 P001.0546;05782 P001.0547;05783 P001.0\
    548;06944 P001.0549;07359 P001.0550;07984 P001.0551;07985 P001.0552;08200 P001.0553"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00947 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-512899) 33554432, degreeTerms% "00947 1;00950 \
    -1;04028 -1;04184 -1;04600 -1;04672 -1;05544 -1;05745 -1;06713 -1;06913 -1;05621 -1;05783 -1;0\
    6744 -1;06944 -1;07785 -1;07985 -1;08110 -1;08200 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00950 P001.0523;04028 P001.0562;04184 P001.0540;04600 P001.0555;04672 P005.1680;05544 P001.056\
    3;05745 P001.0574;06713 P001.0557;06913 P001.0545;05621 P001.0564;05783 P001.0548;06744 P001.0\
    559;06944 P001.0549;07785 P001.0565;07985 P001.0552;08110 P001.0561;08200 P001.0553"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00947 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (908263) 67108864, degreeTerms% "00947 1;00951 -\
    1;04027 -1;04183 -1;04600 -1;04672 -1;05541 -1;05742 -1;06713 -1;06913 -1;05618 -1;05782 -1;06\
    744 -1;06944 -1;07784 -1;07984 -1;08110 -1;08200 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00951 P001.0523;04027 P001.0554;04183 P005.1679;04600 P001.0555;04672 P005.1680;05541 P001.055\
    6;05742 P001.0543;06713 P001.0557;06913 P001.0545;05618 P001.0558;05782 P001.0547;06744 P001.0\
    559;06944 P001.0549;07784 P001.0560;07984 P001.0551;08110 P001.0561;08200 P001.0553"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00947 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (263781) 16777216, degreeTerms% "00947 1;00949 -\
    1;04754 -1;04855 -1;05544 -1;05745 -1;05541 -1;05742 -1;06713 -1;06913 -1;07249 -1;07359 -1;07\
    785 -1;07985 -1;07784 -1;07984 -1;08110 -1;08200 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00949 P001.0523;04754 P001.0567;04855 P001.0578;05541 P001.0556;05742 P001.0543;05544 P001.056\
    3;05745 P001.0574;06713 P001.0557;06913 P001.0545;07249 P001.0568;07359 P001.0550;07784 P001.0\
    560;07984 P001.0551;07785 P001.0565;07985 P001.0552;08110 P001.0561;08200 P001.0553"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00947 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (139893) 8388608, degreeTerms% "00947 1;0094\
    8 -1;04819 -1;04888 -1;05621 -1;05783 -1;05618 -1;05782 -1;06744 -1;06944 -1;07249 -1;0735\
    9 -1;07785 -1;07985 -1;07784 -1;07984 -1;08110 -1;08200 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00948 P001.0523;04819 P001.0579;04888 P001.0546;05618 P001.0558;05782 P001.0547;05621 P001.056\
    4;05783 P001.0548;06744 P001.0559;06944 P001.0549;07249 P001.0568;07359 P001.0550;07784 P001.0\
    560;07984 P001.0551;07785 P001.0565;07985 P001.0552;08110 P001.0561;08200 P001.0553"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04023 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-2231639) 67108864, degreeTerms% "04023 1;0\
    4029 -1;15984 -1;16057 -1;16322 -1;16498 -1;16365 -1;16600 -1;17710 -1;17837 -1;16751 -1;1\
    6986 -1;18179 -1;18584 -1;18261 -1;18688 -1;19170 -1;19690 -1;16763 -1;16999 -1;18185 -1;1\
    8591 -1;18268 -1;18696 -1;19177 -1;19698 -1;19426 -1;19496 -1;20085 -1;20405 -1;20187 -1;2\
    0455 -1;20543 -1;20649 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04029 P002.0652;15984 P005.1612;16057 P005.1613;16322 P005.1614;16498 P005.1615;16365 P005.161\
    6;16600 P005.1617;17710 P005.1618;17837 P005.1619;16751 P005.1620;16986 P005.1621;18179 P005.1\
    622;18584 P005.1623;18261 P005.1624;18688 P005.1625;19170 P005.1626;19690 P005.1627;16763 P005\
    .1628;16999 P005.1629;18185 P005.1630;18591 P005.1631;18268 P005.1632;18696 P005.1633;19177 P0\
    05.1634;19698 P005.1635;19426 P005.1636;19496 P005.1637;20085 P005.1638;20405 P005.1639;20187 \
    P005.1640;20455 P005.1641;20543 P005.1642;20649 P005.1643"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.DegreeTransfer.Extensions.x4Mask123At0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02352
end
end

/- ENReplay.Batches.Degree.B0037 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows02368


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04023 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-779499) 67108864, degreeTerms% "04023 1;04028 -\
    1;16029 -1;16057 -1;16450 -1;16498 -1;16538 -1;16600 -1;17801 -1;17837 -1;16917 -1;16986 -1;18\
    484 -1;18584 -1;18642 -1;18688 -1;19624 -1;19690 -1;16929 -1;16999 -1;18491 -1;18591 -1;18657 \
    -1;18696 -1;19632 -1;19698 -1;19008 -1;19496 -1;20376 -1;20405 -1;20428 -1;20455 -1;20591 -1;2\
    0649 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04028 P002.0652;16029 P005.1644;16057 P005.1613;16450 P005.1645;16498 P005.1615;16538 P005.164\
    6;16600 P005.1617;17801 P005.1647;17837 P005.1619;16917 P005.1648;16986 P005.1621;18484 P005.1\
    649;18584 P005.1623;18642 P005.1650;18688 P005.1625;19624 P005.1651;19690 P005.1627;16929 P005\
    .1652;16999 P005.1629;18491 P005.1653;18591 P005.1631;18657 P005.1654;18696 P005.1633;19632 P0\
    05.1655;19698 P005.1635;19008 P005.1656;19496 P005.1637;20376 P005.1657;20405 P005.1639;20428 \
    P005.1658;20455 P005.1641;20591 P005.1659;20649 P005.1643"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.DegreeTransfer.Extensions.x4Mask123At1
      witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04023 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-222877) 67108864, degreeTerms% "04023 1;04027 -\
    1;16236 -1;16322 -1;16450 -1;16498 -1;17686 -1;17710 -1;17801 -1;17837 -1;18098 -1;18179 -1;18\
    484 -1;18584 -1;19115 -1;19170 -1;19624 -1;19690 -1;18104 -1;18185 -1;18491 -1;18591 -1;19122 \
    -1;19177 -1;19632 -1;19698 -1;20046 -1;20085 -1;20376 -1;20405 -1;20495 -1;20543 -1;20591 -1;2\
    0649 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04027 P002.0652;16236 P005.1660;16322 P005.1614;16450 P005.1645;16498 P005.1615;17686 P005.166\
    1;17710 P005.1618;17801 P005.1647;17837 P005.1619;18098 P005.1662;18179 P005.1622;18484 P005.1\
    649;18584 P005.1623;19115 P005.1663;19170 P005.1626;19624 P005.1651;19690 P005.1627;18104 P005\
    .1664;18185 P005.1630;18491 P005.1653;18591 P005.1631;19122 P005.1665;19177 P005.1634;19632 P0\
    05.1655;19698 P005.1635;20046 P005.1666;20085 P005.1638;20376 P005.1657;20405 P005.1639;20495 \
    P005.1667;20543 P005.1642;20591 P005.1659;20649 P005.1643"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.DegreeTransfer.Extensions.x4Mask123At2
      witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04023 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (842727) 67108864, degreeTerms% "04023 1;0402\
    6 -1;16293 -1;16365 -1;16538 -1;16600 -1;17686 -1;17710 -1;17801 -1;17837 -1;18224 -1;1826\
    1 -1;18642 -1;18688 -1;19115 -1;19170 -1;19624 -1;19690 -1;18237 -1;18268 -1;18657 -1;1869\
    6 -1;19122 -1;19177 -1;19632 -1;19698 -1;20148 -1;20187 -1;20428 -1;20455 -1;20495 -1;2054\
    3 -1;20591 -1;20649 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04026 P002.0652;16293 P005.1668;16365 P005.1616;16538 P005.1646;16600 P005.1617;17686 P005.166\
    1;17710 P005.1618;17801 P005.1647;17837 P005.1619;18224 P005.1669;18261 P005.1624;18642 P005.1\
    650;18688 P005.1625;19115 P005.1663;19170 P005.1626;19624 P005.1651;19690 P005.1627;18237 P005\
    .1670;18268 P005.1632;18657 P005.1654;18696 P005.1633;19122 P005.1665;19177 P005.1634;19632 P0\
    05.1655;19698 P005.1635;20148 P005.1671;20187 P005.1640;20428 P005.1658;20455 P005.1641;20495 \
    P005.1667;20543 P005.1642;20591 P005.1659;20649 P005.1643"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.DegreeTransfer.Extensions.x4Mask123At3
      witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04023 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-18051) 8388608, degreeTerms% "04023 1;0402\
    5 -1;16701 -1;16751 -1;16917 -1;16986 -1;18098 -1;18179 -1;18484 -1;18584 -1;18224 -1;1826\
    1 -1;18642 -1;18688 -1;19115 -1;19170 -1;19624 -1;19690 -1;18953 -1;19426 -1;19008 -1;1949\
    6 -1;20046 -1;20085 -1;20376 -1;20405 -1;20148 -1;20187 -1;20428 -1;20455 -1;20495 -1;2054\
    3 -1;20591 -1;20649 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04025 P002.0652;16701 P005.1673;16751 P005.1620;16917 P005.1648;16986 P005.1621;18098 P005.166\
    2;18179 P005.1622;18484 P005.1649;18584 P005.1623;18224 P005.1669;18261 P005.1624;18642 P005.1\
    650;18688 P005.1625;19115 P005.1663;19170 P005.1626;19624 P005.1651;19690 P005.1627;18953 P005\
    .1674;19426 P005.1636;19008 P005.1656;19496 P005.1637;20046 P005.1666;20085 P005.1638;20376 P0\
    05.1657;20405 P005.1639;20148 P005.1671;20187 P005.1640;20428 P005.1658;20455 P005.1641;20495 \
    P005.1667;20543 P005.1642;20591 P005.1659;20649 P005.1643"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.DegreeTransfer.Extensions.x4Mask123At4
      witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04023 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (114373) 8388608, degreeTerms% "04023 1;0402\
    4 -1;16712 -1;16763 -1;16929 -1;16999 -1;18104 -1;18185 -1;18491 -1;18591 -1;18237 -1;1826\
    8 -1;18657 -1;18696 -1;19122 -1;19177 -1;19632 -1;19698 -1;18953 -1;19426 -1;19008 -1;1949\
    6 -1;20046 -1;20085 -1;20376 -1;20405 -1;20148 -1;20187 -1;20428 -1;20455 -1;20495 -1;2054\
    3 -1;20591 -1;20649 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04024 P002.0652;16712 P005.1675;16763 P005.1628;16929 P005.1652;16999 P005.1629;18104 P005.166\
    4;18185 P005.1630;18491 P005.1653;18591 P005.1631;18237 P005.1670;18268 P005.1632;18657 P005.1\
    654;18696 P005.1633;19122 P005.1665;19177 P005.1634;19632 P005.1655;19698 P005.1635;18953 P005\
    .1674;19426 P005.1636;19008 P005.1656;19496 P005.1637;20046 P005.1666;20085 P005.1638;20376 P0\
    05.1657;20405 P005.1639;20148 P005.1671;20187 P005.1640;20428 P005.1658;20455 P005.1641;20495 \
    P005.1667;20543 P005.1642;20591 P005.1659;20649 P005.1643"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.DegreeTransfer.Extensions.x4Mask123At5
      witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00961 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-2353865) 67108864, degreeTerms% "00961 1;00967 \
    -1;03862 -1;04189 -1;04188 -1;04676 -1;04871 -2;05757 -2;05754 -2;06919 -2;07364 -1;07991 -1;0\
    7990 -1;08205 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00967 P001.0523;03862 P001.0538;04188 P005.1679;04189 P001.0540;04676 P005.1680;04871 P001.057\
    8;05754 P001.0543;05757 P001.0574;06919 P001.0545;04871 P001.0601;05754 P001.0547;05757 P001.0\
    575;06919 P001.0549;07364 P001.0550;07990 P001.0551;07991 P001.0552;08205 P001.0553"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00961 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-655751) 16777216, degreeTerms% "00961 1;00963 -\
    1;04034 -1;04189 -1;04605 -1;04676 -1;05558 -2;05757 -2;06719 -2;06919 -2;07791 -1;07991 -1;08\
    115 -1;08205 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00963 P001.0523;04034 P001.0562;04189 P001.0540;04605 P001.0555;04676 P005.1680;05558 P001.056\
    3;05757 P001.0574;06719 P001.0557;06919 P001.0545;05558 P001.0564;05757 P001.0575;06719 P001.0\
    559;06919 P001.0549;07791 P001.0565;07991 P001.0552;08115 P001.0561;08205 P001.0553"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00961 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-122047) 8388608, degreeTerms% "00961 1;0096\
    4 -1;04033 -1;04188 -1;04605 -1;04676 -1;05555 -2;05754 -2;06719 -2;06919 -2;07790 -1;0799\
    0 -1;08115 -1;08205 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00964 P001.0523;04033 P001.0554;04188 P005.1679;04605 P001.0555;04676 P005.1680;05555 P001.055\
    6;05754 P001.0543;06719 P001.0557;06919 P001.0545;05555 P001.0558;05754 P001.0547;06719 P001.0\
    559;06919 P001.0549;07790 P001.0560;07990 P001.0551;08115 P001.0561;08205 P001.0553"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00961 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (606729) 67108864, degreeTerms% "00961 1;0096\
    2 -1;04767 -1;04871 -1;05558 -1;05757 -1;05555 -1;05754 -1;06719 -1;06919 -1;07254 -1;0736\
    4 -1;07791 -1;07991 -1;07790 -1;07990 -1;08115 -1;08205 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00962 P001.0566;04767 P001.0567;04871 P001.0578;05555 P001.0556;05754 P001.0543;05558 P001.056\
    3;05757 P001.0574;06719 P001.0557;06919 P001.0545;07254 P001.0568;07364 P001.0550;07790 P001.0\
    560;07990 P001.0551;07791 P001.0565;07991 P001.0552;08115 P001.0561;08205 P001.0553"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (606729) 67108864, degreeTerms% "00961 1;0096\
    2 -1;04767 -1;04871 -1;05558 -1;05757 -1;05555 -1;05754 -1;06719 -1;06919 -1;07254 -1;0736\
    4 -1;07791 -1;07991 -1;07790 -1;07990 -1;08115 -1;08205 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04030 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (2973853) 67108864, degreeTerms% "04030 1;04035 \
    -1;15985 -1;16058 -1;16323 -1;16499 -1;16366 -1;16601 -1;17711 -1;17838 -1;16754 -2;16988 -2;1\
    8180 -2;18585 -2;18263 -2;18690 -2;19171 -2;19691 -2;19427 -1;19497 -1;20086 -1;20406 -1;2018\
    8 -1;20456 -1;20544 -1;20650 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04035 P002.0652;15985 P005.1612;16058 P005.1613;16323 P005.1614;16499 P005.1615;16366 P005.161\
    6;16601 P005.1617;17711 P005.1618;17838 P005.1619;16754 P005.1620;16988 P005.1621;18180 P005.1\
    622;18585 P005.1623;18263 P005.1624;18690 P005.1625;19171 P005.1626;19691 P005.1627;16754 P005\
    .1628;16988 P005.1629;18180 P005.1630;18585 P005.1631;18263 P005.1632;18690 P005.1633;19171 P0\
    05.1634;19691 P005.1635;19427 P005.1636;19497 P005.1637;20086 P005.1638;20406 P005.1639;20188 \
    P005.1640;20456 P005.1641;20544 P005.1642;20650 P005.1643"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.DegreeTransfer.Extensions.x4Mask123At0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04030 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2712549) 33554432, degreeTerms% "04030 1;0\
    4034 -1;16030 -1;16058 -1;16451 -1;16499 -1;16539 -1;16601 -1;17802 -1;17838 -1;16919 -2;1\
    6988 -2;18485 -2;18585 -2;18644 -2;18690 -2;19625 -2;19691 -2;19009 -1;19497 -1;20377 -1;2\
    0406 -1;20429 -1;20456 -1;20592 -1;20650 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04034 P002.0652;16030 P005.1644;16058 P005.1613;16451 P005.1645;16499 P005.1615;16539 P005.164\
    6;16601 P005.1617;17802 P005.1647;17838 P005.1619;16919 P005.1648;16988 P005.1621;18485 P005.1\
    649;18585 P005.1623;18644 P005.1650;18690 P005.1625;19625 P005.1651;19691 P005.1627;16919 P005\
    .1652;16988 P005.1629;18485 P005.1653;18585 P005.1631;18644 P005.1654;18690 P005.1633;19625 P0\
    05.1655;19691 P005.1635;19009 P005.1656;19497 P005.1637;20377 P005.1657;20406 P005.1639;20429 \
    P005.1658;20456 P005.1641;20592 P005.1659;20650 P005.1643"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.DegreeTransfer.Extensions.x4Mask123At1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04030 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1051029) 67108864, degreeTerms% "04030 1;0\
    4033 -1;16237 -1;16323 -1;16451 -1;16499 -1;17687 -1;17711 -1;17802 -1;17838 -1;18099 -2;1\
    8180 -2;18485 -2;18585 -2;19116 -2;19171 -2;19625 -2;19691 -2;20047 -1;20086 -1;20377 -1;2\
    0406 -1;20496 -1;20544 -1;20592 -1;20650 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04033 P002.0652;16237 P005.1660;16323 P005.1614;16451 P005.1645;16499 P005.1615;17687 P005.166\
    1;17711 P005.1618;17802 P005.1647;17838 P005.1619;18099 P005.1662;18180 P005.1622;18485 P005.1\
    649;18585 P005.1623;19116 P005.1663;19171 P005.1626;19625 P005.1651;19691 P005.1627;18099 P005\
    .1664;18180 P005.1630;18485 P005.1653;18585 P005.1631;19116 P005.1665;19171 P005.1634;19625 P0\
    05.1655;19691 P005.1635;20047 P005.1666;20086 P005.1638;20377 P005.1657;20406 P005.1639;20496 \
    P005.1667;20544 P005.1642;20592 P005.1659;20650 P005.1643"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.DegreeTransfer.Extensions.x4Mask123At2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04030 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-254373) 33554432, degreeTerms% "04030 1;04032 \
    -1;16294 -1;16366 -1;16539 -1;16601 -1;17687 -1;17711 -1;17802 -1;17838 -1;18226 -2;18263 -2;1\
    8644 -2;18690 -2;19116 -2;19171 -2;19625 -2;19691 -2;20149 -1;20188 -1;20429 -1;20456 -1;2049\
    6 -1;20544 -1;20592 -1;20650 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04032 P002.0652;16294 P005.1668;16366 P005.1616;16539 P005.1646;16601 P005.1617;17687 P005.166\
    1;17711 P005.1618;17802 P005.1647;17838 P005.1619;18226 P005.1669;18263 P005.1624;18644 P005.1\
    650;18690 P005.1625;19116 P005.1663;19171 P005.1626;19625 P005.1651;19691 P005.1627;18226 P005\
    .1670;18263 P005.1632;18644 P005.1654;18690 P005.1633;19116 P005.1665;19171 P005.1634;19625 P0\
    05.1655;19691 P005.1635;20149 P005.1671;20188 P005.1640;20429 P005.1658;20456 P005.1641;20496 \
    P005.1667;20544 P005.1642;20592 P005.1659;20650 P005.1643"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.DegreeTransfer.Extensions.x4Mask123At3 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04030 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-521105) 67108864, degreeTerms% "04030 1;04\
    031 -1;16703 -1;16754 -1;16919 -1;16988 -1;18099 -1;18180 -1;18485 -1;18585 -1;18226 -1;18\
    263 -1;18644 -1;18690 -1;19116 -1;19171 -1;19625 -1;19691 -1;18954 -1;19427 -1;19009 -1;19\
    497 -1;20047 -1;20086 -1;20377 -1;20406 -1;20149 -1;20188 -1;20429 -1;20456 -1;20496 -1;20\
    544 -1;20592 -1;20650 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04031 P005.1672;16703 P005.1673;16754 P005.1620;16919 P005.1648;16988 P005.1621;18099 P005.166\
    2;18180 P005.1622;18485 P005.1649;18585 P005.1623;18226 P005.1669;18263 P005.1624;18644 P005.1\
    650;18690 P005.1625;19116 P005.1663;19171 P005.1626;19625 P005.1651;19691 P005.1627;18954 P005\
    .1674;19427 P005.1636;19009 P005.1656;19497 P005.1637;20047 P005.1666;20086 P005.1638;20377 P0\
    05.1657;20406 P005.1639;20149 P005.1671;20188 P005.1640;20429 P005.1658;20456 P005.1641;20496 \
    P005.1667;20544 P005.1642;20592 P005.1659;20650 P005.1643"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.DegreeTransfer.Extensions.x4Mask123At4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-521105) 67108864, degreeTerms% "04030 1;04\
    031 -1;16703 -1;16754 -1;16919 -1;16988 -1;18099 -1;18180 -1;18485 -1;18585 -1;18226 -1;18\
    263 -1;18644 -1;18690 -1;19116 -1;19171 -1;19625 -1;19691 -1;18954 -1;19427 -1;19009 -1;19\
    497 -1;20047 -1;20086 -1;20377 -1;20406 -1;20149 -1;20188 -1;20429 -1;20456 -1;20496 -1;20\
    544 -1;20592 -1;20650 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows02368
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02384


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00438 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-753333) 67108864, degreeTerms% "00438 1;00444 -\
    1;00983 -1;01655 -1;01654 -1;02386 -1;02490 -1;02998 -1;02995 -1;03505 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00444 P001.0481;00983 P001.0523;01654 P001.0524;01655 P001.0525;02386 P001.0526;02490 P001.057\
    7;02995 P001.0528;02998 P001.0570;03505 P001.0530"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00438 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-827783) 33554432, degreeTerms% "00438 1;00440 -\
    1;01236 -1;01655 -1;02179 -1;02386 -1;02694 -1;02998 -1;03259 -1;03505 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00440 P001.0481;01236 P001.0580;01655 P001.0525;02179 P001.0532;02386 P001.0526;02694 P001.053\
    6;02998 P001.0570;03259 P001.0534;03505 P001.0530"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00438 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-674395) 67108864, degreeTerms% "00438 1;00441 -\
    1;01230 -1;01654 -1;02179 -1;02386 -1;02691 -1;02995 -1;03259 -1;03505 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00441 P001.0481;01230 P001.0531;01654 P001.0524;02179 P001.0532;02386 P001.0526;02691 P001.057\
    3;02995 P001.0528;03259 P001.0534;03505 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00438 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-476497) 67108864, degreeTerms% "00438 1;00439 -\
    1;01894 -1;02490 -1;02694 -1;02998 -1;02691 -1;02995 -1;03259 -1;03505 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00439 P001.0481;01894 P001.0537;02490 P001.0577;02691 P001.0573;02995 P001.0528;02694 P001.053\
    6;02998 P001.0570;03259 P001.0534;03505 P001.0530"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01227 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-719233) 67108864, degreeTerms% "01227 1;01231 -\
    1;04042 -1;04306 -1;05352 -1;05939 -1;05636 -1;06577 -1;08430 -1;09020 -1;06123 -1;06534 -1;08\
    745 -1;09000 -1;09691 -1;10270 -1;10696 -1;10914 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01231 P002.0680;04042 P002.0681;04306 P002.0653;05352 P002.0669;05939 P002.0655;06123 P002.067\
    7;06534 P002.0657;08745 P002.0671;09000 P002.0659;05636 P002.0682;06577 P002.0661;08430 P002.0\
    673;09020 P002.0663;09691 P002.0679;10270 P002.0693;10696 P002.0675;10914 P002.0667"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01227 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (2203145) 67108864, degreeTerms% "01227 1;01236 -\
    1;04021 -1;04306 -1;05295 -1;05939 -1;06155 -1;06577 -1;08781 -1;09020 -1;05600 -1;06534 -1;08\
    416 -1;09000 -1;09696 -1;10270 -1;10681 -1;10914 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01236 P002.0680;04021 P002.0652;04306 P002.0653;05295 P002.0654;05939 P002.0655;05600 P002.065\
    6;06534 P002.0657;08416 P002.0658;09000 P002.0659;06155 P002.0660;06577 P002.0661;08781 P002.0\
    662;09020 P002.0663;09696 P002.0686;10270 P002.0693;10681 P002.0666;10914 P002.0667"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01227 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1482077) 33554432, degreeTerms% "01227 1;01230 \
    -1;04924 -1;05352 -1;05295 -1;05939 -1;08283 -1;08430 -1;08781 -1;09020 -1;08263 -1;08745 -1;0\
    8416 -1;09000 -1;10396 -1;10696 -1;10681 -1;10914 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01230 P002.0680;04924 P002.0688;05295 P002.0654;05352 P002.0669;05939 P002.0655;08263 P002.068\
    9;08416 P002.0658;08745 P002.0671;09000 P002.0659;08283 P002.0672;08781 P002.0662;08430 P002.0\
    673;09020 P002.0663;10396 P002.0674;10681 P002.0666;10696 P002.0675;10914 P002.0667"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01227 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-4535483) 67108864, degreeTerms% "01227 1;01228 \
    -1;05170 -1;05636 -1;06155 -1;06577 -1;08283 -1;08430 -1;08781 -1;09020 -1;09559 -1;09691 -1;0\
    9696 -1;10270 -1;10396 -1;10696 -1;10681 -1;10914 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01228 P002.0680;05170 P002.0683;06155 P002.0660;05636 P002.0682;06577 P002.0661;08283 P002.067\
    2;08781 P002.0662;08430 P002.0673;09020 P002.0663;09559 P002.0694;09696 P002.0686;09691 P002.0\
    679;10270 P002.0693;10396 P002.0674;10681 P002.0666;10696 P002.0675;10914 P002.0667"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01227 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-567459) 16777216, degreeTerms% "01227 1;01229 -\
    1;05126 -1;06123 -1;05600 -1;06534 -1;08263 -1;08745 -1;08416 -1;09000 -1;09559 -1;09691 -1;09\
    696 -1;10270 -1;10396 -1;10696 -1;10681 -1;10914 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01229 P002.0680;05126 P002.0676;05600 P002.0656;06123 P002.0677;06534 P002.0657;08263 P002.068\
    9;08416 P002.0658;08745 P002.0671;09000 P002.0659;09559 P002.0694;09696 P002.0686;09691 P002.0\
    679;10270 P002.0693;10396 P002.0674;10681 P002.0666;10696 P002.0675;10914 P002.0667"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00975 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1155493) 67108864, degreeTerms% "00975 1;00983 \
    -1;03867 -1;04196 -1;04195 -1;04682 -1;04883 -1;05771 -1;05768 -1;06938 -1;04892 -1;05795 -1;0\
    5792 -1;06963 -1;07382 -1;08019 -1;08018 -1;08220 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00983 P001.0523;03867 P001.0538;04195 P001.0539;04196 P001.0540;04682 P001.0541;04883 P001.057\
    8;05768 P001.0543;05771 P001.0574;06938 P001.0545;04892 P001.0546;05792 P001.0547;05795 P001.0\
    575;06963 P001.0549;07382 P001.0550;08018 P001.0551;08019 P001.0552;08220 P001.0553"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00975 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-60591) 8388608, degreeTerms% "00975 1;0097\
    8 -1;04041 -1;04196 -1;04611 -1;04682 -1;05572 -1;05771 -1;06738 -1;06938 -1;05635 -1;0579\
    5 -1;06763 -1;06963 -1;07819 -1;08019 -1;08130 -1;08220 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00978 P001.0523;04041 P001.0562;04196 P001.0540;04611 P001.0555;04682 P001.0541;05572 P001.056\
    3;05771 P001.0574;06738 P001.0557;06938 P001.0545;05635 P001.0564;05795 P001.0575;06763 P001.0\
    559;06963 P001.0549;07819 P001.0565;08019 P001.0552;08130 P001.0561;08220 P001.0553"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00975 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-44579) 67108864, degreeTerms% "00975 1;00979 -\
    1;04040 -1;04195 -1;04611 -1;04682 -1;05569 -1;05768 -1;06738 -1;06938 -1;05632 -1;05792 -1;06\
    763 -1;06963 -1;07818 -1;08018 -1;08130 -1;08220 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00979 P001.0523;04040 P001.0554;04195 P001.0539;04611 P001.0555;04682 P001.0541;05569 P001.055\
    6;05768 P001.0543;06738 P001.0557;06938 P001.0545;05632 P001.0558;05792 P001.0547;06763 P001.0\
    559;06963 P001.0549;07818 P001.0560;08018 P001.0551;08130 P001.0561;08220 P001.0553"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00975 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-74015) 33554432, degreeTerms% "00975 1;00977 -\
    1;04779 -1;04883 -1;05572 -1;05771 -1;05569 -1;05768 -1;06738 -1;06938 -1;07272 -1;07382 -1;07\
    819 -1;08019 -1;07818 -1;08018 -1;08130 -1;08220 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00977 P001.0523;04779 P001.0567;04883 P001.0578;05569 P001.0556;05768 P001.0543;05572 P001.056\
    3;05771 P001.0574;06738 P001.0557;06938 P001.0545;07272 P001.0568;07382 P001.0550;07818 P001.0\
    560;08018 P001.0551;07819 P001.0565;08019 P001.0552;08130 P001.0561;08220 P001.0553"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00975 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1858077) 67108864, degreeTerms% "00975 1;0\
    0976 -1;04831 -1;04892 -1;05635 -1;05795 -1;05632 -1;05792 -1;06763 -1;06963 -1;07272 -1;0\
    7382 -1;07819 -1;08019 -1;07818 -1;08018 -1;08130 -1;08220 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00976 P001.0523;04831 P001.0579;04892 P001.0546;05632 P001.0558;05792 P001.0547;05635 P001.056\
    4;05795 P001.0575;06763 P001.0559;06963 P001.0549;07272 P001.0568;07382 P001.0550;07818 P001.0\
    560;08018 P001.0551;07819 P001.0565;08019 P001.0552;08130 P001.0561;08220 P001.0553"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04036 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (809495) 67108864, degreeTerms% "04036 1;04042 -\
    1;15986 -1;16059 -1;16324 -1;16500 -1;16368 -1;16604 -1;17712 -1;17840 -1;16755 -1;16990 -1;18\
    181 -1;18587 -1;18265 -1;18693 -1;19175 -1;19696 -1;16764 -1;17001 -1;18186 -1;18593 -1;18270 \
    -1;18699 -1;19181 -1;19703 -1;19414 -1;19484 -1;20090 -1;20409 -1;20193 -1;20460 -1;20545 -1;2\
    0651 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04042 P002.0652;15986 P005.1612;16059 P005.1613;16324 P005.1614;16500 P005.1615;16368 P005.161\
    6;16604 P005.1617;17712 P005.1618;17840 P005.1619;16755 P005.1620;16990 P005.1621;18181 P005.1\
    622;18587 P005.1623;18265 P005.1624;18693 P005.1625;19175 P005.1626;19696 P005.1627;16764 P005\
    .1628;17001 P005.1629;18186 P005.1630;18593 P005.1631;18270 P005.1632;18699 P005.1633;19181 P0\
    05.1634;19703 P005.1635;19414 P005.1636;19484 P005.1637;20090 P005.1638;20409 P005.1639;20193 \
    P005.1640;20460 P005.1641;20545 P005.1642;20651 P005.1643"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.DegreeTransfer.Extensions.x4Mask123At0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04036 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (236633) 33554432, degreeTerms% "04036 1;04041 -\
    1;16028 -1;16059 -1;16452 -1;16500 -1;16541 -1;16604 -1;17804 -1;17840 -1;16921 -1;16990 -1;18\
    487 -1;18587 -1;18647 -1;18693 -1;19630 -1;19696 -1;16927 -1;17001 -1;18493 -1;18593 -1;18660 \
    -1;18699 -1;19637 -1;19703 -1;19001 -1;19484 -1;20380 -1;20409 -1;20433 -1;20460 -1;20593 -1;2\
    0651 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04041 P002.0652;16028 P005.1676;16059 P005.1613;16452 P005.1645;16500 P005.1615;16541 P005.164\
    6;16604 P005.1617;17804 P005.1647;17840 P005.1619;16921 P005.1648;16990 P005.1621;18487 P005.1\
    649;18587 P005.1623;18647 P005.1650;18693 P005.1625;19630 P005.1651;19696 P005.1627;16927 P005\
    .1678;17001 P005.1629;18493 P005.1653;18593 P005.1631;18660 P005.1654;18699 P005.1633;19637 P0\
    05.1655;19703 P005.1635;19001 P005.1656;19484 P005.1637;20380 P005.1657;20409 P005.1639;20433 \
    P005.1658;20460 P005.1641;20593 P005.1659;20651 P005.1643"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.DegreeTransfer.Extensions.x4Mask123At1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02384
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02400


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04036 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (240765) 8388608, degreeTerms% "04036 1;0404\
    0 -1;16238 -1;16324 -1;16452 -1;16500 -1;17688 -1;17712 -1;17804 -1;17840 -1;18100 -1;1818\
    1 -1;18487 -1;18587 -1;19120 -1;19175 -1;19630 -1;19696 -1;18105 -1;18186 -1;18493 -1;1859\
    3 -1;19126 -1;19181 -1;19637 -1;19703 -1;20051 -1;20090 -1;20380 -1;20409 -1;20497 -1;2054\
    5 -1;20593 -1;20651 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04040 P002.0652;16238 P005.1660;16324 P005.1614;16452 P005.1645;16500 P005.1615;17688 P005.166\
    1;17712 P005.1618;17804 P005.1647;17840 P005.1619;18100 P005.1662;18181 P005.1622;18487 P005.1\
    649;18587 P005.1623;19120 P005.1663;19175 P005.1626;19630 P005.1651;19696 P005.1627;18105 P005\
    .1664;18186 P005.1630;18493 P005.1653;18593 P005.1631;19126 P005.1665;19181 P005.1634;19637 P0\
    05.1655;19703 P005.1635;20051 P005.1666;20090 P005.1638;20380 P005.1657;20409 P005.1639;20497 \
    P005.1667;20545 P005.1642;20593 P005.1659;20651 P005.1643"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.DegreeTransfer.Extensions.x4Mask123At2
      witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04036 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (586405) 67108864, degreeTerms% "04036 1;0403\
    9 -1;16297 -1;16368 -1;16541 -1;16604 -1;17688 -1;17712 -1;17804 -1;17840 -1;18228 -1;1826\
    5 -1;18647 -1;18693 -1;19120 -1;19175 -1;19630 -1;19696 -1;18239 -1;18270 -1;18660 -1;1869\
    9 -1;19126 -1;19181 -1;19637 -1;19703 -1;20154 -1;20193 -1;20433 -1;20460 -1;20497 -1;2054\
    5 -1;20593 -1;20651 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04039 P002.0652;16297 P005.1668;16368 P005.1616;16541 P005.1646;16604 P005.1617;17688 P005.166\
    1;17712 P005.1618;17804 P005.1647;17840 P005.1619;18228 P005.1669;18265 P005.1624;18647 P005.1\
    650;18693 P005.1625;19120 P005.1663;19175 P005.1626;19630 P005.1651;19696 P005.1627;18239 P005\
    .1670;18270 P005.1632;18660 P005.1654;18699 P005.1633;19126 P005.1665;19181 P005.1634;19637 P0\
    05.1655;19703 P005.1635;20154 P005.1671;20193 P005.1640;20433 P005.1658;20460 P005.1641;20497 \
    P005.1667;20545 P005.1642;20593 P005.1659;20651 P005.1643"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.DegreeTransfer.Extensions.x4Mask123At3
      witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04036 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (320839) 67108864, degreeTerms% "04036 1;0403\
    8 -1;16704 -1;16755 -1;16921 -1;16990 -1;18100 -1;18181 -1;18487 -1;18587 -1;18228 -1;1826\
    5 -1;18647 -1;18693 -1;19120 -1;19175 -1;19630 -1;19696 -1;18946 -1;19414 -1;19001 -1;1948\
    4 -1;20051 -1;20090 -1;20380 -1;20409 -1;20154 -1;20193 -1;20433 -1;20460 -1;20497 -1;2054\
    5 -1;20593 -1;20651 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04038 P002.0652;16704 P005.1673;16755 P005.1620;16921 P005.1648;16990 P005.1621;18100 P005.166\
    2;18181 P005.1622;18487 P005.1649;18587 P005.1623;18228 P005.1669;18265 P005.1624;18647 P005.1\
    650;18693 P005.1625;19120 P005.1663;19175 P005.1626;19630 P005.1651;19696 P005.1627;18946 P005\
    .1674;19414 P005.1636;19001 P005.1656;19484 P005.1637;20051 P005.1666;20090 P005.1638;20380 P0\
    05.1657;20409 P005.1639;20154 P005.1671;20193 P005.1640;20433 P005.1658;20460 P005.1641;20497 \
    P005.1667;20545 P005.1642;20593 P005.1659;20651 P005.1643"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.DegreeTransfer.Extensions.x4Mask123At4
      witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04036 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1039429) 67108864, degreeTerms% "04036 1;04\
    037 -1;16713 -1;16764 -1;16927 -1;17001 -1;18105 -1;18186 -1;18493 -1;18593 -1;18239 -1;18\
    270 -1;18660 -1;18699 -1;19126 -1;19181 -1;19637 -1;19703 -1;18946 -1;19414 -1;19001 -1;19\
    484 -1;20051 -1;20090 -1;20380 -1;20409 -1;20154 -1;20193 -1;20433 -1;20460 -1;20497 -1;20\
    545 -1;20593 -1;20651 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04037 P002.0652;16713 P005.1675;16764 P005.1628;16927 P005.1678;17001 P005.1629;18105 P005.166\
    4;18186 P005.1630;18493 P005.1653;18593 P005.1631;18239 P005.1670;18270 P005.1632;18660 P005.1\
    654;18699 P005.1633;19126 P005.1665;19181 P005.1634;19637 P005.1655;19703 P005.1635;18946 P005\
    .1674;19414 P005.1636;19001 P005.1656;19484 P005.1637;20051 P005.1666;20090 P005.1638;20380 P0\
    05.1657;20409 P005.1639;20154 P005.1671;20193 P005.1640;20433 P005.1658;20460 P005.1641;20497 \
    P005.1667;20545 P005.1642;20593 P005.1659;20651 P005.1643"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.DegreeTransfer.Extensions.x4Mask123At5
      witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01266 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (473165) 67108864, degreeTerms% "01266 1;0127\
    0 -1;04049 -1;04317 -1;05359 -1;05957 -1;05629 -1;06570 -1;08437 -1;09027 -1;06148 -1;0656\
    9 -1;08787 -1;09026 -1;09684 -1;10263 -1;10703 -1;10927 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01270 P002.0680;04049 P002.0681;04317 P002.0653;05359 P002.0669;05957 P002.0655;06148 P002.067\
    7;06569 P002.0657;08787 P002.0671;09026 P002.0659;05629 P002.0682;06570 P002.0661;08437 P002.0\
    673;09027 P002.0663;09684 P002.0679;10263 P002.0665;10703 P002.0675;10927 P002.0667"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01266 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-3310599) 67108864, degreeTerms% "01266 1;01271 \
    -1;04048 -1;04317 -1;05358 -1;05957 -1;06149 -1;06570 -1;08788 -1;09027 -1;05628 -1;06569 -1;0\
    8436 -1;09026 -1;09683 -1;10263 -1;10702 -1;10927 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01271 P002.0651;04048 P002.0652;04317 P002.0653;05358 P002.0654;05957 P002.0655;05628 P002.065\
    6;06569 P002.0657;08436 P002.0658;09026 P002.0659;06149 P002.0660;06570 P002.0661;08788 P002.0\
    662;09027 P002.0663;09683 P002.0664;10263 P002.0665;10702 P002.0666;10927 P002.0667"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01266 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-5699157) 67108864, degreeTerms% "01266 1;01269 \
    -1;04935 -1;05359 -1;05358 -1;05957 -1;08290 -1;08437 -1;08788 -1;09027 -1;08289 -1;08787 -1;0\
    8436 -1;09026 -1;10409 -1;10703 -1;10702 -1;10927 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01269 P002.0680;04935 P002.0668;05358 P002.0654;05359 P002.0669;05957 P002.0655;08289 P002.067\
    0;08436 P002.0658;08787 P002.0671;09026 P002.0659;08290 P002.0672;08788 P002.0662;08437 P002.0\
    673;09027 P002.0663;10409 P002.0674;10702 P002.0666;10703 P002.0675;10927 P002.0667"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01266 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (20329) 2097152, degreeTerms% "01266 1;01267 -1;0\
    5156 -1;05629 -1;06149 -1;06570 -1;08290 -1;08437 -1;08788 -1;09027 -1;09552 -1;09684 -1;0968\
    3 -1;10263 -1;10409 -1;10703 -1;10702 -1;10927 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01267 P002.0680;05156 P002.0683;06149 P002.0660;05629 P002.0682;06570 P002.0661;08290 P002.067\
    2;08788 P002.0662;08437 P002.0673;09027 P002.0663;09552 P002.0678;09683 P002.0664;09684 P002.0\
    679;10263 P002.0665;10409 P002.0674;10702 P002.0666;10703 P002.0675;10927 P002.0667"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01266 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-4985731) 67108864, degreeTerms% "01266 1;01268 \
    -1;05154 -1;06148 -1;05628 -1;06569 -1;08289 -1;08787 -1;08436 -1;09026 -1;09552 -1;09684 -1;0\
    9683 -1;10263 -1;10409 -1;10703 -1;10702 -1;10927 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01268 P002.0680;05154 P002.0676;05628 P002.0656;06148 P002.0677;06569 P002.0657;08289 P002.067\
    0;08436 P002.0658;08787 P002.0671;09026 P002.0659;09552 P002.0678;09683 P002.0664;09684 P002.0\
    679;10263 P002.0665;10409 P002.0674;10702 P002.0666;10703 P002.0675;10927 P002.0667"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04043 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (682739) 33554432, degreeTerms% "04043 1;0404\
    9 -1;15987 -1;16060 -1;16325 -1;16501 -1;16367 -1;16603 -1;17713 -1;17841 -1;16756 -1;1699\
    1 -1;18182 -1;18588 -1;18264 -1;18692 -1;19176 -1;19697 -1;16765 -1;17002 -1;18187 -1;1859\
    4 -1;18269 -1;18698 -1;19182 -1;19704 -1;19419 -1;19489 -1;20091 -1;20410 -1;20192 -1;2045\
    9 -1;20546 -1;20652 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04049 P002.0652;15987 P005.1612;16060 P005.1613;16325 P005.1614;16501 P005.1615;16367 P005.161\
    6;16603 P005.1617;17713 P005.1618;17841 P005.1619;16756 P005.1620;16991 P005.1621;18182 P005.1\
    622;18588 P005.1623;18264 P005.1624;18692 P005.1625;19176 P005.1626;19697 P005.1627;16765 P005\
    .1628;17002 P005.1629;18187 P005.1630;18594 P005.1631;18269 P005.1632;18698 P005.1633;19182 P0\
    05.1634;19704 P005.1635;19419 P005.1636;19489 P005.1637;20091 P005.1638;20410 P005.1639;20192 \
    P005.1640;20459 P005.1641;20546 P005.1642;20652 P005.1643"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.DegreeTransfer.Extensions.x4Mask123At0
      witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04043 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-369683) 16777216, degreeTerms% "04043 1;04\
    048 -1;16031 -1;16060 -1;16454 -1;16501 -1;16540 -1;16603 -1;17805 -1;17841 -1;16922 -1;16\
    991 -1;18488 -1;18588 -1;18646 -1;18692 -1;19631 -1;19697 -1;16930 -1;17002 -1;18494 -1;18\
    594 -1;18659 -1;18698 -1;19638 -1;19704 -1;19005 -1;19489 -1;20381 -1;20410 -1;20432 -1;20\
    459 -1;20594 -1;20652 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04048 P002.0652;16031 P005.1644;16060 P005.1613;16454 P005.1645;16501 P005.1615;16540 P005.164\
    6;16603 P005.1617;17805 P005.1647;17841 P005.1619;16922 P005.1648;16991 P005.1621;18488 P005.1\
    649;18588 P005.1623;18646 P005.1650;18692 P005.1625;19631 P005.1651;19697 P005.1627;16930 P005\
    .1652;17002 P005.1629;18494 P005.1653;18594 P005.1631;18659 P005.1654;18698 P005.1633;19638 P0\
    05.1655;19704 P005.1635;19005 P005.1656;19489 P005.1637;20381 P005.1657;20410 P005.1639;20432 \
    P005.1658;20459 P005.1641;20594 P005.1659;20652 P005.1643"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.DegreeTransfer.Extensions.x4Mask123At1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04043 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (333253) 33554432, degreeTerms% "04043 1;04047 -\
    1;16239 -1;16325 -1;16454 -1;16501 -1;17689 -1;17713 -1;17805 -1;17841 -1;18101 -1;18182 -1;18\
    488 -1;18588 -1;19121 -1;19176 -1;19631 -1;19697 -1;18106 -1;18187 -1;18494 -1;18594 -1;19127 \
    -1;19182 -1;19638 -1;19704 -1;20052 -1;20091 -1;20381 -1;20410 -1;20498 -1;20546 -1;20594 -1;2\
    0652 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04047 P002.0652;16239 P005.1660;16325 P005.1614;16454 P005.1645;16501 P005.1615;17689 P005.166\
    1;17713 P005.1618;17805 P005.1647;17841 P005.1619;18101 P005.1662;18182 P005.1622;18488 P005.1\
    649;18588 P005.1623;19121 P005.1663;19176 P005.1626;19631 P005.1651;19697 P005.1627;18106 P005\
    .1664;18187 P005.1630;18494 P005.1653;18594 P005.1631;19127 P005.1665;19182 P005.1634;19638 P0\
    05.1655;19704 P005.1635;20052 P005.1666;20091 P005.1638;20381 P005.1657;20410 P005.1639;20498 \
    P005.1667;20546 P005.1642;20594 P005.1659;20652 P005.1643"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.DegreeTransfer.Extensions.x4Mask123At2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04043 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-361205) 67108864, degreeTerms% "04043 1;04\
    046 -1;16295 -1;16367 -1;16540 -1;16603 -1;17689 -1;17713 -1;17805 -1;17841 -1;18227 -1;18\
    264 -1;18646 -1;18692 -1;19121 -1;19176 -1;19631 -1;19697 -1;18238 -1;18269 -1;18659 -1;18\
    698 -1;19127 -1;19182 -1;19638 -1;19704 -1;20153 -1;20192 -1;20432 -1;20459 -1;20498 -1;20\
    546 -1;20594 -1;20652 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04046 P002.0652;16295 P005.1668;16367 P005.1616;16540 P005.1646;16603 P005.1617;17689 P005.166\
    1;17713 P005.1618;17805 P005.1647;17841 P005.1619;18227 P005.1669;18264 P005.1624;18646 P005.1\
    650;18692 P005.1625;19121 P005.1663;19176 P005.1626;19631 P005.1651;19697 P005.1627;18238 P005\
    .1670;18269 P005.1632;18659 P005.1654;18698 P005.1633;19127 P005.1665;19182 P005.1634;19638 P0\
    05.1655;19704 P005.1635;20153 P005.1671;20192 P005.1640;20432 P005.1658;20459 P005.1641;20498 \
    P005.1667;20546 P005.1642;20594 P005.1659;20652 P005.1643"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.DegreeTransfer.Extensions.x4Mask123At3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04043 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (2836035) 67108864, degreeTerms% "04043 1;04\
    045 -1;16705 -1;16756 -1;16922 -1;16991 -1;18101 -1;18182 -1;18488 -1;18588 -1;18227 -1;18\
    264 -1;18646 -1;18692 -1;19121 -1;19176 -1;19631 -1;19697 -1;18950 -1;19419 -1;19005 -1;19\
    489 -1;20052 -1;20091 -1;20381 -1;20410 -1;20153 -1;20192 -1;20432 -1;20459 -1;20498 -1;20\
    546 -1;20594 -1;20652 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04045 P002.0652;16705 P005.1673;16756 P005.1620;16922 P005.1648;16991 P005.1621;18101 P005.166\
    2;18182 P005.1622;18488 P005.1649;18588 P005.1623;18227 P005.1669;18264 P005.1624;18646 P005.1\
    650;18692 P005.1625;19121 P005.1663;19176 P005.1626;19631 P005.1651;19697 P005.1627;18950 P005\
    .1674;19419 P005.1636;19005 P005.1656;19489 P005.1637;20052 P005.1666;20091 P005.1638;20381 P0\
    05.1657;20410 P005.1639;20153 P005.1671;20192 P005.1640;20432 P005.1658;20459 P005.1641;20498 \
    P005.1667;20546 P005.1642;20594 P005.1659;20652 P005.1643"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.DegreeTransfer.Extensions.x4Mask123At4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04043 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1660317) 67108864, degreeTerms% "04043 1;0\
    4044 -1;16714 -1;16765 -1;16930 -1;17002 -1;18106 -1;18187 -1;18494 -1;18594 -1;18238 -1;1\
    8269 -1;18659 -1;18698 -1;19127 -1;19182 -1;19638 -1;19704 -1;18950 -1;19419 -1;19005 -1;1\
    9489 -1;20052 -1;20091 -1;20381 -1;20410 -1;20153 -1;20192 -1;20432 -1;20459 -1;20498 -1;2\
    0546 -1;20594 -1;20652 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04044 P002.0652;16714 P005.1675;16765 P005.1628;16930 P005.1652;17002 P005.1629;18106 P005.166\
    4;18187 P005.1630;18494 P005.1653;18594 P005.1631;18238 P005.1670;18269 P005.1632;18659 P005.1\
    654;18698 P005.1633;19127 P005.1665;19182 P005.1634;19638 P005.1655;19704 P005.1635;18950 P005\
    .1674;19419 P005.1636;19005 P005.1656;19489 P005.1637;20052 P005.1666;20091 P005.1638;20381 P0\
    05.1657;20410 P005.1639;20153 P005.1671;20192 P005.1640;20432 P005.1658;20459 P005.1641;20498 \
    P005.1667;20546 P005.1642;20594 P005.1659;20652 P005.1643"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.DegreeTransfer.Extensions.x4Mask123At5 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 1, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00076 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-152733) 16777216, degreeTerms% "00076 1;00077 \
    -1;00468 -1;00604 -1;00593 -1;00685 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00077 P001.0443;00468 P001.0483;00593 P001.0482;00604 P001.0479;00685 P001.0602"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02400
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02416


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 1, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00076 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-2887481) 67108864, degreeTerms% "00076 1;00080 \
    -1;00294 -1;00604 -1;00532 -1;00685 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00080 P001.0443;00294 P001.0477;00532 P001.0604;00604 P001.0479;00685 P001.0602"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 1, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00076 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2160613) 67108864, degreeTerms% "00076 1;00086 \
    -1;00284 -1;00593 -1;00532 -1;00685 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00086 P001.0443;00284 P001.0481;00532 P001.0604;00593 P001.0482;00685 P001.0602"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00276 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-390763) 33554432, degreeTerms% "00276 1;00278 -\
    1;01176 -1;01534 -1;02037 -1;02281 -1;02731 -1;02933 -1;03094 -1;03340 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00278 P001.0481;01176 P001.0535;01534 P001.0525;02037 P001.0532;02281 P002.0685;02731 P001.053\
    6;02933 P001.0529;03094 P001.0534;03340 P001.0530"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00276 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-2825075) 67108864, degreeTerms% "00276 1;00294 \
    -1;00882 -1;01534 -1;01451 -1;02281 -1;02422 -1;02933 -1;02787 -1;03340 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00294 P001.0481;00882 P001.0523;01451 P002.0684;01534 P001.0525;02281 P002.0685;02422 P001.052\
    7;02787 P001.0528;02933 P001.0529;03340 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00276 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (228127) 33554432, degreeTerms% "00276 1;0028\
    4 -1;01113 -1;02037 -1;01451 -1;02281 -1;02554 -1;03094 -1;02787 -1;03340 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00284 P001.0481;01113 P001.0572;01451 P002.0684;02037 P001.0532;02281 P002.0685;02554 P001.057\
    3;02787 P001.0528;03094 P001.0534;03340 P001.0530"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00276 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-525537) 33554432, degreeTerms% "00276 1;00277 -\
    1;01959 -1;02731 -1;02422 -1;02933 -1;02554 -1;03094 -1;02787 -1;03340 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00277 P001.0481;01959 P001.0537;02422 P001.0527;02554 P001.0573;02787 P001.0528;02731 P001.053\
    6;02933 P001.0529;03094 P001.0534;03340 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00462 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-615543) 67108864, degreeTerms% "00462 1;00468 -\
    1;00995 -1;01676 -1;01675 -1;02402 -1;02502 -1;03074 -1;03071 -1;03517 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00468 P001.0481;00995 P001.0523;01675 P001.0524;01676 P001.0525;02402 P001.0526;02502 P001.052\
    7;03071 P001.0528;03074 P001.0570;03517 P001.0605"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00462 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-23579) 33554432, degreeTerms% "00462 1;0046\
    4 -1;01181 -1;01676 -1;02216 -1;02402 -1;02736 -1;03074 -1;03271 -1;03517 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00464 P001.0481;01181 P001.0580;01676 P001.0525;02216 P001.0532;02402 P001.0526;02736 P001.058\
    1;03074 P001.0570;03271 P001.0606;03517 P001.0605"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00462 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (406797) 67108864, degreeTerms% "00462 1;0046\
    5 -1;01175 -1;01675 -1;02216 -1;02402 -1;02728 -1;03071 -1;03271 -1;03517 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00465 P001.0481;01175 P001.0531;01675 P001.0524;02216 P001.0532;02402 P001.0526;02728 P001.053\
    3;03071 P001.0528;03271 P001.0606;03517 P001.0605"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00462 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-474257) 33554432, degreeTerms% "00462 1;00463 -\
    1;02021 -1;02502 -1;02736 -1;03074 -1;02728 -1;03071 -1;03271 -1;03517 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00463 P001.0481;02021 P001.0537;02502 P001.0527;02728 P001.0533;03071 P001.0528;02736 P001.058\
    1;03074 P001.0570;03271 P001.0606;03517 P001.0605"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01172 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1143203) 67108864, degreeTerms% "01172 1;0\
    1176 -1;04055 -1;04277 -1;05373 -1;05910 -1;05671 -1;06640 -1;08444 -1;09054 -1;06110 -1;0\
    6513 -1;08717 -1;08974 -1;09738 -1;10251 -1;10710 -1;10895 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01176 P002.0680;04055 P002.0681;04277 P002.0653;05373 P002.0669;05910 P002.0655;06110 P002.067\
    7;06513 P002.0657;08717 P002.0671;08974 P005.1687;05671 P002.0682;06640 P002.0661;08444 P002.0\
    673;09054 P002.0663;09738 P002.0679;10251 P002.0687;10710 P002.0675;10895 P002.0667"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01172 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-130037) 67108864, degreeTerms% "01172 1;01181 \
    -1;04002 -1;04277 -1;05267 -1;05910 -1;06194 -1;06640 -1;08844 -1;09054 -1;05586 -1;06513 -1;0\
    8396 -1;08974 -1;09670 -1;10251 -1;10660 -1;10895 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01181 P002.0680;04002 P002.0652;04277 P002.0653;05267 P002.0654;05910 P002.0655;05586 P002.065\
    6;06513 P002.0657;08396 P005.1688;08974 P005.1687;06194 P002.0660;06640 P002.0661;08844 P002.0\
    662;09054 P002.0663;09670 P002.0686;10251 P002.0687;10660 P002.0666;10895 P002.0667"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01172 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-49761) 16777216, degreeTerms% "01172 1;01175 -\
    1;04907 -1;05373 -1;05267 -1;05910 -1;08300 -1;08444 -1;08844 -1;09054 -1;08230 -1;08717 -1;08\
    396 -1;08974 -1;10377 -1;10710 -1;10660 -1;10895 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01175 P002.0680;04907 P002.0688;05267 P002.0654;05373 P002.0669;05910 P002.0655;08230 P002.068\
    9;08396 P005.1688;08717 P002.0671;08974 P005.1687;08300 P002.0672;08844 P002.0662;08444 P002.0\
    673;09054 P002.0663;10377 P002.0674;10660 P002.0666;10710 P002.0675;10895 P002.0667"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01172 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (106039) 33554432, degreeTerms% "01172 1;01173 -\
    1;05212 -1;05671 -1;06194 -1;06640 -1;08300 -1;08444 -1;08844 -1;09054 -1;09579 -1;09738 -1;09\
    670 -1;10251 -1;10377 -1;10710 -1;10660 -1;10895 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01173 P002.0680;05212 P002.0683;06194 P002.0660;05671 P002.0682;06640 P002.0661;08300 P002.067\
    2;08844 P002.0662;08444 P002.0673;09054 P002.0663;09579 P002.0678;09670 P002.0686;09738 P002.0\
    679;10251 P002.0687;10377 P002.0674;10660 P002.0666;10710 P002.0675;10895 P002.0667"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01172 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (192933) 67108864, degreeTerms% "01172 1;01174 -\
    1;05112 -1;06110 -1;05586 -1;06513 -1;08230 -1;08717 -1;08396 -1;08974 -1;09579 -1;09738 -1;09\
    670 -1;10251 -1;10377 -1;10710 -1;10660 -1;10895 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01174 P002.0680;05112 P002.0676;05586 P002.0656;06110 P002.0677;06513 P002.0657;08230 P002.068\
    9;08396 P005.1688;08717 P002.0671;08974 P005.1687;09579 P002.0678;09670 P002.0686;09738 P002.0\
    679;10251 P002.0687;10377 P002.0674;10660 P002.0666;10710 P002.0675;10895 P002.0667"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00989 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-26411) 8388608, degreeTerms% "00989 1;0099\
    5 -1;03871 -1;04202 -1;04201 -1;04687 -1;04897 -2;05814 -2;05811 -2;07008 -2;07404 -1;0806\
    4 -1;08063 -1;08225 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00995 P001.0523;03871 P001.0538;04201 P001.0539;04202 P001.0540;04687 P001.0541;04897 P001.054\
    2;05811 P001.0543;05814 P001.0574;07008 P001.0545;04897 P001.0546;05811 P001.0547;05814 P001.0\
    575;07008 P001.0549;07404 P001.0550;08063 P001.0551;08064 P001.0552;08225 P001.0553"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02416
end
end

/- ENReplay.Batches.Degree.B0038 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows02432


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00989 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-384519) 33554432, degreeTerms% "00989 1;00991 -\
    1;04054 -1;04202 -1;04623 -1;04687 -1;05670 -2;05814 -2;06808 -2;07008 -2;07864 -1;08064 -1;08\
    135 -1;08225 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00991 P001.0523;04054 P001.0562;04202 P001.0540;04623 P001.0555;04687 P001.0541;05670 P001.056\
    3;05814 P001.0574;06808 P001.0557;07008 P001.0545;05670 P001.0564;05814 P001.0575;06808 P001.0\
    559;07008 P001.0549;07864 P001.0565;08064 P001.0552;08135 P001.0561;08225 P001.0553"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00989 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-147145) 67108864, degreeTerms% "00989 1;00992 -\
    1;04053 -1;04201 -1;04623 -1;04687 -1;05667 -2;05811 -2;06808 -2;07008 -2;07863 -1;08063 -1;08\
    135 -1;08225 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00992 P001.0523;04053 P001.0554;04201 P001.0539;04623 P001.0555;04687 P001.0541;05667 P001.055\
    6;05811 P001.0543;06808 P001.0557;07008 P001.0545;05667 P001.0558;05811 P001.0547;06808 P001.0\
    559;07008 P001.0549;07863 P001.0560;08063 P001.0551;08135 P001.0561;08225 P001.0553"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00989 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-295017) 67108864, degreeTerms% "00989 1;00990 -\
    1;04849 -1;04897 -1;05670 -1;05814 -1;05667 -1;05811 -1;06808 -1;07008 -1;07294 -1;07404 -1;07\
    864 -1;08064 -1;07863 -1;08063 -1;08135 -1;08225 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00990 P001.0566;04849 P001.0567;04897 P001.0542;05667 P001.0556;05811 P001.0543;05670 P001.056\
    3;05814 P001.0574;06808 P001.0557;07008 P001.0545;07294 P001.0568;07404 P001.0550;07863 P001.0\
    560;08063 P001.0551;07864 P001.0565;08064 P001.0552;08135 P001.0561;08225 P001.0553"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-295017) 67108864, degreeTerms% "00989 1;00990 -\
    1;04849 -1;04897 -1;05670 -1;05814 -1;05667 -1;05811 -1;06808 -1;07008 -1;07294 -1;07404 -1;07\
    864 -1;08064 -1;07863 -1;08063 -1;08135 -1;08225 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04050 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-906425) 67108864, degreeTerms% "04050 1;04055 -\
    1;15988 -1;16061 -1;16327 -1;16503 -1;16373 -1;16613 -1;17714 -1;17845 -1;16767 -2;17008 -2;18\
    190 -2;18602 -2;18275 -2;18707 -2;19195 -2;19723 -2;19411 -1;19481 -1;20100 -1;20411 -1;20204 \
    -1;20461 -1;20547 -1;20653 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04055 P002.0652;15988 P005.1612;16061 P005.1613;16327 P005.1614;16503 P005.1615;16373 P005.161\
    6;16613 P005.1617;17714 P005.1618;17845 P005.1619;16767 P005.1620;17008 P005.1621;18190 P005.1\
    622;18602 P005.1623;18275 P005.1624;18707 P005.1625;19195 P005.1626;19723 P005.1627;16767 P005\
    .1628;17008 P005.1629;18190 P005.1630;18602 P005.1631;18275 P005.1632;18707 P005.1633;19195 P0\
    05.1634;19723 P005.1635;19411 P005.1636;19481 P005.1637;20100 P005.1638;20411 P005.1639;20204 \
    P005.1640;20461 P005.1689;20547 P005.1642;20653 P005.1643"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.DegreeTransfer.Extensions.x4Mask123At0
      witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04050 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1621003) 67108864, degreeTerms% "04050 1;04054 \
    -1;16025 -1;16061 -1;16456 -1;16503 -1;16547 -1;16613 -1;17813 -1;17845 -1;16924 -2;17008 -2;1\
    8502 -2;18602 -2;18672 -2;18707 -2;19657 -2;19723 -2;18999 -1;19481 -1;20382 -1;20411 -1;2043\
    4 -1;20461 -1;20595 -1;20653 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04054 P002.0652;16025 P005.1676;16061 P005.1613;16456 P005.1645;16503 P005.1615;16547 P005.164\
    6;16613 P005.1617;17813 P005.1647;17845 P005.1619;16924 P005.1677;17008 P005.1621;18502 P005.1\
    649;18602 P005.1623;18672 P005.1650;18707 P005.1625;19657 P005.1651;19723 P005.1627;16924 P005\
    .1678;17008 P005.1629;18502 P005.1653;18602 P005.1631;18672 P005.1654;18707 P005.1633;19657 P0\
    05.1655;19723 P005.1635;18999 P005.1656;19481 P005.1637;20382 P005.1657;20411 P005.1639;20434 \
    P005.1690;20461 P005.1689;20595 P005.1659;20653 P005.1643"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.DegreeTransfer.Extensions.x4Mask123At1
      witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04050 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (62713) 33554432, degreeTerms% "04050 1;0405\
    3 -1;16240 -1;16327 -1;16456 -1;16503 -1;17691 -1;17714 -1;17813 -1;17845 -1;18109 -2;1819\
    0 -2;18502 -2;18602 -2;19140 -2;19195 -2;19657 -2;19723 -2;20061 -1;20100 -1;20382 -1;2041\
    1 -1;20499 -1;20547 -1;20595 -1;20653 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04053 P002.0652;16240 P005.1660;16327 P005.1614;16456 P005.1645;16503 P005.1615;17691 P005.166\
    1;17714 P005.1618;17813 P005.1647;17845 P005.1619;18109 P005.1662;18190 P005.1622;18502 P005.1\
    649;18602 P005.1623;19140 P005.1663;19195 P005.1626;19657 P005.1651;19723 P005.1627;18109 P005\
    .1664;18190 P005.1630;18502 P005.1653;18602 P005.1631;19140 P005.1665;19195 P005.1634;19657 P0\
    05.1655;19723 P005.1635;20061 P005.1666;20100 P005.1638;20382 P005.1657;20411 P005.1639;20499 \
    P005.1667;20547 P005.1642;20595 P005.1659;20653 P005.1643"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.DegreeTransfer.Extensions.x4Mask123At2
      witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04050 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-66489) 33554432, degreeTerms% "04050 1;0405\
    2 -1;16303 -1;16373 -1;16547 -1;16613 -1;17691 -1;17714 -1;17813 -1;17845 -1;18246 -2;1827\
    5 -2;18672 -2;18707 -2;19140 -2;19195 -2;19657 -2;19723 -2;20165 -1;20204 -1;20434 -1;2046\
    1 -1;20499 -1;20547 -1;20595 -1;20653 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04052 P002.0652;16303 P005.1668;16373 P005.1616;16547 P005.1646;16613 P005.1617;17691 P005.166\
    1;17714 P005.1618;17813 P005.1647;17845 P005.1619;18246 P005.1669;18275 P005.1624;18672 P005.1\
    650;18707 P005.1625;19140 P005.1663;19195 P005.1626;19657 P005.1651;19723 P005.1627;18246 P005\
    .1670;18275 P005.1632;18672 P005.1654;18707 P005.1633;19140 P005.1665;19195 P005.1634;19657 P0\
    05.1655;19723 P005.1635;20165 P005.1671;20204 P005.1640;20434 P005.1690;20461 P005.1689;20499 \
    P005.1667;20547 P005.1642;20595 P005.1659;20653 P005.1643"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.DegreeTransfer.Extensions.x4Mask123At3
      witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04050 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-8405) 33554432, degreeTerms% "04050 1;0405\
    1 -1;16716 -1;16767 -1;16924 -1;17008 -1;18109 -1;18190 -1;18502 -1;18602 -1;18246 -1;1827\
    5 -1;18672 -1;18707 -1;19140 -1;19195 -1;19657 -1;19723 -1;18944 -1;19411 -1;18999 -1;1948\
    1 -1;20061 -1;20100 -1;20382 -1;20411 -1;20165 -1;20204 -1;20434 -1;20461 -1;20499 -1;2054\
    7 -1;20595 -1;20653 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04051 P005.1672;16716 P005.1673;16767 P005.1620;16924 P005.1677;17008 P005.1621;18109 P005.166\
    2;18190 P005.1622;18502 P005.1649;18602 P005.1623;18246 P005.1669;18275 P005.1624;18672 P005.1\
    650;18707 P005.1625;19140 P005.1663;19195 P005.1626;19657 P005.1651;19723 P005.1627;18944 P005\
    .1674;19411 P005.1636;18999 P005.1656;19481 P005.1637;20061 P005.1666;20100 P005.1638;20382 P0\
    05.1657;20411 P005.1639;20165 P005.1671;20204 P005.1640;20434 P005.1690;20461 P005.1689;20499 \
    P005.1667;20547 P005.1642;20595 P005.1659;20653 P005.1643"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.DegreeTransfer.Extensions.x4Mask123At4
      witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-8405) 33554432, degreeTerms% "04050 1;0405\
    1 -1;16716 -1;16767 -1;16924 -1;17008 -1;18109 -1;18190 -1;18502 -1;18602 -1;18246 -1;1827\
    5 -1;18672 -1;18707 -1;19140 -1;19195 -1;19657 -1;19723 -1;18944 -1;19411 -1;18999 -1;1948\
    1 -1;20061 -1;20100 -1;20382 -1;20411 -1;20165 -1;20204 -1;20434 -1;20461 -1;20499 -1;2054\
    7 -1;20595 -1;20653 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00335 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-4960501) 67108864, degreeTerms% "00335 1;0033\
    7 -1;01197 -1;01571 -1;02074 -1;02313 -1;02655 -1;02952 -1;03131 -1;03377 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00337 P001.0481;01197 P001.0535;01571 P001.0525;02074 P001.0532;02313 P002.0685;02655 P001.053\
    6;02952 P001.0529;03131 P001.0534;03377 P001.0530"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00335 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-222411) 33554432, degreeTerms% "00335 1;00353 \
    -1;00913 -1;01571 -1;01488 -1;02313 -1;02438 -1;02952 -1;02821 -1;03377 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00353 P001.0481;00913 P001.0523;01488 P002.0684;01571 P001.0525;02313 P002.0685;02438 P001.052\
    7;02821 P001.0528;02952 P001.0529;03377 P001.0530"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00335 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (90967) 67108864, degreeTerms% "00335 1;0034\
    3 -1;01150 -1;02074 -1;01488 -1;02313 -1;02567 -1;03131 -1;02821 -1;03377 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00343 P001.0481;01150 P001.0572;01488 P002.0684;02074 P001.0532;02313 P002.0685;02567 P001.057\
    3;02821 P001.0528;03131 P001.0534;03377 P001.0530"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00335 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-292849) 67108864, degreeTerms% "00335 1;00336 \
    -1;01869 -1;02655 -1;02438 -1;02952 -1;02567 -1;03131 -1;02821 -1;03377 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00336 P001.0481;01869 P001.0537;02438 P001.0527;02567 P001.0573;02821 P001.0528;02655 P001.053\
    6;02952 P001.0529;03131 P001.0534;03377 P001.0530"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01193 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-499111) 67108864, degreeTerms% "01193 1;01197 \
    -1;04061 -1;04290 -1;05380 -1;05923 -1;05657 -1;06626 -1;08451 -1;09061 -1;06116 -1;06520 -1;0\
    8724 -1;08980 -1;09719 -1;10257 -1;10717 -1;10902 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01197 P002.0680;04061 P002.0681;04290 P002.0653;05380 P002.0669;05923 P002.0655;06116 P002.067\
    7;06520 P002.0657;08724 P002.0671;08980 P005.1687;05657 P002.0682;06626 P002.0661;08451 P002.0\
    673;09061 P002.0663;09719 P002.0679;10257 P002.0687;10717 P002.0675;10902 P002.0667"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01193 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (1562913) 67108864, degreeTerms% "01193 1;01202 \
    -1;04009 -1;04290 -1;05281 -1;05923 -1;06181 -1;06626 -1;08851 -1;09061 -1;05593 -1;06520 -1;0\
    8402 -1;08980 -1;09676 -1;10257 -1;10667 -1;10902 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01202 P002.0680;04009 P002.0652;04290 P002.0653;05281 P002.0654;05923 P002.0655;05593 P002.065\
    6;06520 P002.0657;08402 P005.1688;08980 P005.1687;06181 P002.0660;06626 P002.0661;08851 P002.0\
    662;09061 P002.0663;09676 P002.0686;10257 P002.0687;10667 P002.0666;10902 P002.0667"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02432
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02448


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01193 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-162783) 33554432, degreeTerms% "01193 1;01196 -\
    1;04918 -1;05380 -1;05281 -1;05923 -1;08307 -1;08451 -1;08851 -1;09061 -1;08242 -1;08724 -1;08\
    402 -1;08980 -1;10384 -1;10717 -1;10667 -1;10902 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01196 P002.0680;04918 P002.0688;05281 P002.0654;05380 P002.0669;05923 P002.0655;08242 P002.068\
    9;08402 P005.1688;08724 P002.0671;08980 P005.1687;08307 P002.0672;08851 P002.0662;08451 P002.0\
    673;09061 P002.0663;10384 P002.0674;10667 P002.0666;10717 P002.0675;10902 P002.0667"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01193 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (1111037) 67108864, degreeTerms% "01193 1;01194 -\
    1;05191 -1;05657 -1;06181 -1;06626 -1;08307 -1;08451 -1;08851 -1;09061 -1;09546 -1;09719 -1;09\
    676 -1;10257 -1;10384 -1;10717 -1;10667 -1;10902 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01194 P002.0680;05191 P002.0683;06181 P002.0660;05657 P002.0682;06626 P002.0661;08307 P002.067\
    2;08851 P002.0662;08451 P002.0673;09061 P002.0663;09546 P002.0678;09676 P002.0686;09719 P002.0\
    679;10257 P002.0687;10384 P002.0674;10667 P002.0666;10717 P002.0675;10902 P002.0667"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01193 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2455757) 67108864, degreeTerms% "01193 1;01195 \
    -1;05119 -1;06116 -1;05593 -1;06520 -1;08242 -1;08724 -1;08402 -1;08980 -1;09546 -1;09719 -1;0\
    9676 -1;10257 -1;10384 -1;10717 -1;10667 -1;10902 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01195 P002.0680;05119 P002.0676;05593 P002.0656;06116 P002.0677;06520 P002.0657;08242 P002.068\
    9;08402 P005.1688;08724 P002.0671;08980 P005.1687;09546 P002.0678;09676 P002.0686;09719 P002.0\
    679;10257 P002.0687;10384 P002.0674;10667 P002.0666;10717 P002.0675;10902 P002.0667"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04056 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-14889) 1048576, degreeTerms% "04056 1;0406\
    1 -1;15989 -1;16063 -1;16328 -1;16505 -1;16371 -1;16611 -1;17715 -1;17846 -1;16768 -2;1700\
    9 -2;18191 -2;18603 -2;18272 -2;18704 -2;19196 -2;19724 -2;19412 -1;19482 -1;20101 -1;2041\
    2 -1;20203 -1;20462 -1;20548 -1;20654 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04061 P002.0652;15989 P005.1612;16063 P005.1613;16328 P005.1614;16505 P005.1615;16371 P005.161\
    6;16611 P005.1617;17715 P005.1618;17846 P005.1619;16768 P005.1620;17009 P005.1621;18191 P005.1\
    622;18603 P005.1623;18272 P005.1624;18704 P005.1625;19196 P005.1626;19724 P005.1627;16768 P005\
    .1628;17009 P005.1629;18191 P005.1630;18603 P005.1631;18272 P005.1632;18704 P005.1633;19196 P0\
    05.1634;19724 P005.1635;19412 P005.1636;19482 P005.1637;20101 P005.1638;20412 P005.1639;20203 \
    P005.1640;20462 P005.1641;20548 P005.1642;20654 P005.1643"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.DegreeTransfer.Extensions.x4Mask123At0
      witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04056 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-427409) 67108864, degreeTerms% "04056 1;04060 -\
    1;16026 -1;16063 -1;16458 -1;16505 -1;16545 -1;16611 -1;17814 -1;17846 -1;16925 -2;17009 -2;18\
    503 -2;18603 -2;18669 -2;18704 -2;19658 -2;19724 -2;19000 -1;19482 -1;20383 -1;20412 -1;20435 \
    -1;20462 -1;20596 -1;20654 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04060 P002.0652;16026 P005.1676;16063 P005.1613;16458 P005.1645;16505 P005.1615;16545 P005.164\
    6;16611 P005.1617;17814 P005.1647;17846 P005.1619;16925 P005.1677;17009 P005.1621;18503 P005.1\
    649;18603 P005.1623;18669 P005.1650;18704 P005.1625;19658 P005.1651;19724 P005.1627;16925 P005\
    .1678;17009 P005.1629;18503 P005.1653;18603 P005.1631;18669 P005.1654;18704 P005.1633;19658 P0\
    05.1655;19724 P005.1635;19000 P005.1656;19482 P005.1637;20383 P005.1657;20412 P005.1639;20435 \
    P005.1658;20462 P005.1641;20596 P005.1659;20654 P005.1643"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.DegreeTransfer.Extensions.x4Mask123At1
      witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04056 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (165415) 16777216, degreeTerms% "04056 1;0405\
    9 -1;16241 -1;16328 -1;16458 -1;16505 -1;17692 -1;17715 -1;17814 -1;17846 -1;18110 -2;1819\
    1 -2;18503 -2;18603 -2;19141 -2;19196 -2;19658 -2;19724 -2;20062 -1;20101 -1;20383 -1;2041\
    2 -1;20500 -1;20548 -1;20596 -1;20654 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04059 P002.0652;16241 P005.1660;16328 P005.1614;16458 P005.1645;16505 P005.1615;17692 P005.166\
    1;17715 P005.1618;17814 P005.1647;17846 P005.1619;18110 P005.1662;18191 P005.1622;18503 P005.1\
    649;18603 P005.1623;19141 P005.1663;19196 P005.1626;19658 P005.1651;19724 P005.1627;18110 P005\
    .1664;18191 P005.1630;18503 P005.1653;18603 P005.1631;19141 P005.1665;19196 P005.1634;19658 P0\
    05.1655;19724 P005.1635;20062 P005.1666;20101 P005.1638;20383 P005.1657;20412 P005.1639;20500 \
    P005.1667;20548 P005.1642;20596 P005.1659;20654 P005.1643"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.DegreeTransfer.Extensions.x4Mask123At2
      witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04056 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (702589) 67108864, degreeTerms% "04056 1;0405\
    8 -1;16300 -1;16371 -1;16545 -1;16611 -1;17692 -1;17715 -1;17814 -1;17846 -1;18243 -2;1827\
    2 -2;18669 -2;18704 -2;19141 -2;19196 -2;19658 -2;19724 -2;20164 -1;20203 -1;20435 -1;2046\
    2 -1;20500 -1;20548 -1;20596 -1;20654 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04058 P002.0652;16300 P005.1668;16371 P005.1616;16545 P005.1646;16611 P005.1617;17692 P005.166\
    1;17715 P005.1618;17814 P005.1647;17846 P005.1619;18243 P005.1669;18272 P005.1624;18669 P005.1\
    650;18704 P005.1625;19141 P005.1663;19196 P005.1626;19658 P005.1651;19724 P005.1627;18243 P005\
    .1670;18272 P005.1632;18669 P005.1654;18704 P005.1633;19141 P005.1665;19196 P005.1634;19658 P0\
    05.1655;19724 P005.1635;20164 P005.1671;20203 P005.1640;20435 P005.1658;20462 P005.1641;20500 \
    P005.1667;20548 P005.1642;20596 P005.1659;20654 P005.1643"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.DegreeTransfer.Extensions.x4Mask123At3
      witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04056 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-330509) 16777216, degreeTerms% "04056 1;04057 -\
    1;16717 -1;16768 -1;16925 -1;17009 -1;18110 -1;18191 -1;18503 -1;18603 -1;18243 -1;18272 -1;18\
    669 -1;18704 -1;19141 -1;19196 -1;19658 -1;19724 -1;18945 -1;19412 -1;19000 -1;19482 -1;20062 \
    -1;20101 -1;20383 -1;20412 -1;20164 -1;20203 -1;20435 -1;20462 -1;20500 -1;20548 -1;20596 -1;2\
    0654 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04057 P005.1672;16717 P005.1673;16768 P005.1620;16925 P005.1677;17009 P005.1621;18110 P005.166\
    2;18191 P005.1622;18503 P005.1649;18603 P005.1623;18243 P005.1669;18272 P005.1624;18669 P005.1\
    650;18704 P005.1625;19141 P005.1663;19196 P005.1626;19658 P005.1651;19724 P005.1627;18945 P005\
    .1674;19412 P005.1636;19000 P005.1656;19482 P005.1637;20062 P005.1666;20101 P005.1638;20383 P0\
    05.1657;20412 P005.1639;20164 P005.1671;20203 P005.1640;20435 P005.1658;20462 P005.1641;20500 \
    P005.1667;20548 P005.1642;20596 P005.1659;20654 P005.1643"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.DegreeTransfer.Extensions.x4Mask123At4
      witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-330509) 16777216, degreeTerms% "04056 1;04057 -\
    1;16717 -1;16768 -1;16925 -1;17009 -1;18110 -1;18191 -1;18503 -1;18603 -1;18243 -1;18272 -1;18\
    669 -1;18704 -1;19141 -1;19196 -1;19658 -1;19724 -1;18945 -1;19412 -1;19000 -1;19482 -1;20062 \
    -1;20101 -1;20383 -1;20412 -1;20164 -1;20203 -1;20435 -1;20462 -1;20500 -1;20548 -1;20596 -1;2\
    0654 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00405 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-203251) 33554432, degreeTerms% "00405 1;00407 -\
    1;01252 -1;01630 -1;02158 -1;02366 -1;02634 -1;02938 -1;03223 -1;03469 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00407 P001.0481;01252 P001.0535;01630 P001.0525;02158 P001.0532;02366 P002.0685;02634 P001.053\
    6;02938 P001.0570;03223 P001.0534;03469 P001.0530"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00405 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-287143) 67108864, degreeTerms% "00405 1;00416 \
    -1;00950 -1;01630 -1;01625 -1;02366 -1;02425 -1;02938 -1;02926 -1;03469 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00416 P001.0481;00950 P001.0523;01625 P002.0684;01630 P001.0525;02366 P002.0685;02425 P001.057\
    7;02926 P001.0528;02938 P001.0570;03469 P001.0530"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00405 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-837685) 67108864, degreeTerms% "00405 1;00410 \
    -1;01247 -1;02158 -1;01625 -1;02366 -1;02622 -1;03223 -1;02926 -1;03469 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00410 P001.0481;01247 P001.0572;01625 P002.0684;02158 P001.0532;02366 P002.0685;02622 P001.057\
    3;02926 P001.0528;03223 P001.0534;03469 P001.0530"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00405 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-281589) 33554432, degreeTerms% "00405 1;00406 \
    -1;01837 -1;02634 -1;02425 -1;02938 -1;02622 -1;03223 -1;02926 -1;03469 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00406 P001.0481;01837 P001.0537;02425 P001.0577;02622 P001.0573;02926 P001.0528;02634 P001.053\
    6;02938 P001.0570;03223 P001.0534;03469 P001.0530"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01248 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1972345) 67108864, degreeTerms% "01248 1;0\
    1252 -1;04067 -1;04312 -1;05394 -1;05952 -1;05650 -1;06619 -1;08471 -1;09081 -1;06141 -1;0\
    6555 -1;08766 -1;09006 -1;09712 -1;10252 -1;10724 -1;10921 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01252 P002.0680;04067 P002.0681;04312 P002.0653;05394 P002.0669;05952 P002.0655;06141 P002.067\
    7;06555 P002.0657;08766 P002.0671;09006 P005.1687;05650 P002.0682;06619 P002.0661;08471 P002.0\
    673;09081 P002.0663;09712 P002.0679;10252 P002.0665;10724 P002.0675;10921 P002.0667"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01248 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-2616621) 67108864, degreeTerms% "01248 1;0\
    1257 -1;04028 -1;04312 -1;05344 -1;05952 -1;06168 -1;06619 -1;08872 -1;09081 -1;05621 -1;0\
    6555 -1;08422 -1;09006 -1;09671 -1;10252 -1;10688 -1;10921 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01257 P002.0680;04028 P002.0652;04312 P002.0653;05344 P002.0654;05952 P002.0655;05621 P002.065\
    6;06555 P002.0657;08422 P005.1688;09006 P005.1687;06168 P002.0660;06619 P002.0661;08872 P002.0\
    662;09081 P002.0663;09671 P002.0664;10252 P002.0665;10688 P002.0666;10921 P002.0667"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01248 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (477635) 16777216, degreeTerms% "01248 1;01251 -\
    1;04929 -1;05394 -1;05344 -1;05952 -1;08319 -1;08471 -1;08872 -1;09081 -1;08277 -1;08766 -1;08\
    422 -1;09006 -1;10403 -1;10724 -1;10688 -1;10921 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01251 P002.0680;04929 P002.0688;05344 P002.0654;05394 P002.0669;05952 P002.0655;08277 P002.068\
    9;08422 P005.1688;08766 P002.0671;09006 P005.1687;08319 P002.0672;08872 P002.0662;08471 P002.0\
    673;09081 P002.0663;10403 P002.0674;10688 P002.0666;10724 P002.0675;10921 P002.0667"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02448
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02464


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01248 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (1426385) 67108864, degreeTerms% "01248 1;01249 -\
    1;05177 -1;05650 -1;06168 -1;06619 -1;08319 -1;08471 -1;08872 -1;09081 -1;09539 -1;09712 -1;09\
    671 -1;10252 -1;10403 -1;10724 -1;10688 -1;10921 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01249 P002.0680;05177 P002.0683;06168 P002.0660;05650 P002.0682;06619 P002.0661;08319 P002.067\
    2;08872 P002.0662;08471 P002.0673;09081 P002.0663;09539 P002.0678;09671 P002.0664;09712 P002.0\
    679;10252 P002.0665;10403 P002.0674;10688 P002.0666;10724 P002.0675;10921 P002.0667"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01248 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2072153) 33554432, degreeTerms% "01248 1;01250 \
    -1;05147 -1;06141 -1;05621 -1;06555 -1;08277 -1;08766 -1;08422 -1;09006 -1;09539 -1;09712 -1;0\
    9671 -1;10252 -1;10403 -1;10724 -1;10688 -1;10921 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01250 P002.0680;05147 P002.0676;05621 P002.0656;06141 P002.0677;06555 P002.0657;08277 P002.068\
    9;08422 P005.1688;08766 P002.0671;09006 P005.1687;09539 P002.0678;09671 P002.0664;09712 P002.0\
    679;10252 P002.0665;10403 P002.0674;10688 P002.0666;10724 P002.0675;10921 P002.0667"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04062 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2483971) 67108864, degreeTerms% "04062 1;04067 \
    -1;15990 -1;16064 -1;16330 -1;16507 -1;16370 -1;16610 -1;17718 -1;17849 -1;16770 -2;17011 -2;1\
    8194 -2;18606 -2;18271 -2;18703 -2;19197 -2;19725 -2;19417 -1;19487 -1;20102 -1;20413 -1;2020\
    2 -1;20461 -1;20549 -1;20655 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04067 P002.0652;15990 P005.1612;16064 P005.1613;16330 P005.1614;16507 P005.1615;16370 P005.161\
    6;16610 P005.1617;17718 P005.1618;17849 P005.1619;16770 P005.1620;17011 P005.1621;18194 P005.1\
    622;18606 P005.1623;18271 P005.1624;18703 P005.1625;19197 P005.1626;19725 P005.1627;16770 P005\
    .1628;17011 P005.1629;18194 P005.1630;18606 P005.1631;18271 P005.1632;18703 P005.1633;19197 P0\
    05.1634;19725 P005.1635;19417 P005.1636;19487 P005.1637;20102 P005.1638;20413 P005.1639;20202 \
    P005.1640;20461 P005.1641;20549 P005.1642;20655 P005.1643"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.DegreeTransfer.Extensions.x4Mask123At0
      witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04062 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1210327) 33554432, degreeTerms% "04062 1;04066 \
    -1;16029 -1;16064 -1;16463 -1;16507 -1;16543 -1;16610 -1;17817 -1;17849 -1;16929 -2;17011 -2;1\
    8506 -2;18606 -2;18668 -2;18703 -2;19659 -2;19725 -2;19004 -1;19487 -1;20384 -1;20413 -1;2043\
    4 -1;20461 -1;20597 -1;20655 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04066 P002.0652;16029 P005.1676;16064 P005.1613;16463 P005.1645;16507 P005.1615;16543 P005.164\
    6;16610 P005.1617;17817 P005.1647;17849 P005.1619;16929 P005.1677;17011 P005.1621;18506 P005.1\
    649;18606 P005.1623;18668 P005.1650;18703 P005.1625;19659 P005.1651;19725 P005.1627;16929 P005\
    .1678;17011 P005.1629;18506 P005.1653;18606 P005.1631;18668 P005.1654;18703 P005.1633;19659 P0\
    05.1655;19725 P005.1635;19004 P005.1656;19487 P005.1637;20384 P005.1657;20413 P005.1639;20434 \
    P005.1658;20461 P005.1641;20597 P005.1659;20655 P005.1643"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.DegreeTransfer.Extensions.x4Mask123At1
      witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04062 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (1198101) 67108864, degreeTerms% "04062 1;04065 -\
    1;16242 -1;16330 -1;16463 -1;16507 -1;17694 -1;17718 -1;17817 -1;17849 -1;18113 -2;18194 -2;18\
    506 -2;18606 -2;19142 -2;19197 -2;19659 -2;19725 -2;20063 -1;20102 -1;20384 -1;20413 -1;20501 \
    -1;20549 -1;20597 -1;20655 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04065 P002.0652;16242 P005.1660;16330 P005.1614;16463 P005.1645;16507 P005.1615;17694 P005.166\
    1;17718 P005.1618;17817 P005.1647;17849 P005.1619;18113 P005.1662;18194 P005.1622;18506 P005.1\
    649;18606 P005.1623;19142 P005.1663;19197 P005.1626;19659 P005.1651;19725 P005.1627;18113 P005\
    .1664;18194 P005.1630;18506 P005.1653;18606 P005.1631;19142 P005.1665;19197 P005.1634;19659 P0\
    05.1655;19725 P005.1635;20063 P005.1666;20102 P005.1638;20384 P005.1657;20413 P005.1639;20501 \
    P005.1667;20549 P005.1642;20597 P005.1659;20655 P005.1643"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.DegreeTransfer.Extensions.x4Mask123At2
      witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04062 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (107447) 4194304, degreeTerms% "04062 1;0406\
    4 -1;16298 -1;16370 -1;16543 -1;16610 -1;17694 -1;17718 -1;17817 -1;17849 -1;18242 -2;1827\
    1 -2;18668 -2;18703 -2;19142 -2;19197 -2;19659 -2;19725 -2;20163 -1;20202 -1;20434 -1;2046\
    1 -1;20501 -1;20549 -1;20597 -1;20655 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04064 P002.0652;16298 P005.1668;16370 P005.1616;16543 P005.1646;16610 P005.1617;17694 P005.166\
    1;17718 P005.1618;17817 P005.1647;17849 P005.1619;18242 P005.1669;18271 P005.1624;18668 P005.1\
    650;18703 P005.1625;19142 P005.1663;19197 P005.1626;19659 P005.1651;19725 P005.1627;18242 P005\
    .1670;18271 P005.1632;18668 P005.1654;18703 P005.1633;19142 P005.1665;19197 P005.1634;19659 P0\
    05.1655;19725 P005.1635;20163 P005.1671;20202 P005.1640;20434 P005.1658;20461 P005.1641;20501 \
    P005.1667;20549 P005.1642;20597 P005.1659;20655 P005.1643"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.DegreeTransfer.Extensions.x4Mask123At3
      witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04062 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (2458987) 67108864, degreeTerms% "04062 1;04063 -\
    1;16719 -1;16770 -1;16929 -1;17011 -1;18113 -1;18194 -1;18506 -1;18606 -1;18242 -1;18271 -1;18\
    668 -1;18703 -1;19142 -1;19197 -1;19659 -1;19725 -1;18949 -1;19417 -1;19004 -1;19487 -1;20063 \
    -1;20102 -1;20384 -1;20413 -1;20163 -1;20202 -1;20434 -1;20461 -1;20501 -1;20549 -1;20597 -1;2\
    0655 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04063 P005.1672;16719 P005.1673;16770 P005.1620;16929 P005.1677;17011 P005.1621;18113 P005.166\
    2;18194 P005.1622;18506 P005.1649;18606 P005.1623;18242 P005.1669;18271 P005.1624;18668 P005.1\
    650;18703 P005.1625;19142 P005.1663;19197 P005.1626;19659 P005.1651;19725 P005.1627;18949 P005\
    .1674;19417 P005.1636;19004 P005.1656;19487 P005.1637;20063 P005.1666;20102 P005.1638;20384 P0\
    05.1657;20413 P005.1639;20163 P005.1671;20202 P005.1640;20434 P005.1658;20461 P005.1641;20501 \
    P005.1667;20549 P005.1642;20597 P005.1659;20655 P005.1643"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.DegreeTransfer.Extensions.x4Mask123At4
      witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (2458987) 67108864, degreeTerms% "04062 1;04063 -\
    1;16719 -1;16770 -1;16929 -1;17011 -1;18113 -1;18194 -1;18506 -1;18606 -1;18242 -1;18271 -1;18\
    668 -1;18703 -1;19142 -1;19197 -1;19659 -1;19725 -1;18949 -1;19417 -1;19004 -1;19487 -1;20063 \
    -1;20102 -1;20384 -1;20413 -1;20163 -1;20202 -1;20434 -1;20461 -1;20501 -1;20549 -1;20597 -1;2\
    0655 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00477 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (198373) 8388608, degreeTerms% "00477 1;00479 -1;\
    01292 -1;01709 -1;02563 -1;03109 -1;02640 -1;03233 -1;03098 -1;03608 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00479 P002.0695;01292 P002.0696;02563 P002.0697;02640 P002.0698;03098 P002.0699;01709 P002.070\
    0;03109 P002.0701;03233 P002.0702;03608 P002.0703"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00477 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (104817) 33554432, degreeTerms% "00477 1;0047\
    8 -1;01423 -1;01709 -1;02625 -1;03109 -1;02777 -1;03233 -1;03220 -1;03608 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00478 P002.0695;01423 P002.0704;02625 P002.0705;02777 P002.0706;03220 P002.0707;01709 P002.070\
    0;03109 P002.0701;03233 P002.0702;03608 P002.0703"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00477 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (1486743) 33554432, degreeTerms% "00477 1;00488 \
    -1;01281 -1;02563 -1;02625 -1;03109 -1;01700 -1;03098 -1;03220 -1;03608 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00488 P002.0695;01281 P002.0708;01700 P002.0709;02563 P002.0697;03098 P002.0699;02625 P002.070\
    5;03220 P002.0707;03109 P002.0701;03608 P002.0703"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00477 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-8489167) 67108864, degreeTerms% "00477 1;0048\
    4 -1;01418 -1;02640 -1;02777 -1;03233 -1;01700 -1;03098 -1;03220 -1;03608 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00484 P002.0695;01418 P002.0710;01700 P002.0709;02640 P002.0698;03098 P002.0699;02777 P002.070\
    6;03220 P002.0707;03233 P002.0702;03608 P002.0703"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01287 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1280051) 67108864, degreeTerms% "01287 1;0\
    1292 -1;04073 -1;04323 -1;05496 -1;06661 -1;05545 -1;06715 -1;08343 -1;09223 -1;07251 -1;0\
    7787 -1;09861 -1;10480 -1;09910 -1;10536 -1;11001 -1;11426 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01292 P002.0708;04073 P002.0711;04323 P002.0712;05496 P002.0713;06661 P002.0714;05545 P002.071\
    5;06715 P002.0716;08343 P002.0717;09223 P002.0718;07251 P002.0719;07787 P002.0720;09861 P002.0\
    721;10480 P002.0722;09910 P002.0723;10536 P002.0724;11001 P002.0725;11426 P002.0726"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01287 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-2739853) 33554432, degreeTerms% "01287 1;0\
    1291 -1;04215 -1;04323 -1;06213 -1;06661 -1;06262 -1;06715 -1;09093 -1;09223 -1;07600 -1;0\
    7787 -1;10280 -1;10480 -1;10313 -1;10536 -1;11201 -1;11426 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01291 P002.0708;04215 P002.0727;04323 P002.0712;06213 P002.0728;06661 P002.0714;06262 P002.072\
    9;06715 P002.0716;09093 P002.0730;09223 P002.0718;07600 P002.0731;07787 P002.0720;10280 P002.0\
    732;10480 P002.0722;10313 P002.0733;10536 P002.0724;11201 P002.0734;11426 P002.0726"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01287 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (1837339) 67108864, degreeTerms% "01287 1;01290 \
    -1;04993 -1;05496 -1;06213 -1;06661 -1;07410 -1;08343 -1;09093 -1;09223 -1;09746 -1;09861 -1;1\
    0280 -1;10480 -1;10932 -1;11001 -1;11201 -1;11426 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01290 P002.0708;04993 P002.0751;05496 P002.0713;06213 P002.0728;06661 P002.0714;07410 P002.073\
    6;08343 P002.0717;09093 P002.0730;09223 P002.0718;09746 P002.0737;09861 P002.0721;10280 P002.0\
    732;10480 P002.0722;10932 P002.0738;11001 P002.0725;11201 P002.0734;11426 P002.0726"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01287 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (1532215) 33554432, degreeTerms% "01287 1;01289 \
    -1;05018 -1;05545 -1;06262 -1;06715 -1;07410 -1;08343 -1;09093 -1;09223 -1;09764 -1;09910 -1;1\
    0313 -1;10536 -1;10932 -1;11001 -1;11201 -1;11426 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01289 P002.0708;05018 P002.0739;05545 P002.0715;06262 P002.0729;06715 P002.0716;07410 P002.073\
    6;08343 P002.0717;09093 P002.0730;09223 P002.0718;09764 P002.0740;09910 P002.0723;10313 P002.0\
    733;10536 P002.0724;10932 P002.0738;11001 P002.0725;11201 P002.0734;11426 P002.0726"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02464
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02480


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01287 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1120619) 16777216, degreeTerms% "01287 1;01288 \
    -1;07043 -1;07251 -1;07600 -1;07787 -1;09746 -1;09861 -1;10280 -1;10480 -1;09764 -1;09910 -1;1\
    0313 -1;10536 -1;10932 -1;11001 -1;11201 -1;11426 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01288 P002.0708;07043 P002.0741;07251 P002.0719;07600 P002.0731;07787 P002.0720;09746 P002.073\
    7;09861 P002.0721;10280 P002.0732;10480 P002.0722;09764 P002.0740;09910 P002.0723;10313 P002.0\
    733;10536 P002.0724;10932 P002.0738;11001 P002.0725;11201 P002.0734;11426 P002.0726"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04068 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1723083) 67108864, degreeTerms% "04068 1;04073 \
    -1;15991 -1;16065 -1;16347 -1;16616 -1;16354 -1;16624 -1;17698 -1;17873 -1;16821 -2;17179 -2;1\
    8307 -2;18746 -2;18315 -2;18755 -2;19232 -2;19768 -2;19909 -1;19958 -1;20244 -1;20511 -1;2025\
    1 -1;20519 -1;20675 -1;20747 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04073 P002.0711;15991 P005.1691;16065 P005.1692;16347 P005.1693;16616 P005.1694;16354 P005.169\
    5;16624 P005.1696;17698 P005.1697;17873 P005.1698;16821 P005.1699;17179 P005.1700;18307 P005.1\
    701;18746 P005.1702;18315 P005.1703;18755 P005.1704;19232 P005.1705;19768 P005.1706;16821 P005\
    .1707;17179 P005.1708;18307 P005.1709;18746 P005.1710;18315 P005.1711;18755 P005.1712;19232 P0\
    05.1713;19768 P005.1714;19909 P005.1715;19958 P005.1716;20244 P005.1717;20511 P005.1718;20251 \
    P005.1719;20519 P005.1720;20675 P005.1721;20747 P005.1722"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.DegreeTransfer.Extensions.x4Mask126At0
      witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04068 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (1936033) 67108864, degreeTerms% "04068 1;04072 -\
    1;16032 -1;16065 -1;16550 -1;16616 -1;16557 -1;16624 -1;17851 -1;17873 -1;17117 -2;17179 -2;18\
    709 -2;18746 -2;18715 -2;18755 -2;19726 -2;19768 -2;19940 -1;19958 -1;20463 -1;20511 -1;20471 \
    -1;20519 -1;20710 -1;20747 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04072 P002.0711;16032 P005.1723;16065 P005.1692;16550 P005.1724;16616 P005.1694;16557 P005.172\
    5;16624 P005.1696;17851 P005.1726;17873 P005.1698;17117 P005.1727;17179 P005.1700;18709 P005.1\
    728;18746 P005.1702;18715 P005.1729;18755 P005.1704;19726 P005.1730;19768 P005.1706;17117 P005\
    .1731;17179 P005.1708;18709 P005.1732;18746 P005.1710;18715 P005.1733;18755 P005.1712;19726 P0\
    05.1734;19768 P005.1714;19940 P005.1735;19958 P005.1716;20463 P005.1736;20511 P005.1718;20471 \
    P005.1737;20519 P005.1720;20710 P005.1738;20747 P005.1722"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.DegreeTransfer.Extensions.x4Mask126At1
      witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04068 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-2964403) 33554432, degreeTerms% "04068 1;04071 \
    -1;16260 -1;16347 -1;16550 -1;16616 -1;17667 -1;17698 -1;17851 -1;17873 -1;18277 -2;18307 -2;1\
    8709 -2;18746 -2;19198 -2;19232 -2;19726 -2;19768 -2;20205 -1;20244 -1;20463 -1;20511 -1;2065\
    6 -1;20675 -1;20710 -1;20747 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04071 P002.0711;16260 P005.1739;16347 P005.1693;16550 P005.1724;16616 P005.1694;17667 P005.174\
    0;17698 P005.1697;17851 P005.1726;17873 P005.1698;18277 P005.1741;18307 P005.1701;18709 P005.1\
    728;18746 P005.1702;19198 P005.1742;19232 P005.1705;19726 P005.1730;19768 P005.1706;18277 P005\
    .1743;18307 P005.1709;18709 P005.1732;18746 P005.1710;19198 P005.1744;19232 P005.1713;19726 P0\
    05.1734;19768 P005.1714;20205 P005.1745;20244 P005.1717;20463 P005.1736;20511 P005.1718;20656 \
    P005.1746;20675 P005.1721;20710 P005.1738;20747 P005.1722"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.DegreeTransfer.Extensions.x4Mask126At2
      witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04068 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-707345) 67108864, degreeTerms% "04068 1;04070 -\
    1;16266 -1;16354 -1;16557 -1;16624 -1;17667 -1;17698 -1;17851 -1;17873 -1;18282 -2;18315 -2;18\
    715 -2;18755 -2;19198 -2;19232 -2;19726 -2;19768 -2;20212 -1;20251 -1;20471 -1;20519 -1;20656 \
    -1;20675 -1;20710 -1;20747 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04070 P002.0711;16266 P005.1747;16354 P005.1695;16557 P005.1725;16624 P005.1696;17667 P005.174\
    0;17698 P005.1697;17851 P005.1726;17873 P005.1698;18282 P005.1748;18315 P005.1703;18715 P005.1\
    729;18755 P005.1704;19198 P005.1742;19232 P005.1705;19726 P005.1730;19768 P005.1706;18282 P005\
    .1749;18315 P005.1711;18715 P005.1733;18755 P005.1712;19198 P005.1744;19232 P005.1713;19726 P0\
    05.1734;19768 P005.1714;20212 P005.1750;20251 P005.1719;20471 P005.1737;20519 P005.1720;20656 \
    P005.1746;20675 P005.1721;20710 P005.1738;20747 P005.1722"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.DegreeTransfer.Extensions.x4Mask126At3
      witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04068 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-248727) 67108864, degreeTerms% "04068 1;04069 -\
    1;16778 -1;16821 -1;17117 -1;17179 -1;18277 -1;18307 -1;18709 -1;18746 -1;18282 -1;18315 -1;18\
    715 -1;18755 -1;19198 -1;19232 -1;19726 -1;19768 -1;19895 -1;19909 -1;19940 -1;19958 -1;20205 \
    -1;20244 -1;20463 -1;20511 -1;20212 -1;20251 -1;20471 -1;20519 -1;20656 -1;20675 -1;20710 -1;2\
    0747 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04069 P005.1751;16778 P005.1752;16821 P005.1699;17117 P005.1727;17179 P005.1700;18277 P005.174\
    1;18307 P005.1701;18709 P005.1728;18746 P005.1702;18282 P005.1748;18315 P005.1703;18715 P005.1\
    729;18755 P005.1704;19198 P005.1742;19232 P005.1705;19726 P005.1730;19768 P005.1706;19895 P005\
    .1753;19909 P005.1715;19940 P005.1735;19958 P005.1716;20205 P005.1745;20244 P005.1717;20463 P0\
    05.1736;20511 P005.1718;20212 P005.1750;20251 P005.1719;20471 P005.1737;20519 P005.1720;20656 \
    P005.1746;20675 P005.1721;20710 P005.1738;20747 P005.1722"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.DegreeTransfer.Extensions.x4Mask126At4
      witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-248727) 67108864, degreeTerms% "04068 1;04069 -\
    1;16778 -1;16821 -1;17117 -1;17179 -1;18277 -1;18307 -1;18709 -1;18746 -1;18282 -1;18315 -1;18\
    715 -1;18755 -1;19198 -1;19232 -1;19726 -1;19768 -1;19895 -1;19909 -1;19940 -1;19958 -1;20205 \
    -1;20244 -1;20463 -1;20511 -1;20212 -1;20251 -1;20471 -1;20519 -1;20656 -1;20675 -1;20710 -1;2\
    0747 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00509 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1167239) 16777216, degreeTerms% "00509 1;00512 \
    -1;01308 -1;01725 -1;02585 -2;03146 -2;03156 -1;03626 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00512 P002.0695;01308 P002.0708;01725 P002.0709;02585 P002.0697;03146 P002.0699;02585 P002.070\
    5;03146 P002.0707;03156 P002.0701;03626 P002.0703"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00509 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-3772365) 67108864, degreeTerms% "00509 1;00511 \
    -1;01440 -1;01725 -1;02701 -2;03146 -2;03236 -1;03626 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00511 P002.0695;01440 P002.0710;01725 P002.0709;02701 P002.0698;03146 P002.0699;02701 P002.074\
    2;03146 P002.0707;03236 P002.0702;03626 P002.0703"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00509 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-2142487) 67108864, degreeTerms% "00509 1;00510 \
    -1;01339 -1;02585 -1;02701 -1;03146 -1;01732 -1;03156 -1;03236 -1;03626 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00510 P002.0743;01339 P002.0696;02585 P002.0697;02701 P002.0698;03146 P002.0699;01732 P002.070\
    0;03156 P002.0701;03236 P002.0702;03626 P002.0703"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-2142487) 67108864, degreeTerms% "00509 1;0051\
    0 -1;01339 -1;02585 -1;02701 -1;03146 -1;01732 -1;03156 -1;03236 -1;03626 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01304 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-162609) 33554432, degreeTerms% "01304 1;01308 \
    -1;04078 -1;04329 -1;05503 -2;06674 -2;08349 -1;09229 -1;07256 -1;07793 -1;09868 -2;10487 -2;1\
    1007 -1;11432 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01308 P002.0708;04078 P002.0711;04329 P002.0712;05503 P002.0713;06674 P002.0714;05503 P002.071\
    5;06674 P002.0716;08349 P002.0717;09229 P002.0718;07256 P002.0719;07793 P002.0720;09868 P002.0\
    721;10487 P002.0722;09868 P002.0723;10487 P002.0724;11007 P002.0725;11432 P002.0726"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01304 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-95051) 2097152, degreeTerms% "01304 1;0130\
    7 -1;04221 -1;04329 -1;06220 -2;06674 -2;09098 -1;09229 -1;07606 -1;07793 -1;10287 -2;1048\
    7 -2;11207 -1;11432 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01307 P002.0708;04221 P002.0727;04329 P002.0712;06220 P002.0728;06674 P002.0714;06220 P002.072\
    9;06674 P002.0716;09098 P002.0730;09229 P002.0718;07606 P002.0731;07793 P002.0720;10287 P002.0\
    744;10487 P002.0722;10287 P002.0733;10487 P002.0724;11207 P002.0734;11432 P002.0726"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01304 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (757289) 67108864, degreeTerms% "01304 1;01306 -\
    1;05000 -1;05503 -1;06220 -1;06674 -1;07423 -1;08349 -1;09098 -1;09229 -1;09753 -1;09868 -1;10\
    287 -1;10487 -1;10938 -1;11007 -1;11207 -1;11432 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01306 P002.0745;05000 P002.0735;05503 P002.0713;06220 P002.0728;06674 P002.0714;07423 P002.073\
    6;08349 P002.0717;09098 P002.0730;09229 P002.0718;09753 P002.0746;09868 P002.0721;10287 P002.0\
    744;10487 P002.0722;10938 P002.0747;11007 P002.0725;11207 P002.0734;11432 P002.0726"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (757289) 67108864, degreeTerms% "01304 1;01306 -\
    1;05000 -1;05503 -1;06220 -1;06674 -1;07423 -1;08349 -1;09098 -1;09229 -1;09753 -1;09868 -1;10\
    287 -1;10487 -1;10938 -1;11007 -1;11207 -1;11432 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01304 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-4258139) 33554432, degreeTerms% "01304 1;0\
    1305 -1;07049 -1;07256 -1;07606 -1;07793 -1;09753 -2;09868 -2;10287 -2;10487 -2;10938 -1;1\
    1007 -1;11207 -1;11432 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01305 P002.0708;07049 P002.0741;07256 P002.0719;07606 P002.0731;07793 P002.0720;09753 P002.074\
    6;09868 P002.0721;10287 P002.0744;10487 P002.0722;09753 P002.0740;09868 P002.0723;10287 P002.0\
    733;10487 P002.0724;10938 P002.0747;11007 P002.0725;11207 P002.0734;11432 P002.0726"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02480
end
end

/- ENReplay.Batches.Degree.B0039 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows02496


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04074 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-799428602435510126895125864253861827)
    13856374333745918986868891555570122752, degreeTerms%
    "04074 1;04078 -1;15992 -1;16066 -1;16348 -2;16618 -2;17699 -1;17874 -1;16822 -2;17180 -2;1830\
    8 -4;18747 -4;19233 -2;19769 -2;19910 -1;19959 -1;20245 -2;20512 -2;20676 -1;20748 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04078 P002.0711;15992 P005.1691;16066 P005.1692;16348 P005.1693;16618 P005.1694;16348 P005.169\
    5;16618 P005.1696;17699 P005.1697;17874 P005.1698;16822 P005.1699;17180 P005.1700;18308 P005.1\
    701;18747 P005.1702;18308 P005.1703;18747 P005.1704;19233 P005.1705;19769 P005.1706;16822 P005\
    .1707;17180 P005.1708;18308 P005.1709;18747 P005.1710;18308 P005.1711;18747 P005.1712;19233 P0\
    05.1713;19769 P005.1714;19910 P005.1715;19959 P005.1716;20245 P005.1717;20512 P005.1718;20245 \
    P005.1719;20512 P005.1720;20676 P005.1721;20748 P005.1722"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.DegreeTransfer.Extensions.x4Mask126At0
      witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04074 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (622159) 33554432, degreeTerms% "04074 1;0407\
    7 -1;16033 -1;16066 -1;16551 -2;16618 -2;17852 -1;17874 -1;17118 -2;17180 -2;18710 -4;1874\
    7 -4;19727 -2;19769 -2;19941 -1;19959 -1;20464 -2;20512 -2;20711 -1;20748 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04077 P002.0711;16033 P005.1723;16066 P005.1692;16551 P005.1724;16618 P005.1694;16551 P005.172\
    5;16618 P005.1696;17852 P005.1726;17874 P005.1698;17118 P005.1727;17180 P005.1700;18710 P005.1\
    754;18747 P005.1702;18710 P005.1729;18747 P005.1704;19727 P005.1730;19769 P005.1706;17118 P005\
    .1731;17180 P005.1708;18710 P005.1755;18747 P005.1710;18710 P005.1733;18747 P005.1712;19727 P0\
    05.1734;19769 P005.1714;19941 P005.1735;19959 P005.1716;20464 P005.1736;20512 P005.1718;20464 \
    P005.1737;20512 P005.1720;20711 P005.1738;20748 P005.1722"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.DegreeTransfer.Extensions.x4Mask126At1
      witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04074 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-35307891404106556524440558514157475)
    1154697861145493248905740962964176896, degreeTerms%
    "04074 1;04076 -1;16261 -1;16348 -1;16551 -1;16618 -1;17668 -1;17699 -1;17852 -1;17874 -1;\
      18278 -2;18308 -2;18710 -2;18747 -2;19199 -2;19233 -2;19727 -2;19769 -2;20206 -1;20245 -\
      1;20464 -1;20512 -1;20657 -1;20676 -1;20711 -1;20748 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04076 P005.1756;16261 P005.1739;16348 P005.1693;16551 P005.1724;16618 P005.1694;17668 P005.174\
    0;17699 P005.1697;17852 P005.1726;17874 P005.1698;18278 P005.1757;18308 P005.1701;18710 P005.1\
    754;18747 P005.1702;19199 P005.1742;19233 P005.1705;19727 P005.1730;19769 P005.1706;18278 P005\
    .1758;18308 P005.1709;18710 P005.1755;18747 P005.1710;19199 P005.1744;19233 P005.1713;19727 P0\
    05.1734;19769 P005.1714;20206 P005.1745;20245 P005.1717;20464 P005.1736;20512 P005.1718;20657 \
    P005.1746;20676 P005.1721;20711 P005.1738;20748 P005.1722"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.DegreeTransfer.Extensions.x4Mask126At2
      witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-513007) 16777216, degreeTerms% "04074 1;04076 -\
    1;16261 -1;16348 -1;16551 -1;16618 -1;17668 -1;17699 -1;17852 -1;17874 -1;18278 -2;18308 -2;18\
    710 -2;18747 -2;19199 -2;19233 -2;19727 -2;19769 -2;20206 -1;20245 -1;20464 -1;20512 -1;20657 \
    -1;20676 -1;20711 -1;20748 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04074 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (5698696860199510223446241219997821)
    494870511919497106673888984127504384, degreeTerms%
    "04074 1;04075 -1;16779 -1;16822 -1;17118 -1;17180 -1;18278 -2;18308 -2;18710 -2;18747 -2;\
      19199 -1;19233 -1;19727 -1;19769 -1;19896 -1;19910 -1;19941 -1;19959 -1;20206 -2;20245 -\
      2;20464 -2;20512 -2;20657 -1;20676 -1;20711 -1;20748 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04075 P005.1751;16779 P005.1752;16822 P005.1699;17118 P005.1727;17180 P005.1700;18278 P005.175\
    7;18308 P005.1701;18710 P005.1754;18747 P005.1702;18278 P005.1748;18308 P005.1703;18710 P005.1\
    729;18747 P005.1704;19199 P005.1742;19233 P005.1705;19727 P005.1730;19769 P005.1706;19896 P005\
    .1753;19910 P005.1715;19941 P005.1735;19959 P005.1716;20206 P005.1745;20245 P005.1717;20464 P0\
    05.1736;20512 P005.1718;20206 P005.1750;20245 P005.1719;20464 P005.1737;20512 P005.1720;20657 \
    P005.1746;20676 P005.1721;20711 P005.1738;20748 P005.1722"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.DegreeTransfer.Extensions.x4Mask126At4
      witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (386397) 33554432, degreeTerms% "04074 1;0407\
    5 -1;16779 -1;16822 -1;17118 -1;17180 -1;18278 -2;18308 -2;18710 -2;18747 -2;19199 -1;1923\
    3 -1;19727 -1;19769 -1;19896 -1;19910 -1;19941 -1;19959 -1;20206 -2;20245 -2;20464 -2;2051\
    2 -2;20657 -1;20676 -1;20711 -1;20748 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01324 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1324795) 67108864, degreeTerms% "01324 1;01329 \
    -1;04085 -1;04335 -1;05517 -1;06681 -1;05559 -1;06721 -1;08363 -1;09236 -1;07232 -1;07761 -1;0\
    9875 -1;10494 -1;09917 -1;10543 -1;11014 -1;11439 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01329 P002.0708;04085 P002.0711;04335 P002.0712;05517 P002.0713;06681 P002.0714;05559 P002.071\
    5;06721 P002.0716;08363 P002.0717;09236 P002.0718;07232 P002.0719;07761 P002.0720;09875 P002.0\
    721;10494 P002.0722;09917 P002.0723;10543 P002.0724;11014 P002.0725;11439 P002.0726"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01324 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-6697847) 67108864, degreeTerms% "01324 1;01328 \
    -1;04228 -1;04335 -1;06227 -1;06681 -1;06269 -1;06721 -1;09104 -1;09236 -1;07576 -1;07761 -1;1\
    0287 -1;10494 -1;10318 -1;10543 -1;11214 -1;11439 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01328 P002.0708;04228 P002.0727;04335 P002.0712;06227 P002.0728;06681 P002.0714;06269 P002.072\
    9;06721 P002.0716;09104 P002.0730;09236 P002.0718;07576 P002.0731;07761 P002.0720;10287 P002.0\
    732;10494 P002.0722;10318 P002.0748;10543 P002.0724;11214 P002.0734;11439 P002.0726"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01324 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-2873793) 67108864, degreeTerms% "01324 1;01327 \
    -1;05007 -1;05517 -1;06227 -1;06681 -1;07435 -1;08363 -1;09104 -1;09236 -1;09753 -1;09875 -1;1\
    0287 -1;10494 -1;10945 -1;11014 -1;11214 -1;11439 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01327 P002.0708;05007 P002.0735;05517 P002.0713;06227 P002.0728;06681 P002.0714;07435 P002.073\
    6;08363 P002.0717;09104 P002.0730;09236 P002.0718;09753 P002.0749;09875 P002.0721;10287 P002.0\
    732;10494 P002.0722;10945 P002.0747;11014 P002.0725;11214 P002.0734;11439 P002.0726"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01324 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-990851) 33554432, degreeTerms% "01324 1;01326 -\
    1;05025 -1;05559 -1;06269 -1;06721 -1;07435 -1;08363 -1;09104 -1;09236 -1;09769 -1;09917 -1;10\
    318 -1;10543 -1;10945 -1;11014 -1;11214 -1;11439 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01326 P002.0708;05025 P002.0739;05559 P002.0715;06269 P002.0729;06721 P002.0716;07435 P002.073\
    6;08363 P002.0717;09104 P002.0730;09236 P002.0718;09769 P002.0750;09917 P002.0723;10318 P002.0\
    748;10543 P002.0724;10945 P002.0747;11014 P002.0725;11214 P002.0734;11439 P002.0726"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01324 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-13856399) 67108864, degreeTerms% "01324 1;\
    01325 -1;07023 -1;07232 -1;07576 -1;07761 -1;09753 -1;09875 -1;10287 -1;10494 -1;09769 -1;\
    09917 -1;10318 -1;10543 -1;10945 -1;11014 -1;11214 -1;11439 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01325 P002.0708;07023 P002.0741;07232 P002.0719;07576 P002.0731;07761 P002.0720;09753 P002.074\
    9;09875 P002.0721;10287 P002.0732;10494 P002.0722;09769 P002.0750;09917 P002.0723;10318 P002.0\
    748;10543 P002.0724;10945 P002.0747;11014 P002.0725;11214 P002.0734;11439 P002.0726"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04079 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-515581) 4194304, degreeTerms% "04079 1;04085 -\
    1;15993 -1;16067 -1;16350 -1;16619 -1;16356 -1;16625 -1;17701 -1;17875 -1;16817 -1;17174 -1;18\
    309 -1;18748 -1;18316 -1;18756 -1;19234 -1;19770 -1;16823 -1;17181 -1;18310 -1;18749 -1;18317 \
    -1;18757 -1;19235 -1;19771 -1;19911 -1;19960 -1;20246 -1;20513 -1;20252 -1;20520 -1;20677 -1;2\
    0749 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04085 P002.0711;15993 P005.1691;16067 P005.1692;16350 P005.1693;16619 P005.1694;16356 P005.169\
    5;16625 P005.1696;17701 P005.1697;17875 P005.1698;16817 P005.1699;17174 P005.1700;18309 P005.1\
    701;18748 P005.1702;18316 P005.1703;18756 P005.1704;19234 P005.1705;19770 P005.1706;16823 P005\
    .1707;17181 P005.1708;18310 P005.1709;18749 P005.1710;18317 P005.1711;18757 P005.1712;19235 P0\
    05.1713;19771 P005.1714;19911 P005.1715;19960 P005.1716;20246 P005.1717;20513 P005.1718;20252 \
    P005.1719;20520 P005.1720;20677 P005.1721;20749 P005.1722"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.DegreeTransfer.Extensions.x4Mask126At0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04079 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (1279470691038922411996194911755829083)
    13856374333745918986868891555570122752, degreeTerms%
    "04079 1;04084 -1;16034 -1;16067 -1;16552 -1;16619 -1;16558 -1;16625 -1;17853 -1;17875 -1;\
      17112 -1;17174 -1;18710 -1;18748 -1;18716 -1;18756 -1;19728 -1;19770 -1;17119 -1;17181 -\
      1;18711 -1;18749 -1;18717 -1;18757 -1;19729 -1;19771 -1;19942 -1;19960 -1;20465 -1;2051\
      3 -1;20472 -1;20520 -1;20712 -1;20749 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04084 P002.0711;16034 P005.1723;16067 P005.1692;16552 P005.1724;16619 P005.1694;16558 P005.172\
    5;16625 P005.1696;17853 P005.1726;17875 P005.1698;17112 P005.1727;17174 P005.1700;18710 P005.1\
    728;18748 P005.1702;18716 P005.1759;18756 P005.1704;19728 P005.1730;19770 P005.1706;17119 P005\
    .1731;17181 P005.1708;18711 P005.1732;18749 P005.1710;18717 P005.1733;18757 P005.1712;19729 P0\
    05.1734;19771 P005.1714;19942 P005.1760;19960 P005.1716;20465 P005.1736;20513 P005.1718;20472 \
    P005.1737;20520 P005.1720;20712 P005.1738;20749 P005.1722"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.DegreeTransfer.Extensions.x4Mask126At1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04079 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-2214917) 33554432, degreeTerms% "04079 1;0\
    4083 -1;16262 -1;16350 -1;16552 -1;16619 -1;17669 -1;17701 -1;17853 -1;17875 -1;18278 -1;1\
    8309 -1;18710 -1;18748 -1;19200 -1;19234 -1;19728 -1;19770 -1;18279 -1;18310 -1;18711 -1;1\
    8749 -1;19201 -1;19235 -1;19729 -1;19771 -1;20207 -1;20246 -1;20465 -1;20513 -1;20658 -1;2\
    0677 -1;20712 -1;20749 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04083 P002.0711;16262 P005.1739;16350 P005.1693;16552 P005.1724;16619 P005.1694;17669 P005.174\
    0;17701 P005.1697;17853 P005.1726;17875 P005.1698;18278 P005.1741;18309 P005.1701;18710 P005.1\
    728;18748 P005.1702;19200 P005.1742;19234 P005.1705;19728 P005.1730;19770 P005.1706;18279 P005\
    .1743;18310 P005.1709;18711 P005.1732;18749 P005.1710;19201 P005.1744;19235 P005.1713;19729 P0\
    05.1734;19771 P005.1714;20207 P005.1745;20246 P005.1717;20465 P005.1736;20513 P005.1718;20658 \
    P005.1746;20677 P005.1721;20712 P005.1738;20749 P005.1722"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.DegreeTransfer.Extensions.x4Mask126At2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04079 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-3683811) 67108864, degreeTerms% "04079 1;0\
    4082 -1;16267 -1;16356 -1;16558 -1;16625 -1;17669 -1;17701 -1;17853 -1;17875 -1;18283 -1;1\
    8316 -1;18716 -1;18756 -1;19200 -1;19234 -1;19728 -1;19770 -1;18284 -1;18317 -1;18717 -1;1\
    8757 -1;19201 -1;19235 -1;19729 -1;19771 -1;20213 -1;20252 -1;20472 -1;20520 -1;20658 -1;2\
    0677 -1;20712 -1;20749 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04082 P002.0711;16267 P005.1747;16356 P005.1695;16558 P005.1725;16625 P005.1696;17669 P005.174\
    0;17701 P005.1697;17853 P005.1726;17875 P005.1698;18283 P005.1761;18316 P005.1703;18716 P005.1\
    759;18756 P005.1704;19200 P005.1742;19234 P005.1705;19728 P005.1730;19770 P005.1706;18284 P005\
    .1749;18317 P005.1711;18717 P005.1733;18757 P005.1712;19201 P005.1744;19235 P005.1713;19729 P0\
    05.1734;19771 P005.1714;20213 P005.1750;20252 P005.1719;20472 P005.1737;20520 P005.1720;20658 \
    P005.1746;20677 P005.1721;20712 P005.1738;20749 P005.1722"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.DegreeTransfer.Extensions.x4Mask126At3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04079 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-501839688827462412001212309565095203)
    13856374333745918986868891555570122752, degreeTerms%
    "04079 1;04081 -1;16774 -1;16817 -1;17112 -1;17174 -1;18278 -1;18309 -1;18710 -1;18748 -1;\
      18283 -1;18316 -1;18716 -1;18756 -1;19200 -1;19234 -1;19728 -1;19770 -1;19897 -1;19911 -\
      1;19942 -1;19960 -1;20207 -1;20246 -1;20465 -1;20513 -1;20213 -1;20252 -1;20472 -1;2052\
      0 -1;20658 -1;20677 -1;20712 -1;20749 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04081 P002.0711;16774 P005.1752;16817 P005.1699;17112 P005.1727;17174 P005.1700;18278 P005.174\
    1;18309 P005.1701;18710 P005.1728;18748 P005.1702;18283 P005.1761;18316 P005.1703;18716 P005.1\
    759;18756 P005.1704;19200 P005.1742;19234 P005.1705;19728 P005.1730;19770 P005.1706;19897 P005\
    .1762;19911 P005.1715;19942 P005.1760;19960 P005.1716;20207 P005.1745;20246 P005.1717;20465 P0\
    05.1736;20513 P005.1718;20213 P005.1750;20252 P005.1719;20472 P005.1737;20520 P005.1720;20658 \
    P005.1746;20677 P005.1721;20712 P005.1738;20749 P005.1722"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.DegreeTransfer.Extensions.x4Mask126At4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02496
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02512


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04079 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (539151) 8388608, degreeTerms% "04079 1;0408\
    0 -1;16780 -1;16823 -1;17119 -1;17181 -1;18279 -1;18310 -1;18711 -1;18749 -1;18284 -1;1831\
    7 -1;18717 -1;18757 -1;19201 -1;19235 -1;19729 -1;19771 -1;19897 -1;19911 -1;19942 -1;1996\
    0 -1;20207 -1;20246 -1;20465 -1;20513 -1;20213 -1;20252 -1;20472 -1;20520 -1;20658 -1;2067\
    7 -1;20712 -1;20749 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04080 P002.0711;16780 P005.1763;16823 P005.1707;17119 P005.1731;17181 P005.1708;18279 P005.174\
    3;18310 P005.1709;18711 P005.1732;18749 P005.1710;18284 P005.1749;18317 P005.1711;18717 P005.1\
    733;18757 P005.1712;19201 P005.1744;19235 P005.1713;19729 P005.1734;19771 P005.1714;19897 P005\
    .1762;19911 P005.1715;19942 P005.1760;19960 P005.1716;20207 P005.1745;20246 P005.1717;20465 P0\
    05.1736;20513 P005.1718;20213 P005.1750;20252 P005.1719;20472 P005.1737;20520 P005.1720;20658 \
    P005.1746;20677 P005.1721;20712 P005.1738;20749 P005.1722"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.DegreeTransfer.Extensions.x4Mask126At5
      witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00491 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-740857) 67108864, degreeTerms% "00491 1;00492 -\
    1;01350 -1;01736 -1;02579 -1;03161 -1;02716 -1;03244 -1;03135 -1;03618 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00492 P002.0695;01350 P002.0704;02579 P002.0705;02716 P002.0742;03135 P002.0707;01736 P002.070\
    0;03161 P002.0701;03244 P002.0702;03618 P002.0703"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00491 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-439863) 33554432, degreeTerms% "00491 1;00494 -\
    1;01344 -1;01736 -1;02570 -1;03161 -1;02705 -1;03244 -1;03128 -1;03618 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00494 P002.0695;01344 P002.0696;02570 P002.0697;02705 P002.0698;03128 P002.0699;01736 P002.070\
    0;03161 P002.0701;03244 P002.0702;03618 P002.0703"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00491 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (214171) 33554432, degreeTerms% "00491 1;0050\
    4 -1;01298 -1;02579 -1;02570 -1;03161 -1;01715 -1;03135 -1;03128 -1;03618 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00504 P002.0695;01298 P002.0708;01715 P002.0709;02570 P002.0697;03128 P002.0699;02579 P002.070\
    5;03135 P002.0707;03161 P002.0701;03618 P002.0703"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00491 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1674051) 33554432, degreeTerms% "00491 1;00497 \
    -1;01435 -1;02716 -1;02705 -1;03244 -1;01715 -1;03135 -1;03128 -1;03618 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00497 P002.0695;01435 P002.0710;01715 P002.0709;02705 P002.0698;03128 P002.0699;02716 P002.074\
    2;03135 P002.0707;03244 P002.0702;03618 P002.0703"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01345 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-719853) 33554432, degreeTerms% "01345 1;01350 -\
    1;04091 -1;04341 -1;05524 -1;06688 -1;05580 -1;06734 -1;08377 -1;09264 -1;07262 -1;07807 -1;09\
    896 -1;10522 -1;09945 -1;10578 -1;11039 -1;11446 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01350 P002.0708;04091 P002.0711;04341 P002.0712;05524 P002.0713;06688 P002.0714;05580 P002.071\
    5;06734 P002.0716;08377 P002.0717;09264 P002.0718;07262 P002.0719;07807 P002.0720;09896 P002.0\
    721;10522 P002.0722;09945 P002.0723;10578 P002.0724;11039 P002.0725;11446 P002.0726"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01345 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-558775) 8388608, degreeTerms% "01345 1;0134\
    9 -1;04233 -1;04341 -1;06234 -1;06688 -1;06290 -1;06734 -1;09117 -1;09264 -1;07611 -1;0780\
    7 -1;10299 -1;10522 -1;10353 -1;10578 -1;11221 -1;11446 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01349 P002.0708;04233 P002.0760;04341 P002.0712;06234 P002.0728;06688 P002.0714;06290 P002.072\
    9;06734 P002.0716;09117 P002.0730;09264 P002.0718;07611 P002.0764;07807 P002.0720;10299 P002.0\
    732;10522 P002.0722;10353 P002.0733;10578 P002.0724;11221 P002.0734;11446 P002.0726"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01345 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (7147) 33554432, degreeTerms% "01345 1;01348 -1;0\
    4999 -1;05524 -1;06234 -1;06688 -1;07417 -1;08377 -1;09117 -1;09264 -1;09750 -1;09896 -1;1029\
    9 -1;10522 -1;10942 -1;11039 -1;11221 -1;11446 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01348 P002.0708;04999 P002.0751;05524 P002.0713;06234 P002.0728;06688 P002.0714;07417 P002.073\
    6;08377 P002.0717;09117 P002.0730;09264 P002.0718;09750 P002.0737;09896 P002.0721;10299 P002.0\
    732;10522 P002.0722;10942 P002.0738;11039 P002.0725;11221 P002.0734;11446 P002.0726"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01345 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-2384097) 67108864, degreeTerms% "01345 1;01347 \
    -1;05043 -1;05580 -1;06290 -1;06734 -1;07417 -1;08377 -1;09117 -1;09264 -1;09791 -1;09945 -1;1\
    0353 -1;10578 -1;10942 -1;11039 -1;11221 -1;11446 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01347 P002.0708;05043 P002.0739;05580 P002.0715;06290 P002.0729;06734 P002.0716;07417 P002.073\
    6;08377 P002.0717;09117 P002.0730;09264 P002.0718;09791 P002.0740;09945 P002.0723;10353 P002.0\
    733;10578 P002.0724;10942 P002.0738;11039 P002.0725;11221 P002.0734;11446 P002.0726"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01345 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-2393287) 16777216, degreeTerms% "01345 1;01346 \
    -1;07056 -1;07262 -1;07611 -1;07807 -1;09750 -1;09896 -1;10299 -1;10522 -1;09791 -1;09945 -1;1\
    0353 -1;10578 -1;10942 -1;11039 -1;11221 -1;11446 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01346 P002.0708;07056 P002.0741;07262 P002.0719;07611 P002.0764;07807 P002.0720;09750 P002.073\
    7;09896 P002.0721;10299 P002.0732;10522 P002.0722;09791 P002.0740;09945 P002.0723;10353 P002.0\
    733;10578 P002.0724;10942 P002.0738;11039 P002.0725;11221 P002.0734;11446 P002.0726"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04086 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-248093223292716351966524139189719497)
    6928187166872959493434445777785061376, degreeTerms%
    "04086 1;04091 -1;15994 -1;16068 -1;16351 -1;16620 -1;16359 -1;16627 -1;17703 -1;17879 -1;\
      16824 -2;17183 -2;18313 -2;18753 -2;18321 -2;18762 -2;19239 -2;19776 -2;19913 -1;19963 -\
      1;20249 -1;20517 -1;20256 -1;20525 -1;20681 -1;20750 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04091 P002.0711;15994 P005.1691;16068 P005.1692;16351 P005.1693;16620 P005.1694;16359 P005.169\
    5;16627 P005.1696;17703 P005.1697;17879 P005.1698;16824 P005.1699;17183 P005.1700;18313 P005.1\
    701;18753 P005.1702;18321 P005.1703;18762 P005.1704;19239 P005.1705;19776 P005.1706;16824 P005\
    .1707;17183 P005.1708;18313 P005.1709;18753 P005.1710;18321 P005.1711;18762 P005.1712;19239 P0\
    05.1713;19776 P005.1714;19913 P005.1715;19963 P005.1716;20249 P005.1717;20517 P005.1718;20256 \
    P005.1719;20525 P005.1720;20681 P005.1721;20750 P005.1722"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.DegreeTransfer.Extensions.x4Mask126At0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04086 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (213038404224986638999799045609844013)
    6928187166872959493434445777785061376, degreeTerms%
    "04086 1;04090 -1;16035 -1;16068 -1;16553 -1;16620 -1;16561 -1;16627 -1;17855 -1;17879 -1;\
      17121 -2;17183 -2;18713 -2;18753 -2;18722 -2;18762 -2;19734 -2;19776 -2;19945 -1;19963 -\
      1;20469 -1;20517 -1;20477 -1;20525 -1;20713 -1;20750 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04090 P002.0711;16035 P005.1723;16068 P005.1692;16553 P005.1724;16620 P005.1694;16561 P005.172\
    5;16627 P005.1696;17855 P005.1726;17879 P005.1698;17121 P005.1727;17183 P005.1700;18713 P005.1\
    728;18753 P005.1702;18722 P005.1729;18762 P005.1704;19734 P005.1730;19776 P005.1706;17121 P005\
    .1731;17183 P005.1708;18713 P005.1732;18753 P005.1710;18722 P005.1733;18762 P005.1712;19734 P0\
    05.1734;19776 P005.1714;19945 P005.1735;19963 P005.1716;20469 P005.1736;20517 P005.1718;20477 \
    P005.1737;20525 P005.1720;20713 P005.1738;20750 P005.1722"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.DegreeTransfer.Extensions.x4Mask126At1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04086 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1336098505327440363658655048346080975)
    13856374333745918986868891555570122752, degreeTerms%
    "04086 1;04089 -1;16263 -1;16351 -1;16553 -1;16620 -1;17670 -1;17703 -1;17855 -1;17879 -1;\
      18280 -2;18313 -2;18713 -2;18753 -2;19205 -2;19239 -2;19734 -2;19776 -2;20210 -1;20249 -\
      1;20469 -1;20517 -1;20662 -1;20681 -1;20713 -1;20750 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04089 P002.0711;16263 P005.1739;16351 P005.1693;16553 P005.1724;16620 P005.1694;17670 P005.174\
    0;17703 P005.1697;17855 P005.1726;17879 P005.1698;18280 P005.1741;18313 P005.1701;18713 P005.1\
    728;18753 P005.1702;19205 P005.1742;19239 P005.1705;19734 P005.1730;19776 P005.1706;18280 P005\
    .1743;18313 P005.1709;18713 P005.1732;18753 P005.1710;19205 P005.1744;19239 P005.1713;19734 P0\
    05.1734;19776 P005.1714;20210 P005.1745;20249 P005.1717;20469 P005.1736;20517 P005.1718;20662 \
    P005.1746;20681 P005.1721;20713 P005.1738;20750 P005.1722"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.DegreeTransfer.Extensions.x4Mask126At2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04086 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (585747) 67108864, degreeTerms% "04086 1;04088 -\
    1;16270 -1;16359 -1;16561 -1;16627 -1;17670 -1;17703 -1;17855 -1;17879 -1;18288 -2;18321 -2;18\
    722 -2;18762 -2;19205 -2;19239 -2;19734 -2;19776 -2;20217 -1;20256 -1;20477 -1;20525 -1;20662 \
    -1;20681 -1;20713 -1;20750 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04088 P002.0711;16270 P005.1747;16359 P005.1695;16561 P005.1725;16627 P005.1696;17670 P005.174\
    0;17703 P005.1697;17855 P005.1726;17879 P005.1698;18288 P005.1748;18321 P005.1703;18722 P005.1\
    729;18762 P005.1704;19205 P005.1742;19239 P005.1705;19734 P005.1730;19776 P005.1706;18288 P005\
    .1749;18321 P005.1711;18722 P005.1733;18762 P005.1712;19205 P005.1744;19239 P005.1713;19734 P0\
    05.1734;19776 P005.1714;20217 P005.1750;20256 P005.1719;20477 P005.1737;20525 P005.1720;20662 \
    P005.1746;20681 P005.1721;20713 P005.1738;20750 P005.1722"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.DegreeTransfer.Extensions.x4Mask126At3 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04086 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (973524830441891945557758095306739001)
    13856374333745918986868891555570122752, degreeTerms%
    "04086 1;04087 -1;16781 -1;16824 -1;17121 -1;17183 -1;18280 -1;18313 -1;18713 -1;18753 -1;\
      18288 -1;18321 -1;18722 -1;18762 -1;19205 -1;19239 -1;19734 -1;19776 -1;19899 -1;19913 -\
      1;19945 -1;19963 -1;20210 -1;20249 -1;20469 -1;20517 -1;20217 -1;20256 -1;20477 -1;2052\
      5 -1;20662 -1;20681 -1;20713 -1;20750 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04087 P005.1751;16781 P005.1752;16824 P005.1699;17121 P005.1727;17183 P005.1700;18280 P005.174\
    1;18313 P005.1701;18713 P005.1728;18753 P005.1702;18288 P005.1748;18321 P005.1703;18722 P005.1\
    729;18762 P005.1704;19205 P005.1742;19239 P005.1705;19734 P005.1730;19776 P005.1706;19899 P005\
    .1753;19913 P005.1715;19945 P005.1735;19963 P005.1716;20210 P005.1745;20249 P005.1717;20469 P0\
    05.1736;20517 P005.1718;20217 P005.1750;20256 P005.1719;20477 P005.1737;20525 P005.1720;20662 \
    P005.1746;20681 P005.1721;20713 P005.1738;20750 P005.1722"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.DegreeTransfer.Extensions.x4Mask126At4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (4714955) 67108864, degreeTerms% "04086 1;04\
    087 -1;16781 -1;16824 -1;17121 -1;17183 -1;18280 -1;18313 -1;18713 -1;18753 -1;18288 -1;18\
    321 -1;18722 -1;18762 -1;19205 -1;19239 -1;19734 -1;19776 -1;19899 -1;19913 -1;19945 -1;19\
    963 -1;20210 -1;20249 -1;20469 -1;20517 -1;20217 -1;20256 -1;20477 -1;20525 -1;20662 -1;20\
    681 -1;20713 -1;20750 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows02512
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02528


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00515 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (449061) 8388608, degreeTerms% "00515 1;00516 -1;\
    01371 -1;01749 -1;02618 -1;03196 -1;02673 -1;03190 -1;03185 -1;03634 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00516 P002.0695;01371 P002.0752;02673 P002.0705;02618 P002.0706;03185 P002.0753;01749 P002.070\
    0;03190 P002.0701;03196 P002.0754;03634 P002.0703"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00515 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (59133) 4194304, degreeTerms% "00515 1;00518 -1;0\
    1365 -1;01749 -1;02667 -1;03196 -1;02612 -1;03190 -1;03178 -1;03634 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00518 P002.0695;01365 P002.0696;02612 P002.0697;02667 P002.0755;03178 P002.0699;01749 P002.070\
    0;03190 P002.0701;03196 P002.0754;03634 P002.0703"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00515 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (6719873) 67108864, degreeTerms% "00515 1;00520 -\
    1;01360 -1;02618 -1;02667 -1;03196 -1;01743 -1;03185 -1;03178 -1;03634 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00520 P002.0695;01360 P002.0756;01743 P002.0709;02667 P002.0755;03178 P002.0699;02618 P002.070\
    6;03185 P002.0753;03196 P002.0754;03634 P002.0703"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00515 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (2756389) 67108864, degreeTerms% "00515 1;00523 -\
    1;01356 -1;02673 -1;02612 -1;03190 -1;01743 -1;03185 -1;03178 -1;03634 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00523 P002.0757;01356 P002.0708;01743 P002.0709;02612 P002.0697;03178 P002.0699;02673 P002.070\
    5;03185 P002.0753;03190 P002.0701;03634 P002.0703"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01366 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-3117215) 67108864, degreeTerms% "01366 1;01371 \
    -1;04097 -1;04348 -1;05538 -1;06702 -1;05566 -1;06728 -1;08391 -1;09271 -1;07268 -1;07814 -1;0\
    9903 -1;10529 -1;09938 -1;10571 -1;11046 -1;11453 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01371 P002.0708;04097 P002.0711;04348 P002.0712;05538 P002.0713;06702 P002.0714;05566 P002.071\
    5;06728 P002.0716;08391 P002.0717;09271 P002.0718;07268 P002.0719;07814 P002.0720;09903 P002.0\
    721;10529 P002.0722;09938 P002.0723;10571 P002.0724;11046 P002.0725;11453 P002.0726"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01366 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-6650027) 67108864, degreeTerms% "01366 1;01370 \
    -1;04237 -1;04348 -1;06248 -1;06702 -1;06276 -1;06728 -1;09124 -1;09271 -1;07615 -1;07814 -1;1\
    0306 -1;10529 -1;10346 -1;10571 -1;11228 -1;11453 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01370 P002.0708;04237 P005.1764;04348 P002.0712;06248 P002.0728;06702 P002.0714;06276 P002.072\
    9;06728 P002.0716;09124 P002.0730;09271 P002.0718;07615 P005.1765;07814 P002.0720;10306 P002.0\
    732;10529 P002.0722;10346 P002.0733;10571 P002.0724;11228 P002.0734;11453 P002.0726"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01366 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-805123) 67108864, degreeTerms% "01366 1;01369 -\
    1;05011 -1;05538 -1;06248 -1;06702 -1;07429 -1;08391 -1;09124 -1;09271 -1;09757 -1;09903 -1;10\
    306 -1;10529 -1;10952 -1;11046 -1;11228 -1;11453 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01369 P002.0708;05011 P002.0751;05538 P002.0713;06248 P002.0728;06702 P002.0714;07429 P002.073\
    6;08391 P002.0717;09124 P002.0730;09271 P002.0718;09757 P002.0758;09903 P002.0721;10306 P002.0\
    732;10529 P002.0722;10952 P002.0738;11046 P002.0725;11228 P002.0734;11453 P002.0726"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01366 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-7173313) 67108864, degreeTerms% "01366 1;01368 \
    -1;05029 -1;05566 -1;06276 -1;06728 -1;07429 -1;08391 -1;09124 -1;09271 -1;09784 -1;09938 -1;1\
    0346 -1;10571 -1;10952 -1;11046 -1;11228 -1;11453 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01368 P002.0708;05029 P005.1766;05566 P002.0715;06276 P002.0729;06728 P002.0716;07429 P002.073\
    6;08391 P002.0717;09124 P002.0730;09271 P002.0718;09784 P002.0759;09938 P002.0723;10346 P002.0\
    733;10571 P002.0724;10952 P002.0738;11046 P002.0725;11228 P002.0734;11453 P002.0726"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01366 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-9411751) 33554432, degreeTerms% "01366 1;01367 \
    -1;07063 -1;07268 -1;07615 -1;07814 -1;09757 -1;09903 -1;10306 -1;10529 -1;09784 -1;09938 -1;1\
    0346 -1;10571 -1;10952 -1;11046 -1;11228 -1;11453 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01367 P002.0708;07063 P002.0741;07268 P002.0719;07615 P005.1765;07814 P002.0720;09757 P002.075\
    8;09903 P002.0721;10306 P002.0732;10529 P002.0722;09784 P002.0759;09938 P002.0723;10346 P002.0\
    733;10571 P002.0724;10952 P002.0738;11046 P002.0725;11228 P002.0734;11453 P002.0726"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04092 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1401285918283083279584901319067)
    10141204801825835211973625643008, degreeTerms%
    "04092 1;04097 -1;15995 -1;16069 -1;16353 -1;16622 -1;16357 -1;16626 -1;17705 -1;17880 -1;\
      16825 -2;17184 -2;18314 -2;18754 -2;18320 -2;18761 -2;19240 -2;19777 -2;19914 -1;19964 -\
      1;20250 -1;20518 -1;20255 -1;20524 -1;20682 -1;20751 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04097 P002.0711;15995 P005.1691;16069 P005.1692;16353 P005.1693;16622 P005.1694;16357 P005.169\
    5;16626 P005.1696;17705 P005.1697;17880 P005.1698;16825 P005.1699;17184 P005.1700;18314 P005.1\
    701;18754 P005.1702;18320 P005.1703;18761 P005.1704;19240 P005.1705;19777 P005.1706;16825 P005\
    .1707;17184 P005.1708;18314 P005.1709;18754 P005.1710;18320 P005.1711;18761 P005.1712;19240 P0\
    05.1713;19777 P005.1714;19914 P005.1715;19964 P005.1716;20250 P005.1717;20518 P005.1718;20255 \
    P005.1719;20524 P005.1720;20682 P005.1721;20751 P005.1722"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.DegreeTransfer.Extensions.x4Mask126At0
      witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04092 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (14087704943387243701646658595)
    5070602400912917605986812821504, degreeTerms%
    "04092 1;04096 -1;16036 -1;16069 -1;16555 -1;16622 -1;16559 -1;16626 -1;17856 -1;17880 -1;\
      17122 -2;17184 -2;18714 -2;18754 -2;18721 -2;18761 -2;19735 -2;19777 -2;19946 -1;19964 -\
      1;20470 -1;20518 -1;20476 -1;20524 -1;20714 -1;20751 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04096 P002.0711;16036 P005.1723;16069 P005.1692;16555 P005.1724;16622 P005.1694;16559 P005.172\
    5;16626 P005.1696;17856 P005.1726;17880 P005.1698;17122 P005.1727;17184 P005.1700;18714 P005.1\
    728;18754 P005.1702;18721 P005.1729;18761 P005.1704;19735 P005.1730;19777 P005.1706;17122 P005\
    .1731;17184 P005.1708;18714 P005.1732;18754 P005.1710;18721 P005.1733;18761 P005.1712;19735 P0\
    05.1734;19777 P005.1714;19946 P005.1735;19964 P005.1716;20470 P005.1736;20518 P005.1718;20476 \
    P005.1737;20524 P005.1720;20714 P005.1738;20751 P005.1722"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.DegreeTransfer.Extensions.x4Mask126At1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04092 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-6247337391244393716114782762689)
    141976867225561692967630759002112, degreeTerms%
    "04092 1;04095 -1;16265 -1;16353 -1;16555 -1;16622 -1;17671 -1;17705 -1;17856 -1;17880 -1;\
      18281 -2;18314 -2;18714 -2;18754 -2;19206 -2;19240 -2;19735 -2;19777 -2;20211 -1;20250 -\
      1;20470 -1;20518 -1;20663 -1;20682 -1;20714 -1;20751 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04095 P002.0711;16265 P005.1739;16353 P005.1693;16555 P005.1724;16622 P005.1694;17671 P005.174\
    0;17705 P005.1697;17856 P005.1726;17880 P005.1698;18281 P005.1741;18314 P005.1701;18714 P005.1\
    728;18754 P005.1702;19206 P005.1742;19240 P005.1705;19735 P005.1730;19777 P005.1706;18281 P005\
    .1743;18314 P005.1709;18714 P005.1732;18754 P005.1710;19206 P005.1744;19240 P005.1713;19735 P0\
    05.1734;19777 P005.1714;20211 P005.1745;20250 P005.1717;20470 P005.1736;20518 P005.1718;20663 \
    P005.1746;20682 P005.1721;20714 P005.1738;20751 P005.1722"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.DegreeTransfer.Extensions.x4Mask126At2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04092 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (473557) 16777216, degreeTerms% "04092 1;04094 -\
    1;16268 -1;16357 -1;16559 -1;16626 -1;17671 -1;17705 -1;17856 -1;17880 -1;18287 -2;18320 -2;18\
    721 -2;18761 -2;19206 -2;19240 -2;19735 -2;19777 -2;20216 -1;20255 -1;20476 -1;20524 -1;20663 \
    -1;20682 -1;20714 -1;20751 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04094 P002.0711;16268 P005.1747;16357 P005.1695;16559 P005.1725;16626 P005.1696;17671 P005.174\
    0;17705 P005.1697;17856 P005.1726;17880 P005.1698;18287 P005.1748;18320 P005.1703;18721 P005.1\
    729;18761 P005.1704;19206 P005.1742;19240 P005.1705;19735 P005.1730;19777 P005.1706;18287 P005\
    .1749;18320 P005.1711;18721 P005.1733;18761 P005.1712;19206 P005.1744;19240 P005.1713;19735 P0\
    05.1734;19777 P005.1714;20216 P005.1750;20255 P005.1719;20476 P005.1737;20524 P005.1720;20663 \
    P005.1746;20682 P005.1721;20714 P005.1738;20751 P005.1722"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.DegreeTransfer.Extensions.x4Mask126At3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04092 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (8347653) 67108864, degreeTerms% "04092 1;04\
    093 -1;16782 -1;16825 -1;17122 -1;17184 -1;18281 -1;18314 -1;18714 -1;18754 -1;18287 -1;18\
    320 -1;18721 -1;18761 -1;19206 -1;19240 -1;19735 -1;19777 -1;19900 -1;19914 -1;19946 -1;19\
    964 -1;20211 -1;20250 -1;20470 -1;20518 -1;20216 -1;20255 -1;20476 -1;20524 -1;20663 -1;20\
    682 -1;20714 -1;20751 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04093 P005.1751;16782 P005.1752;16825 P005.1699;17122 P005.1727;17184 P005.1700;18281 P005.174\
    1;18314 P005.1701;18714 P005.1728;18754 P005.1702;18287 P005.1748;18320 P005.1703;18721 P005.1\
    729;18761 P005.1704;19206 P005.1742;19240 P005.1705;19735 P005.1730;19777 P005.1706;19900 P005\
    .1753;19914 P005.1715;19946 P005.1735;19964 P005.1716;20211 P005.1745;20250 P005.1717;20470 P0\
    05.1736;20518 P005.1718;20216 P005.1750;20255 P005.1719;20476 P005.1737;20524 P005.1720;20663 \
    P005.1746;20682 P005.1721;20714 P005.1738;20751 P005.1722"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.DegreeTransfer.Extensions.x4Mask126At4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (8347653) 67108864, degreeTerms% "04092 1;04\
    093 -1;16782 -1;16825 -1;17122 -1;17184 -1;18281 -1;18314 -1;18714 -1;18754 -1;18287 -1;18\
    320 -1;18721 -1;18761 -1;19206 -1;19240 -1;19735 -1;19777 -1;19900 -1;19914 -1;19946 -1;19\
    964 -1;20211 -1;20250 -1;20470 -1;20518 -1;20216 -1;20255 -1;20476 -1;20524 -1;20663 -1;20\
    682 -1;20714 -1;20751 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01383 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (886365) 67108864, degreeTerms% "01383 1;01387 -\
    1;04103 -1;04353 -1;05622 -2;06746 -2;08423 -1;09277 -1;07220 -1;07754 -1;09952 -2;10585 -2;11\
    052 -1;11459 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01387 P002.0708;04103 P002.0711;04353 P002.0712;05622 P002.0713;06746 P002.0714;05622 P002.071\
    5;06746 P002.0716;08423 P002.0717;09277 P002.0718;07220 P002.0719;07754 P002.0720;09952 P002.0\
    721;10585 P002.0722;09952 P002.0723;10585 P002.0724;11052 P002.0725;11459 P002.0726"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02528
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02544


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01383 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-6855331) 67108864, degreeTerms% "01383 1;01386 \
    -1;04250 -1;04353 -1;06304 -2;06746 -2;09129 -1;09277 -1;07569 -1;07754 -1;10313 -2;10585 -2;1\
    1234 -1;11459 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01386 P002.0708;04250 P002.0727;04353 P002.0712;06304 P002.0728;06746 P002.0714;06304 P002.072\
    9;06746 P002.0716;09129 P002.0730;09277 P002.0718;07569 P002.0731;07754 P002.0720;10313 P002.0\
    732;10585 P002.0722;10313 P002.0748;10585 P002.0724;11234 P002.0734;11459 P002.0726"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01383 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-110277) 67108864, degreeTerms% "01383 1;01385 -\
    1;05050 -1;05622 -1;06304 -1;06746 -1;07472 -1;08423 -1;09129 -1;09277 -1;09764 -1;09952 -1;10\
    313 -1;10585 -1;10961 -1;11052 -1;11234 -1;11459 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01385 P002.0745;05050 P002.0735;05622 P002.0713;06304 P002.0728;06746 P002.0714;07472 P002.073\
    6;08423 P002.0717;09129 P002.0730;09277 P002.0718;09764 P002.0749;09952 P002.0721;10313 P002.0\
    732;10585 P002.0722;10961 P002.0747;11052 P002.0725;11234 P002.0734;11459 P002.0726"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-110277) 67108864, degreeTerms% "01383 1;01385 -\
    1;05050 -1;05622 -1;06304 -1;06746 -1;07472 -1;08423 -1;09129 -1;09277 -1;09764 -1;09952 -1;10\
    313 -1;10585 -1;10961 -1;11052 -1;11234 -1;11459 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01383 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-2581357) 16777216, degreeTerms% "01383 1;01384 \
    -1;07016 -1;07220 -1;07569 -1;07754 -1;09764 -2;09952 -2;10313 -2;10585 -2;10961 -1;11052 -1;1\
    1234 -1;11459 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01384 P002.0708;07016 P002.0741;07220 P002.0719;07569 P002.0731;07754 P002.0720;09764 P002.074\
    9;09952 P002.0721;10313 P002.0732;10585 P002.0722;09764 P002.0750;09952 P002.0723;10313 P002.0\
    748;10585 P002.0724;10961 P002.0747;11052 P002.0725;11234 P002.0734;11459 P002.0726"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04098 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-119165) 8388608, degreeTerms% "04098 1;0410\
    3 -1;15996 -1;16070 -1;16365 -2;16629 -2;17710 -1;17881 -1;16815 -1;17173 -1;18322 -2;1876\
    3 -2;19241 -1;19778 -1;16827 -1;17186 -1;18328 -2;18770 -2;19246 -1;19784 -1;19915 -1;1996\
    5 -1;20257 -2;20526 -2;20683 -1;20752 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04103 P002.0711;15996 P005.1691;16070 P005.1692;16365 P005.1693;16629 P005.1694;16365 P005.169\
    5;16629 P005.1696;17710 P005.1697;17881 P005.1698;16815 P005.1699;17173 P005.1700;18322 P005.1\
    701;18763 P005.1702;18322 P005.1703;18763 P005.1704;19241 P005.1705;19778 P005.1706;16827 P005\
    .1707;17186 P005.1708;18328 P005.1709;18770 P005.1710;18328 P005.1711;18770 P005.1712;19246 P0\
    05.1713;19784 P005.1714;19915 P005.1715;19965 P005.1716;20257 P005.1717;20526 P005.1718;20257 \
    P005.1719;20526 P005.1720;20683 P005.1721;20752 P005.1722"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.DegreeTransfer.Extensions.x4Mask126At0
      witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04098 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-631) 65536, degreeTerms% "04098 1;04102 -1;\
    16038 -1;16070 -1;16563 -2;16629 -2;17857 -1;17881 -1;17111 -1;17173 -1;18715 -2;18763 -2;\
    19736 -1;19778 -1;17124 -1;17186 -1;18723 -2;18770 -2;19742 -1;19784 -1;19940 -1;19965 -1;\
    20478 -2;20526 -2;20715 -1;20752 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04102 P002.0711;16038 P005.1723;16070 P005.1692;16563 P005.1724;16629 P005.1694;16563 P005.172\
    5;16629 P005.1696;17857 P005.1726;17881 P005.1698;17111 P005.1727;17173 P005.1700;18715 P005.1\
    728;18763 P005.1702;18715 P005.1759;18763 P005.1704;19736 P005.1730;19778 P005.1706;17124 P005\
    .1731;17186 P005.1708;18723 P005.1732;18770 P005.1710;18723 P005.1767;18770 P005.1712;19742 P0\
    05.1734;19784 P005.1714;19940 P005.1760;19965 P005.1716;20478 P005.1736;20526 P005.1718;20478 \
    P005.1737;20526 P005.1720;20715 P005.1738;20752 P005.1722"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.DegreeTransfer.Extensions.x4Mask126At1
      witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04098 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1574531) 33554432, degreeTerms% "04098 1;04\
    101 -1;16271 -1;16365 -1;16563 -1;16629 -1;17672 -1;17710 -1;17857 -1;17881 -1;18282 -1;18\
    322 -1;18715 -1;18763 -1;19207 -1;19241 -1;19736 -1;19778 -1;18289 -1;18328 -1;18723 -1;18\
    770 -1;19212 -1;19246 -1;19742 -1;19784 -1;20218 -1;20257 -1;20478 -1;20526 -1;20664 -1;20\
    683 -1;20715 -1;20752 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04101 P005.1756;16271 P005.1739;16365 P005.1693;16563 P005.1724;16629 P005.1694;17672 P005.174\
    0;17710 P005.1697;17857 P005.1726;17881 P005.1698;18282 P005.1741;18322 P005.1701;18715 P005.1\
    728;18763 P005.1702;19207 P005.1742;19241 P005.1705;19736 P005.1730;19778 P005.1706;18289 P005\
    .1743;18328 P005.1709;18723 P005.1732;18770 P005.1710;19212 P005.1744;19246 P005.1713;19742 P0\
    05.1734;19784 P005.1714;20218 P005.1745;20257 P005.1717;20478 P005.1736;20526 P005.1718;20664 \
    P005.1746;20683 P005.1721;20715 P005.1738;20752 P005.1722"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.DegreeTransfer.Extensions.x4Mask126At2
      witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1574531) 33554432, degreeTerms% "04098 1;04\
    101 -1;16271 -1;16365 -1;16563 -1;16629 -1;17672 -1;17710 -1;17857 -1;17881 -1;18282 -1;18\
    322 -1;18715 -1;18763 -1;19207 -1;19241 -1;19736 -1;19778 -1;18289 -1;18328 -1;18723 -1;18\
    770 -1;19212 -1;19246 -1;19742 -1;19784 -1;20218 -1;20257 -1;20478 -1;20526 -1;20664 -1;20\
    683 -1;20715 -1;20752 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04098 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (1262456682616719137945440273047179729)
    24288266630011289939358529204009304064, degreeTerms%
    "04098 1;04100 -1;16773 -1;16815 -1;17111 -1;17173 -1;18282 -2;18322 -2;18715 -2;18763 -2;\
      19207 -1;19241 -1;19736 -1;19778 -1;19895 -1;19915 -1;19940 -1;19965 -1;20218 -2;20257 -\
      2;20478 -2;20526 -2;20664 -1;20683 -1;20715 -1;20752 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04100 P002.0711;16773 P005.1752;16815 P005.1699;17111 P005.1727;17173 P005.1700;18282 P005.174\
    1;18322 P005.1701;18715 P005.1728;18763 P005.1702;18282 P005.1761;18322 P005.1703;18715 P005.1\
    759;18763 P005.1704;19207 P005.1742;19241 P005.1705;19736 P005.1730;19778 P005.1706;19895 P005\
    .1762;19915 P005.1715;19940 P005.1760;19965 P005.1716;20218 P005.1745;20257 P005.1717;20478 P0\
    05.1736;20526 P005.1718;20218 P005.1750;20257 P005.1719;20478 P005.1737;20526 P005.1720;20664 \
    P005.1746;20683 P005.1721;20715 P005.1738;20752 P005.1722"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.DegreeTransfer.Extensions.x4Mask126At4
      witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04098 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-2601747) 67108864, degreeTerms% "04098 1;04099 \
    -1;16784 -1;16827 -1;17124 -1;17186 -1;18289 -2;18328 -2;18723 -2;18770 -2;19212 -1;19246 -1;1\
    9742 -1;19784 -1;19895 -1;19915 -1;19940 -1;19965 -1;20218 -2;20257 -2;20478 -2;20526 -2;2066\
    4 -1;20683 -1;20715 -1;20752 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04099 P002.0711;16784 P005.1763;16827 P005.1707;17124 P005.1731;17186 P005.1708;18289 P005.174\
    3;18328 P005.1709;18723 P005.1732;18770 P005.1710;18289 P005.1768;18328 P005.1711;18723 P005.1\
    767;18770 P005.1712;19212 P005.1744;19246 P005.1713;19742 P005.1734;19784 P005.1714;19895 P005\
    .1762;19915 P005.1715;19940 P005.1760;19965 P005.1716;20218 P005.1745;20257 P005.1717;20478 P0\
    05.1736;20526 P005.1718;20218 P005.1750;20257 P005.1719;20478 P005.1737;20526 P005.1720;20664 \
    P005.1746;20683 P005.1721;20715 P005.1738;20752 P005.1722"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.DegreeTransfer.Extensions.x4Mask126At5
      witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04104 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-5443713) 67108864, degreeTerms% "04104 1;0\
    4108 -1;15997 -1;16071 -1;16366 -2;16630 -2;17711 -1;17882 -1;16818 -2;17175 -2;18323 -4;1\
    8764 -4;19242 -2;19779 -2;19916 -1;19966 -1;20258 -2;20527 -2;20684 -1;20753 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04108 P002.0711;15997 P005.1691;16071 P005.1692;16366 P005.1693;16630 P005.1694;16366 P005.169\
    5;16630 P005.1696;17711 P005.1697;17882 P005.1698;16818 P005.1699;17175 P005.1700;18323 P005.1\
    701;18764 P005.1702;18323 P005.1703;18764 P005.1704;19242 P005.1705;19779 P005.1706;16818 P005\
    .1707;17175 P005.1708;18323 P005.1709;18764 P005.1710;18323 P005.1711;18764 P005.1712;19242 P0\
    05.1713;19779 P005.1714;19916 P005.1715;19966 P005.1716;20258 P005.1717;20527 P005.1718;20258 \
    P005.1719;20527 P005.1720;20684 P005.1721;20753 P005.1722"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.DegreeTransfer.Extensions.x4Mask126At0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04104 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-374367861610513466066210656315501187)
    6928187166872959493434445777785061376, degreeTerms%
    "04104 1;04107 -1;16039 -1;16071 -1;16564 -2;16630 -2;17858 -1;17882 -1;17113 -2;17175 -2;1871\
    7 -4;18764 -4;19737 -2;19779 -2;19941 -1;19966 -1;20479 -2;20527 -2;20716 -1;20753 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04107 P002.0711;16039 P005.1723;16071 P005.1692;16564 P005.1724;16630 P005.1694;16564 P005.172\
    5;16630 P005.1696;17858 P005.1726;17882 P005.1698;17113 P005.1727;17175 P005.1700;18717 P005.1\
    728;18764 P005.1702;18717 P005.1759;18764 P005.1704;19737 P005.1730;19779 P005.1706;17113 P005\
    .1731;17175 P005.1708;18717 P005.1732;18764 P005.1710;18717 P005.1767;18764 P005.1712;19737 P0\
    05.1734;19779 P005.1714;19941 P005.1760;19966 P005.1716;20479 P005.1736;20527 P005.1718;20479 \
    P005.1737;20527 P005.1720;20716 P005.1738;20753 P005.1722"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.DegreeTransfer.Extensions.x4Mask126At1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04104 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-343955) 8388608, degreeTerms% "04104 1;04106 -\
    1;16272 -1;16366 -1;16564 -1;16630 -1;17673 -1;17711 -1;17858 -1;17882 -1;18284 -2;18323 -2;18\
    717 -2;18764 -2;19208 -2;19242 -2;19737 -2;19779 -2;20219 -1;20258 -1;20479 -1;20527 -1;20665 \
    -1;20684 -1;20716 -1;20753 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04106 P005.1756;16272 P005.1739;16366 P005.1693;16564 P005.1724;16630 P005.1694;17673 P005.174\
    0;17711 P005.1697;17858 P005.1726;17882 P005.1698;18284 P005.1741;18323 P005.1701;18717 P005.1\
    728;18764 P005.1702;19208 P005.1742;19242 P005.1705;19737 P005.1730;19779 P005.1706;18284 P005\
    .1743;18323 P005.1709;18717 P005.1732;18764 P005.1710;19208 P005.1744;19242 P005.1713;19737 P0\
    05.1734;19779 P005.1714;20219 P005.1745;20258 P005.1717;20479 P005.1736;20527 P005.1718;20665 \
    P005.1746;20684 P005.1721;20716 P005.1738;20753 P005.1722"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.DegreeTransfer.Extensions.x4Mask126At2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-343955) 8388608, degreeTerms% "04104 1;04106 -\
    1;16272 -1;16366 -1;16564 -1;16630 -1;17673 -1;17711 -1;17858 -1;17882 -1;18284 -2;18323 -2;18\
    717 -2;18764 -2;19208 -2;19242 -2;19737 -2;19779 -2;20219 -1;20258 -1;20479 -1;20527 -1;20665 \
    -1;20684 -1;20716 -1;20753 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04104 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (580529947144434440013784718371504685)
    13856374333745918986868891555570122752, degreeTerms%
    "04104 1;04105 -1;16775 -1;16818 -1;17113 -1;17175 -1;18284 -2;18323 -2;18717 -2;18764 -2;\
      19208 -1;19242 -1;19737 -1;19779 -1;19896 -1;19916 -1;19941 -1;19966 -1;20219 -2;20258 -\
      2;20479 -2;20527 -2;20665 -1;20684 -1;20716 -1;20753 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04105 P005.1751;16775 P005.1752;16818 P005.1699;17113 P005.1727;17175 P005.1700;18284 P005.174\
    1;18323 P005.1701;18717 P005.1728;18764 P005.1702;18284 P005.1761;18323 P005.1703;18717 P005.1\
    759;18764 P005.1704;19208 P005.1742;19242 P005.1705;19737 P005.1730;19779 P005.1706;19896 P005\
    .1762;19916 P005.1715;19941 P005.1760;19966 P005.1716;20219 P005.1745;20258 P005.1717;20479 P0\
    05.1736;20527 P005.1718;20219 P005.1750;20258 P005.1719;20479 P005.1737;20527 P005.1720;20665 \
    P005.1746;20684 P005.1721;20716 P005.1738;20753 P005.1722"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.DegreeTransfer.Extensions.x4Mask126At4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (1405803) 33554432, degreeTerms% "04104 1;04105 \
    -1;16775 -1;16818 -1;17113 -1;17175 -1;18284 -2;18323 -2;18717 -2;18764 -2;19208 -1;19242 -1;1\
    9737 -1;19779 -1;19896 -1;19916 -1;19941 -1;19966 -1;20219 -2;20258 -2;20479 -2;20527 -2;2066\
    5 -1;20684 -1;20716 -1;20753 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows02544
end
end
